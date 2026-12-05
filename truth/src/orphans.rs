//! Disconnected verified work: verified results whose argument conclusion
//! does not reach the frontier root or support a verified refutation of a
//! recorded rival of a root-path statement. Conditional support does not close
//! its assumptions or establish the root.
//!
//! `thickness --queue` ranks only statements that already reach the root, so
//! a whole verified family can stay invisible to round selection. This report
//! lists such results grouped by Lean module area (or by argument family) and,
//! for each group, names root-path statements it shares Lean imports,
//! vocabulary modules, definitions or paraphrase words with.
//!
//! Each verified result also gets a placement state ([`place`], owner
//! decision 2026-11-27): reaching, placed diagnostic, placed rival, planned or
//! unplaced. [`gate`] (`truth orphans --base REV --gate`) fails on results
//! new or changed since a base revision that are unplaced; pre-existing
//! unplaced results are backlog. A reaching result also gets a provenance
//! ([`provenance`]): substantive, itself a transcription, restating its
//! conclusion (#2190), closed or open
//! transcription route, loop-back, bare-premise strength registration,
//! unverified route or refutation support. The gate
//! reports it and warns on new undeclared heuristic transcriptions; neither
//! fails it.
//!
//! Contacts are discovery leads, not equivalences or entailments (AGENTS.md
//! invariants 6 and 16). Nothing here closes a statement, changes a route
//! cost or writes a record; `truth frontier` stays the closure
//! authority. Reaching the root uses the same route-aware walk as
//! `thickness` (`thickness::frontier_inputs`).
use crate::{
    Corpus,
    frontier::{EdgeKind, RootEdge},
    thickness::{self, FrontierInputs, Records},
    transcription::RESTATES_CONCLUSION,
};
use serde_json::{Map, Value, json};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fs,
    path::Path,
};

type Record = Map<String, Value>;

/// Contacts reported per group.
const CONTACT_LIMIT: usize = 5;
/// A statement shared by more disconnected arguments than this is a hub and
/// does not join argument families.
const FAMILY_HUB_LIMIT: usize = 8;
/// Conclusions listed per group in text output (`--json` lists all).
const TEXT_CONCLUSION_LIMIT: usize = 8;
/// A vocabulary module imported by more than this share of results is too
/// common to count as a shared-vocabulary contact.
const COMMON_MODULE_SHARE: f64 = 0.05;
const STOP_WORDS: &str = "a an the is are of to and or in for that this its it with by from as not every all some only has have be being";

/// How results are grouped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroupBy {
    /// Lean module area: `TruthCore.Results.Modal.K.Solution` -> `TruthCore.Modal`.
    Module,
    /// Weakly connected components of the disconnected arguments' statements.
    Family,
}

impl GroupBy {
    pub fn parse(value: &str) -> Option<Self> {
        match value {
            "module" => Some(Self::Module),
            "family" => Some(Self::Family),
            _ => None,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Module => "module",
            Self::Family => "family",
        }
    }
}

fn text<'a>(record: &'a Record, field: &str) -> &'a str {
    record
        .get(field)
        .and_then(Value::as_str)
        .unwrap_or_default()
}

fn list<'a>(record: &'a Record, field: &str) -> Vec<&'a str> {
    record
        .get(field)
        .and_then(Value::as_array)
        .map(|items| items.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default()
}

/// The area of a Lean module: the first namespace component below
/// `TruthCore` (after `Results`, when present).
pub fn module_area(module: &str) -> String {
    let parts: Vec<&str> = module.split('.').collect();
    match parts.as_slice() {
        ["TruthCore", "Results", area, ..] | ["TruthCore", area, ..] => {
            format!("TruthCore.{area}")
        }
        [] | [""] => "(no module)".into(),
        [first, ..] => (*first).to_owned(),
    }
}

/// Lean module reads, cached per module.
struct Lean<'p> {
    checkout: &'p Path,
    imports: HashMap<String, Vec<String>>,
    declaration_modules: HashMap<String, Option<String>>,
}

impl<'p> Lean<'p> {
    fn new(checkout: &'p Path) -> Self {
        Self {
            checkout,
            imports: HashMap::new(),
            declaration_modules: HashMap::new(),
        }
    }

    fn file(&self, module: &str) -> std::path::PathBuf {
        self.checkout
            .join(format!("{}.lean", module.replace('.', "/")))
    }

    /// Direct imports of a module, without toolchain and aggregator modules.
    fn imports(&mut self, module: &str) -> &[String] {
        if !self.imports.contains_key(module) {
            let source = fs::read_to_string(self.file(module)).unwrap_or_default();
            let mut found = Vec::new();
            for line in source.lines() {
                let line = line.trim();
                let rest = [
                    "public meta import ",
                    "public import ",
                    "meta import ",
                    "import ",
                ]
                .iter()
                .find_map(|prefix| line.strip_prefix(prefix));
                let Some(rest) = rest else { continue };
                for name in rest.split_whitespace() {
                    if name.starts_with("TruthCore.") && !name.starts_with("TruthCore.Imports.") {
                        found.push(name.to_owned());
                    }
                }
            }
            found.sort();
            found.dedup();
            self.imports.insert(module.to_owned(), found);
        }
        &self.imports[module]
    }

    /// The longest proper prefix of a declaration name that is a module file.
    fn declaration_module(&mut self, declaration: &str) -> Option<String> {
        if let Some(found) = self.declaration_modules.get(declaration) {
            return found.clone();
        }
        let parts: Vec<&str> = declaration.split('.').collect();
        let found = (2..parts.len())
            .rev()
            .map(|length| parts[..length].join("."))
            .find(|module| self.file(module).is_file());
        self.declaration_modules
            .insert(declaration.to_owned(), found.clone());
        found
    }
}

struct Orphan<'a> {
    result: &'a Record,
    argument: &'a Record,
    transcription: Option<String>,
    /// A premise, commitment or argument relation touches the root path.
    touches: Vec<String>,
    /// The placement state (never `reaching` here) and what places it.
    state: &'static str,
    via: Option<Value>,
}

fn words(value: &str) -> BTreeSet<String> {
    let stop: BTreeSet<&str> = STOP_WORDS.split(' ').collect();
    let lower = value.to_lowercase();
    let mut found = BTreeSet::new();
    let mut current = String::new();
    for c in lower.chars().chain(std::iter::once(' ')) {
        if c.is_ascii_lowercase() || (c.is_ascii_digit() && !current.is_empty()) {
            current.push(c);
        } else {
            if current.len() >= 2 && !stop.contains(current.as_str()) {
                found.insert(current.clone());
            }
            current.clear();
        }
    }
    found
}

struct Contact {
    statement: String,
    tier: u8,
    score: f64,
    reasons: Vec<Value>,
}

/// The results of superseded arguments (#2342): history, kept verified, but
/// neither orphans nor support. Each entry names the result, its argument,
/// the superseding argument and the conclusion.
pub fn superseded_results(corpus: &Corpus) -> Vec<Value> {
    let superseded: HashMap<&str, &Record> = corpus
        .records("arguments")
        .into_iter()
        .filter(|argument| crate::supersession::is_superseded(argument))
        .map(|argument| (text(argument, "id"), argument))
        .collect();
    let mut entries: Vec<Value> = corpus
        .records("results")
        .into_iter()
        .filter_map(|result| {
            let argument = superseded.get(text(result, "argument_id"))?;
            Some(json!({
                "result_id": text(result, "id"),
                "argument_id": text(argument, "id"),
                "superseded_by": crate::supersession::superseded_by(argument),
                "conclusion_statement_id": text(argument, "conclusion_statement_id"),
            }))
        })
        .collect();
    entries.sort_by(|a, b| a["result_id"].as_str().cmp(&b["result_id"].as_str()));
    entries
}

/// Text lines for [`superseded_results`] entries (none when empty).
fn superseded_lines(entries: &Value) -> Vec<String> {
    let entries = entries.as_array().cloned().unwrap_or_default();
    if entries.is_empty() {
        return Vec::new();
    }
    let mut lines = vec![
        String::new(),
        "Superseded results (#2342; history, still verified; neither orphans nor support):".into(),
    ];
    for entry in &entries {
        lines.push(format!(
            "  {} (argument {}, superseded by {}; conclusion {})",
            entry["result_id"].as_str().unwrap_or_default(),
            entry["argument_id"].as_str().unwrap_or_default(),
            entry["superseded_by"].as_str().unwrap_or_default(),
            entry["conclusion_statement_id"]
                .as_str()
                .unwrap_or_default(),
        ));
    }
    lines
}

/// The report. `checkout` is read for Solution imports, declaration modules
/// and the transcription heuristics.
pub fn report(checkout: &Path, corpus: &Corpus, root: &str, by: GroupBy) -> Value {
    let records = Records::from_corpus(corpus);
    let flags = crate::frontier::transcription_flags(checkout, &records);
    let frontier = thickness::frontier_inputs(root, &records, &flags);
    let mut report = build(checkout, &records, &frontier, by);
    report["superseded_results"] = json!(superseded_results(corpus));
    report
}

/// The number of disconnected verified results (`disconnected_result_count`
/// of [`report`], transcriptions included), without the contact search.
pub fn disconnected_count(checkout: &Path, corpus: &Corpus, root: &str) -> usize {
    let records = Records::from_corpus(corpus);
    let flags = crate::frontier::transcription_flags(checkout, &records);
    let frontier = thickness::frontier_inputs(root, &records, &flags);
    place(&records, &frontier)
        .iter()
        .filter(|placement| placement.state != REACHING)
        .count()
}

/// A verified result reaches the root: its argument's conclusion is on a
/// root path (or supports a verified refutation of a recorded rival of one).
pub const REACHING: &str = "reaching";
/// The state and standing of a superseded argument's result (#2342) in
/// [`placement_changes`]: history, neither an orphan nor support.
pub const SUPERSEDED: &str = "superseded";
/// A verified result that is in none of the placed or planned states.
pub const UNPLACED: &str = "unplaced";

/// The placement states of a verified result (owner decision 2026-11-27,
/// `docs/decisions/2026-11-27-01-reaching-root-curation-target.md`), in the
/// order they are tried, with their report titles.
pub const STATES: [(&str, &str); 5] = [
    (REACHING, "reaching the root"),
    ("placed_diagnostic", "placed diagnostic"),
    ("placed_rival", "placed rival"),
    ("planned", "planned"),
    (UNPLACED, "unplaced"),
];

/// One verified result and its placement state.
pub struct Placement<'a> {
    pub result: &'a Record,
    pub argument: &'a Record,
    /// One of the [`STATES`] keys.
    pub state: &'static str,
    /// What places it: the relation or the plan target (none for `reaching`
    /// and `unplaced`).
    pub via: Option<Value>,
    /// The transcription kind, when the result is a transcription
    /// (invariant 16). A transcription's state is computed like any other.
    pub transcription: Option<String>,
    /// For a `reaching` result, how it reaches ([`provenance`]); none
    /// otherwise.
    pub provenance: Option<Value>,
}

/// A substantive (non-transcription) derivation whose conclusion reaches the
/// root through verified non-transcription arguments that avoid its own
/// premises.
pub const SUBSTANTIVE: &str = "substantive";

/// The provenance categories of a `reaching` result ([`provenance`]), in the
/// order they are tried, with their report titles. Navigation, not warrant:
/// none of them closes or supports anything; they say what the placement
/// rests on (docs/corpus-model.md, "Result placement").
pub const PROVENANCES: [(&str, &str); 9] = [
    ("loop_back", "loop-back"),
    ("registration_bare", "bare-premise strength registration"),
    ("transcription_self", "itself a transcription"),
    (
        RESTATES_CONCLUSION,
        "restates its conclusion over free parameters (#2190)",
    ),
    (
        "transcription_closed",
        "only through transcriptions with closed premises (rule (d))",
    ),
    (
        "transcription_open",
        "only through a transcription with an open premise",
    ),
    ("unverified_route", "unverified route"),
    ("refutation_support", "refutation support"),
    (SUBSTANTIVE, "substantive derivation"),
];

/// The upward index of the reaching walk's edges: premise -> edges.
struct Upward<'f> {
    edges: HashMap<&'f str, Vec<&'f RootEdge>>,
}

impl<'f> Upward<'f> {
    fn new(edges: &'f [RootEdge]) -> Self {
        let mut index: HashMap<&str, Vec<&RootEdge>> = HashMap::new();
        for edge in edges {
            index.entry(edge.premise.as_str()).or_default().push(edge);
        }
        for list in index.values_mut() {
            list.sort_by(|left, right| {
                (&left.argument_id, &left.conclusion).cmp(&(&right.argument_id, &right.conclusion))
            });
        }
        Self { edges: index }
    }

    /// A shortest path from `start` up to `root` through `allowed` edges
    /// that never enters a `blocked` statement, as the edges taken in order;
    /// `None` when there is none.
    fn path(
        &self,
        start: &str,
        root: &str,
        blocked: &BTreeSet<&str>,
        allowed: &dyn Fn(&RootEdge) -> bool,
    ) -> Option<Vec<&'f RootEdge>> {
        if start == root {
            return Some(Vec::new());
        }
        let mut parent: HashMap<&str, &RootEdge> = HashMap::new();
        let mut seen: std::collections::HashSet<&str> = std::collections::HashSet::from([start]);
        let mut queue = std::collections::VecDeque::from([start.to_owned()]);
        while let Some(current) = queue.pop_front() {
            for edge in self.edges.get(current.as_str()).into_iter().flatten() {
                let next = edge.conclusion.as_str();
                if !allowed(edge) || blocked.contains(next) || !seen.insert(next) {
                    continue;
                }
                parent.insert(next, edge);
                if next == root {
                    let mut path = vec![*edge];
                    let mut node = edge.premise.as_str();
                    while node != start {
                        let edge = parent[node];
                        path.push(edge);
                        node = edge.premise.as_str();
                    }
                    path.reverse();
                    return Some(path);
                }
                queue.push_back(next.to_owned());
            }
        }
        None
    }
}

/// What the provenance walk knows about transcription arguments: whether all
/// of an argument's premises are closed (rule (d) carries closure through it)
/// and whether its transcription kind is declared on every result.
struct TranscriptionSteps<'a> {
    premises_closed: HashMap<&'a str, bool>,
    declared: HashMap<&'a str, bool>,
}

impl<'a> TranscriptionSteps<'a> {
    fn new(records: &Records<'a>, frontier: &FrontierInputs) -> Self {
        let mut declared: HashMap<&str, bool> = HashMap::new();
        for result in &records.results {
            if let Some(kind) = frontier.transcription_results.get(text(result, "id")) {
                let entry = declared.entry(text(result, "argument_id")).or_insert(true);
                *entry &= kind.declared;
            }
        }
        let premises_closed = records
            .arguments
            .iter()
            .filter(|argument| declared.contains_key(text(argument, "id")))
            .map(|argument| {
                (
                    text(argument, "id"),
                    list(argument, "premise_statement_ids")
                        .iter()
                        .all(|premise| frontier.closed.contains(*premise)),
                )
            })
            .collect();
        Self {
            premises_closed,
            declared,
        }
    }

    fn closed(&self, argument: &str) -> bool {
        self.premises_closed.get(argument).copied().unwrap_or(false)
    }
}

/// The provenance of one `reaching` result, first match wins:
///
/// 1. `loop_back`: its conclusion reaches the root only through a path that
///    re-enters one of its own premises (no path avoids them), so the
///    derivation adds no root contact its premise did not already have.
/// 2. `registration_bare`: the argument backs a strength registration and
///    every premise is bare (no stating claim, no support) and unclosed.
/// 3. `transcription_self`: the result is itself a transcription (invariant
///    16); it contributes at most rule (d) closure. `restates_conclusion`
///    takes its place when the result instead declares a checked lemma
///    showing that its premises restate its conclusion over free parameters
///    (#2190): connected only, at most rule (d) closure.
/// 4. `substantive`: its conclusion reaches the root through verified
///    non-transcription arguments only, avoiding its premises.
/// 5. `transcription_closed`: every such path enters a transcription, and
///    some path enters only transcriptions whose premises are all closed, so
///    rule (d) carries closure through them: closure, no independent warrant.
/// 6. `transcription_open`: every such path enters a transcription with an
///    open premise, which carries neither closure nor warrant.
/// 7. `unverified_route`: every such path enters an argument record without
///    a verified result (admitted by the walk where the conclusion is not
///    routed).
///
/// `refutation_support` (or `transcription_self`, `restates_conclusion`) applies when the
/// conclusion is not on a root route but supports a verified refutation of a
/// recorded rival of a root-path statement.
///
/// The JSON carries the category, a shortest witnessing `route` (statement,
/// argument, statement, ..., root) and, for each transcription argument on
/// it, whether its kind is declared and whether all its premises are closed.
/// A `loop_back` route is one that re-enters a premise, listed under
/// `reentered_premises`.
fn provenance(
    upward: &Upward,
    frontier: &FrontierInputs,
    steps: &TranscriptionSteps,
    argument: &Record,
    self_kind: Option<&str>,
) -> Value {
    // The category a closure-exempt result takes itself (step 3).
    let self_category = self_kind.map(|kind| {
        if kind == RESTATES_CONCLUSION {
            RESTATES_CONCLUSION
        } else {
            "transcription_self"
        }
    });
    let conclusion = text(argument, "conclusion_statement_id");
    let premises: BTreeSet<&str> = list(argument, "premise_statement_ids")
        .into_iter()
        .filter(|premise| *premise != conclusion)
        .collect();
    let root = frontier.root.as_str();
    let route_json = |path: &[&RootEdge]| -> Value {
        let mut route = vec![json!(conclusion)];
        for edge in path {
            route.push(json!(edge.argument_id));
            route.push(json!(edge.conclusion));
        }
        Value::Array(route)
    };
    let transcriptions = |path: &[&RootEdge]| -> Value {
        Value::Array(
            path.iter()
                .filter(|edge| edge.kind == EdgeKind::Transcription)
                .map(|edge| {
                    let id = edge.argument_id.as_str();
                    json!({
                        "argument_id": id,
                        "declared": steps.declared.get(id).copied().unwrap_or(false),
                        "premises_closed": steps.closed(id),
                    })
                })
                .collect(),
        )
    };
    if !frontier.reaching_root.contains(conclusion) {
        let category = self_category.unwrap_or("refutation_support");
        return json!({"category": category, "route": Value::Null});
    }
    let any = |_: &RootEdge| true;
    let Some(free) = upward.path(conclusion, root, &premises, &any) else {
        let looped = upward
            .path(conclusion, root, &BTreeSet::new(), &any)
            .unwrap_or_default();
        let reentered: Vec<&str> = looped
            .iter()
            .map(|edge| edge.conclusion.as_str())
            .filter(|statement| premises.contains(statement))
            .collect();
        return json!({
            "category": "loop_back",
            "route": route_json(&looped),
            "reentered_premises": reentered,
        });
    };
    let bare_registration = frontier
        .registration_arguments
        .contains(text(argument, "id"))
        && !premises.is_empty()
        && premises.iter().all(|premise| {
            frontier.statement_depths.get(*premise).copied() == Some("bare")
                && !frontier.closed.contains(*premise)
        });
    let sound = |edge: &RootEdge| edge.kind == EdgeKind::Sound;
    let closed = |edge: &RootEdge| {
        edge.kind == EdgeKind::Sound
            || (edge.kind == EdgeKind::Transcription && steps.closed(&edge.argument_id))
    };
    let transcribed = |edge: &RootEdge| edge.kind != EdgeKind::Unverified;
    let best = upward
        .path(conclusion, root, &premises, &sound)
        .map(|path| (SUBSTANTIVE, path))
        .or_else(|| {
            upward
                .path(conclusion, root, &premises, &closed)
                .map(|path| ("transcription_closed", path))
        })
        .or_else(|| {
            upward
                .path(conclusion, root, &premises, &transcribed)
                .map(|path| ("transcription_open", path))
        })
        .unwrap_or(("unverified_route", free));
    let (category, path) = if bare_registration {
        ("registration_bare", best.1)
    } else if let Some(category) = self_category {
        (category, best.1)
    } else {
        best
    };
    json!({
        "category": category,
        "route": route_json(&path),
        "transcription_arguments": transcriptions(&path),
    })
}

/// Counts per provenance category, every category listed (zero included).
fn provenance_counts<'p, 'a: 'p>(placements: impl Iterator<Item = &'p Placement<'a>>) -> Value {
    let mut counts: Map<String, Value> = PROVENANCES
        .iter()
        .map(|(key, _)| ((*key).to_owned(), json!(0)))
        .collect();
    for placement in placements {
        if let Some(category) = placement
            .provenance
            .as_ref()
            .and_then(|value| value["category"].as_str())
            && let Some(entry) = counts.get_mut(category)
        {
            *entry = json!(entry.as_u64().unwrap_or(0) + 1);
        }
    }
    Value::Object(counts)
}

fn provenance_line(counts: &Value) -> String {
    PROVENANCES
        .iter()
        .map(|(key, title)| format!("{title} {}", counts[*key].as_u64().unwrap_or(0)))
        .collect::<Vec<_>>()
        .join("; ")
}

/// The placement state of every verified result, first match wins:
///
/// 1. `reaching`: its argument's conclusion reaches the root by the
///    route-aware walk (`reaching_root_statements`), or the argument supports
///    a verified refutation of a recorded rival of a root-path statement.
/// 2. `placed_diagnostic`: a premise-free result (control, model,
///    countermodel or consistency check) whose result or argument is the
///    subject of a `tests` relation whose object is a root-path statement or
///    a root-path argument.
/// 3. `placed_rival`: its conclusion is a typed rival of a root-path
///    statement: `alternative_to` or `attacks` between the conclusion and a
///    root-path statement (either direction: both record a competing
///    position), the argument `attacks` or `refutes` a root-path statement,
///    or a root-path argument `attacks` or `refutes` the conclusion.
/// 4. `planned`: the conclusion carries a `connection_plan` that is valid by
///    `truth check`'s rule and whose target is a root-path statement.
/// 5. `unplaced`: anything else.
///
/// "Root-path statement" is the `reaching` notion: a statement reaching the
/// root or supporting a verified refutation of a recorded rival of one. A
/// "root-path argument" has a verified result and either concludes a
/// root-path statement or is itself such a verified refutation; an
/// unverified argument record is not a path.
/// Placement is navigation, not warrant: nothing here closes, supports or
/// attacks a statement.
pub fn place<'a>(records: &Records<'a>, frontier: &FrontierInputs) -> Vec<Placement<'a>> {
    let reaching = &frontier.reaching_root;
    let (support, refuters) = refutation_support(records, reaching);
    let on_path = |statement: &str| reaching.contains(statement) || support.contains(statement);
    let arguments: HashMap<&str, &Record> = records
        .arguments
        .iter()
        .map(|argument| (text(argument, "id"), *argument))
        .collect();
    // A root-path argument has a verified result: an unverified argument
    // record is not a real path. Every refuter is verified already.
    let verified: std::collections::HashSet<&str> = records
        .results
        .iter()
        .filter(|result| matches!(text(result, "status"), "solution-present" | "verified"))
        .map(|result| text(result, "argument_id"))
        .collect();
    let argument_on_path = |id: &str| {
        verified.contains(id)
            && (refuters.contains(id)
                || arguments
                    .get(id)
                    .is_some_and(|argument| on_path(text(argument, "conclusion_statement_id"))))
    };
    // Relations by endpoint id, so each result scans only its own.
    let mut by_endpoint: HashMap<&str, Vec<&Record>> = HashMap::new();
    for relation in &records.relations {
        let (subject, object) = (text(relation, "subject_id"), text(relation, "object_id"));
        by_endpoint.entry(subject).or_default().push(relation);
        if object != subject {
            by_endpoint.entry(object).or_default().push(relation);
        }
    }
    let statements: HashMap<&str, &Record> = records
        .statements
        .iter()
        .map(|statement| (text(statement, "id"), *statement))
        .collect();
    let statement_ids: std::collections::HashSet<&str> = statements.keys().copied().collect();
    let relation_via = |relation: &Record| {
        json!({
            "relation_id": text(relation, "id"),
            "predicate": text(relation, "predicate"),
            "subject_kind": text(relation, "subject_kind"),
            "subject_id": text(relation, "subject_id"),
            "object_kind": text(relation, "object_kind"),
            "object_id": text(relation, "object_id"),
        })
    };
    let upward = frontier.root_edges.as_deref().map(Upward::new);
    let steps = TranscriptionSteps::new(records, frontier);
    let mut placements = Vec::new();
    for result in &records.results {
        if !matches!(text(result, "status"), "solution-present" | "verified") {
            continue;
        }
        let Some(&argument) = arguments.get(text(result, "argument_id")) else {
            continue;
        };
        let (result_id, argument_id) = (text(result, "id"), text(argument, "id"));
        let conclusion = text(argument, "conclusion_statement_id");
        let premise_free = list(argument, "premise_statement_ids").is_empty();
        // The relations naming the result, its argument or its conclusion, in
        // relation-id order so the reported placing relation is deterministic.
        let mut candidates: Vec<&Record> = [result_id, argument_id, conclusion]
            .iter()
            .flat_map(|id| by_endpoint.get(id).into_iter().flatten().copied())
            .collect();
        candidates.sort_by_key(|relation| text(relation, "id"));
        candidates.dedup_by(|left, right| std::ptr::eq(*left, *right));
        let (state, via): (&'static str, Option<Value>) =
            if on_path(conclusion) || refuters.contains(argument_id) {
                (REACHING, None)
            } else if let Some(relation) = candidates.iter().find(|relation| {
                premise_free
                    && text(relation, "predicate") == "tests"
                    && match text(relation, "subject_kind") {
                        "result" => text(relation, "subject_id") == result_id,
                        "argument" => text(relation, "subject_id") == argument_id,
                        _ => false,
                    }
                    && match text(relation, "object_kind") {
                        "statement" => on_path(text(relation, "object_id")),
                        "argument" => argument_on_path(text(relation, "object_id")),
                        _ => false,
                    }
            }) {
                ("placed_diagnostic", Some(relation_via(relation)))
            } else if let Some(relation) = candidates.iter().find(|relation| {
                let (subject, object) = (text(relation, "subject_id"), text(relation, "object_id"));
                let statement_object = text(relation, "object_kind") == "statement";
                match (text(relation, "predicate"), text(relation, "subject_kind")) {
                    ("alternative_to" | "attacks", "statement") if statement_object => {
                        (subject == conclusion && on_path(object))
                            || (object == conclusion && on_path(subject))
                    }
                    ("attacks" | "refutes", "argument") if statement_object => {
                        (subject == argument_id && on_path(object))
                            || (object == conclusion && argument_on_path(subject))
                    }
                    _ => false,
                }
            }) {
                ("placed_rival", Some(relation_via(relation)))
            } else if let Some(target) = statements
                .get(conclusion)
                .filter(|statement| {
                    crate::check::validate_connection_plan(statement, &statement_ids).is_ok()
                })
                .and_then(|statement| crate::connectivity::plan_target(statement))
                .filter(|target| on_path(target))
            {
                ("planned", Some(json!({"plan_target_statement_id": target})))
            } else {
                (UNPLACED, None)
            };
        let transcription = frontier
            .transcription_results
            .get(result_id)
            .map(|kind| kind.kind.clone());
        // No provenance without the walk's edges (inputs read from a report
        // JSON): every result would look like a loop-back.
        let provenance = upward
            .as_ref()
            .filter(|_| state == REACHING)
            .map(|upward| provenance(upward, frontier, &steps, argument, transcription.as_deref()));
        placements.push(Placement {
            result,
            argument,
            state,
            via,
            transcription,
            provenance,
        });
    }
    placements
}

/// The argument fields a result's placement depends on: its identity,
/// conclusion, premises and commitments.
fn argument_signature(argument: &Record) -> (String, String, BTreeSet<String>, BTreeSet<String>) {
    let owned = |field: &str| {
        list(argument, field)
            .into_iter()
            .map(str::to_owned)
            .collect()
    };
    (
        text(argument, "id").to_owned(),
        text(argument, "conclusion_statement_id").to_owned(),
        owned("premise_statement_ids"),
        owned("commitment_statement_ids"),
    )
}

/// The placement gate (owner decision 2026-11-27): every verified result at
/// the head that is new since the base (no verified result with its ID
/// there), whose argument changed (another argument, or another conclusion,
/// premise or commitment set), or that was placed at the base and is
/// unplaced now must not be [`UNPLACED`]. Other unplaced results are the
/// backlog: reported, never failed. Both corpora are judged by this
/// binary's rules ("head rules on base data"); `checkout`s supply the Lean
/// files of the transcription heuristics.
///
/// A successor inherits its predecessor's placement standing (owner decision
/// 2026-12-03, #2350): a new result of an argument that supersedes others
/// (#2342) is backlog, not judged, when every argument it supersedes had
/// verified results at the base and all of them were unplaced there; a
/// predecessor itself superseding others within the same diff is followed
/// back to the base.
/// Supersession never creates placement debt and never hides it: a
/// successor of a result placed at the base, or of one that is new since the
/// base (itself gated), is judged like any new result.
pub fn gate(
    head_checkout: &Path,
    head: &Corpus,
    head_root: &str,
    base_checkout: &Path,
    base: &Corpus,
    base_root: &str,
    base_label: &str,
) -> Value {
    let head_records = Records::from_corpus(head);
    let head_flags = crate::frontier::transcription_flags(head_checkout, &head_records);
    let head_frontier = thickness::frontier_inputs(head_root, &head_records, &head_flags);
    let head_places = place(&head_records, &head_frontier);
    let base_records = Records::from_corpus(base);
    let base_flags = crate::frontier::transcription_flags(base_checkout, &base_records);
    let base_frontier = thickness::frontier_inputs(base_root, &base_records, &base_flags);
    let base_places: HashMap<&str, (&str, _)> = place(&base_records, &base_frontier)
        .into_iter()
        .map(|placement| {
            (
                text(placement.result, "id"),
                (placement.state, argument_signature(placement.argument)),
            )
        })
        .collect();
    let label = |id: &str| -> String {
        head.get("statements", id)
            .map(|record| text(&record.fields, "label").to_owned())
            .unwrap_or_default()
    };
    let inherited = inherited_backlog(head, &base_records, &base_frontier);
    let mut judged = Vec::new();
    let mut backlog = Vec::new();
    for placement in &head_places {
        let id = text(placement.result, "id");
        let argument_id = text(placement.argument, "id");
        let change = match base_places.get(id) {
            None if inherited.contains_key(argument_id) => None,
            None => Some("new"),
            Some((_, signature)) if *signature != argument_signature(placement.argument) => {
                Some("argument_changed")
            }
            Some((state, _)) if *state != UNPLACED && placement.state == UNPLACED => {
                Some("placement_lost")
            }
            Some(_) => None,
        };
        let conclusion = text(placement.argument, "conclusion_statement_id");
        let mut entry = json!({
            "result_id": id,
            "argument_id": argument_id,
            "conclusion_statement_id": conclusion,
            "conclusion_label": label(conclusion),
            "state": placement.state,
            "placed_by": placement.via,
            "transcription": placement.transcription,
            "provenance": placement.provenance,
            "change": change,
        });
        if let Some(predecessors) = inherited.get(argument_id) {
            entry["inherited_from"] = json!(predecessors);
        }
        match change {
            Some(_) => judged.push(entry),
            None if placement.state == UNPLACED => backlog.push(entry),
            None => {}
        }
    }
    let offending: Vec<&Value> = judged
        .iter()
        .filter(|entry| entry["state"] == UNPLACED)
        .collect();
    let judged_counts = {
        let mut counts: Map<String, Value> = STATES
            .iter()
            .map(|(key, _)| ((*key).to_owned(), json!(0)))
            .collect();
        for entry in &judged {
            let key = entry["state"].as_str().unwrap_or_default();
            if let Some(value) = counts.get_mut(key) {
                *value = json!(value.as_u64().unwrap_or(0) + 1);
            }
        }
        Value::Object(counts)
    };
    // Heuristic transcriptions without a declared kind, new at the head (the
    // result is new, or newly flagged). A warning, never a failure: the
    // heuristic also flags real multi-step proofs, and a record cannot
    // declare a result not to be a transcription.
    let undeclared = |frontier: &FrontierInputs| -> BTreeSet<String> {
        frontier
            .transcription_results
            .iter()
            .filter(|(_, kind)| !kind.declared)
            .map(|(id, _)| id.clone())
            .collect()
    };
    let (head_undeclared, base_undeclared) =
        (undeclared(&head_frontier), undeclared(&base_frontier));
    let undeclared_warnings: Vec<Value> = head_places
        .iter()
        .filter(|placement| {
            let id = text(placement.result, "id");
            head_undeclared.contains(id) && !base_undeclared.contains(id)
        })
        .map(|placement| {
            let conclusion = text(placement.argument, "conclusion_statement_id");
            json!({
                "result_id": text(placement.result, "id"),
                "conclusion_statement_id": conclusion,
                "conclusion_label": label(conclusion),
                "heuristic_kind": placement.transcription,
                "state": placement.state,
            })
        })
        .collect();
    let judged_provenance = {
        let mut counts: Map<String, Value> = PROVENANCES
            .iter()
            .map(|(key, _)| ((*key).to_owned(), json!(0)))
            .collect();
        for entry in &judged {
            if let Some(value) = entry["provenance"]["category"]
                .as_str()
                .and_then(|key| counts.get_mut(key))
            {
                *value = json!(value.as_u64().unwrap_or(0) + 1);
            }
        }
        Value::Object(counts)
    };
    let root_known = head.get("statements", head_root).is_some();
    json!({
        "root": head_root,
        "root_known": root_known,
        "base": base_label,
        "passed": root_known && offending.is_empty(),
        "head_state_counts": state_counts(head_places.iter()),
        "head_provenance_counts": provenance_counts(head_places.iter()),
        "judged_provenance_counts": judged_provenance,
        "undeclared_transcription_warnings": undeclared_warnings,
        "head_transcription_state_counts": state_counts(
            head_places.iter().filter(|placement| placement.transcription.is_some())),
        "judged_state_counts": judged_counts,
        "judged": judged,
        "offending": offending,
        "backlog_count": backlog.len(),
        "backlog_transcription_count": backlog.iter().filter(|entry| !entry["transcription"].is_null()).count(),
        "backlog_inherited_count": backlog.iter().filter(|entry| !entry["inherited_from"].is_null()).count(),
        "backlog": backlog,
        "superseded_results": superseded_results(head),
    })
}

/// The head arguments whose new results inherit backlog standing from the
/// arguments they supersede ([`gate`]), each mapped to the base arguments
/// its standing comes from. A predecessor absent at the base is followed
/// back through its own predecessors (a chain superseded within one diff), so
/// a successor inherits when every chain ends in base arguments that had
/// verified results there, all unplaced. A chain reaching a base argument
/// with a placed result, or an argument new since the base that supersedes
/// nothing (itself gated), leaves the successor judged.
fn inherited_backlog(
    head: &Corpus,
    base_records: &Records<'_>,
    base_frontier: &FrontierInputs,
) -> HashMap<String, Vec<String>> {
    let mut base_states: HashMap<&str, Vec<&str>> = HashMap::new();
    for placement in place(base_records, base_frontier) {
        base_states
            .entry(text(placement.argument, "id"))
            .or_default()
            .push(placement.state);
    }
    let mut predecessors: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for argument in head.records("arguments") {
        if let Some(by) = crate::supersession::superseded_by(argument) {
            predecessors
                .entry(by)
                .or_default()
                .push(text(argument, "id"));
        }
    }
    // The base arguments `argument`'s standing comes from, when all of them
    // were unplaced there; `None` when any chain ends elsewhere.
    fn base_backlog<'a>(
        argument: &'a str,
        base_states: &HashMap<&str, Vec<&str>>,
        predecessors: &BTreeMap<&'a str, Vec<&'a str>>,
        seen: &mut BTreeSet<&'a str>,
    ) -> Option<BTreeSet<&'a str>> {
        if let Some(states) = base_states.get(argument) {
            return (!states.is_empty() && states.iter().all(|state| *state == UNPLACED))
                .then(|| BTreeSet::from([argument]));
        }
        if !seen.insert(argument) {
            return None;
        }
        let olds = predecessors.get(argument)?;
        let mut sources = BTreeSet::new();
        for old in olds {
            sources.extend(base_backlog(old, base_states, predecessors, seen)?);
        }
        Some(sources)
    }
    predecessors
        .iter()
        .filter_map(|(successor, olds)| {
            let mut sources = BTreeSet::new();
            for old in olds {
                let mut seen = BTreeSet::from([*successor]);
                sources.extend(base_backlog(old, &base_states, &predecessors, &mut seen)?);
            }
            Some((
                (*successor).to_owned(),
                sources.into_iter().map(str::to_owned).collect(),
            ))
        })
        .collect()
}

/// [`gate`] against a Git revision of `checkout`, read from its committed
/// corpus and Lean files ([`crate::frontier::base_tree`]), never by running
/// its tooling. `root` is `None` for the default frontier root.
pub fn revision_gate(
    checkout: &Path,
    head: &Corpus,
    head_root: &str,
    revision: &str,
    root: Option<&str>,
) -> Result<Value, String> {
    let tree = crate::frontier::base_tree(checkout, revision)?;
    let base = Corpus::load(tree.path()).map_err(|error| {
        format!(
            "corpus at {revision} failed: {}: {}",
            error.path, error.message
        )
    })?;
    let base_root = root.unwrap_or(thickness::DEFAULT_ROOT);
    Ok(gate(
        checkout,
        head,
        head_root,
        tree.path(),
        &base,
        base_root,
        revision,
    ))
}

/// The text form of [`gate`]. Statement IDs are left for the caller's alias
/// humanization.
pub fn format_gate(report: &Value) -> String {
    let root = report["root"].as_str().unwrap_or_default();
    if report["root_known"] != true {
        return format!("unknown root statement {root}");
    }
    let verdict = if report["passed"] == true {
        "passed"
    } else {
        "FAILED"
    };
    let judged = report["judged"].as_array().cloned().unwrap_or_default();
    let mut lines = vec![
        format!(
            "Placement gate against {} (root {root}; head rules on base data): {verdict}",
            report["base"].as_str().unwrap_or_default()
        ),
        format!(
            "judged results (new, argument changed, or placement lost since the base): {}; {}",
            judged.len(),
            states_line(&report["judged_state_counts"], 0)
        ),
        format!(
            "  how the judged reaching results reach (plumbing, not warrant): {}",
            provenance_line(&report["judged_provenance_counts"])
        ),
        format!(
            "backlog (pre-existing unplaced results, reported, not failed): {} ({} transcription; {} successors inheriting a superseded result's backlog standing)",
            report["backlog_count"],
            report["backlog_transcription_count"],
            report["backlog_inherited_count"]
        ),
        format!(
            "every verified result at the head: {}",
            states_line(&report["head_state_counts"], 0)
        ),
        format!(
            "transcriptions among them: {}",
            states_line(&report["head_transcription_state_counts"], 0)
        ),
        format!(
            "how every reaching result at the head reaches: {}",
            provenance_line(&report["head_provenance_counts"])
        ),
    ];
    let judged_reaching: Vec<&Value> = judged
        .iter()
        .filter(|entry| {
            entry["provenance"]["category"]
                .as_str()
                .is_some_and(|category| category != SUBSTANTIVE)
        })
        .collect();
    let undeclared = report["undeclared_transcription_warnings"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    if !undeclared.is_empty() {
        lines.push(String::new());
        lines.push(
            "Warning (not failed): the transcription heuristic flags these new or newly flagged \
             results, and they declare no `transcription` kind. If the proof only applies or \
             repackages a premise (invariant 16), declare the kind and begin the description \
             with \"Transcription (<kind>):\"; if it is a real multi-step derivation, say so \
             in the PR (the heuristic also flags those):"
                .into(),
        );
        for entry in &undeclared {
            lines.push(format!(
                "  {} (result {}; heuristic {})",
                entry["conclusion_statement_id"]
                    .as_str()
                    .unwrap_or_default(),
                entry["result_id"].as_str().unwrap_or_default(),
                entry["heuristic_kind"].as_str().unwrap_or_default(),
            ));
        }
    }
    if !judged_reaching.is_empty() {
        lines.push(String::new());
        lines.push(
            "Judged results that reach the root without a substantive derivation (placed, \
             not failed). A transcription_closed route carries rule (d) closure to the \
             root but no independent warrant, and transcription_self and restates_conclusion \
             contribute at most rule (d) closure; loop-back, bare-registration, open-transcription and \
             unverified routes add no support to the root. Report each by its category:"
                .into(),
        );
        for entry in judged_reaching {
            lines.push(format!(
                "  {} (result {}): {}",
                entry["conclusion_statement_id"]
                    .as_str()
                    .unwrap_or_default(),
                entry["result_id"].as_str().unwrap_or_default(),
                entry["provenance"]["category"].as_str().unwrap_or_default(),
            ));
        }
    }
    let offending = report["offending"].as_array().cloned().unwrap_or_default();
    if !offending.is_empty() {
        lines.push(String::new());
        lines.push(
            "Each result below is unplaced: its conclusion neither reaches the root nor is a \
             placed diagnostic, a placed rival or planned. The honest options \
             (docs/decisions/2026-11-27-01-reaching-root-curation-target.md; AGENTS.md, \
             \"Connect every library to the case\"):"
                .into(),
        );
        for option in [
            "1. a real derivation from its conclusion to a root-path statement (or support for a \
             verified refutation of a recorded rival of one);",
            "2. for a premise-free control, model, countermodel or consistency check, a `tests` \
             relation from its result or argument to the root-path statement, or argument \
             concluding one, that it actually tests;",
            "3. a typed rival relation (`alternative_to`, `attacks` or `refutes`) between its \
             conclusion or argument and the root-path statement it genuinely competes with;",
            "4. a `connection_plan` on its conclusion naming a root-path target statement, the \
             exact missing bridge and its blocker.",
        ] {
            lines.push(format!("  {option}"));
        }
        lines.push(
            "Contrived edges and tautological bridges are not acceptable: reviewers check the \
             meaning of every new edge, and a link or bridge added only to pass this gate is a \
             P1 finding."
                .into(),
        );
        for entry in &offending {
            let change = match entry["change"].as_str() {
                Some("new") => "new result",
                Some("argument_changed") => "argument changed",
                _ => "placed at the base, unplaced now",
            };
            lines.push(format!(
                "  {} (result {}; {change}{})",
                entry["conclusion_statement_id"]
                    .as_str()
                    .unwrap_or_default(),
                entry["result_id"].as_str().unwrap_or_default(),
                entry["transcription"]
                    .as_str()
                    .map(|kind| format!("; transcription {kind}"))
                    .unwrap_or_default(),
            ));
        }
    }
    lines.extend(superseded_lines(&report["superseded_results"]));
    lines.join("\n")
}

/// Counts per state, every state listed (zero included).
fn state_counts<'p, 'a: 'p>(placements: impl Iterator<Item = &'p Placement<'a>>) -> Value {
    let mut counts: Map<String, Value> = STATES
        .iter()
        .map(|(key, _)| ((*key).to_owned(), json!(0)))
        .collect();
    for placement in placements {
        let entry = counts.get_mut(placement.state).expect("known state");
        *entry = json!(entry.as_u64().unwrap_or(0) + 1);
    }
    Value::Object(counts)
}

/// The standings a progress report keeps apart (AGENTS.md, "Placement is
/// plumbing, not warrant"; owner decision 2026-11-27), plus `unplaced` for a
/// result in none of them, in report order, with their titles.
pub const STANDINGS: [(&str, &str); 5] = [
    ("established", "established"),
    (
        "conditionally_supported",
        "conditionally supported by a substantive derivation",
    ),
    ("connected_only", "connected only"),
    ("planned", "planned"),
    (UNPLACED, "unplaced (none of the four standings)"),
];

/// The standing of a result in placement `state` with provenance `category`
/// (AGENTS.md, "Placement is plumbing, not warrant"):
///
/// 1. `established`: it reaches the root and its conclusion is among the
///    frontier's established statements;
/// 2. `conditionally_supported`: it reaches the root by a `substantive`
///    derivation, or by `refutation_support` (support for that refutation of
///    a recorded rival only, not for a root route);
/// 3. `connected_only`: it reaches the root by any other provenance
///    (`transcription_closed`, `transcription_self`, `restates_conclusion`,
///    `transcription_open`, `loop_back`, `registration_bare`,
///    `unverified_route`), or it is a placed diagnostic or placed rival;
/// 4. `planned`: its conclusion's `connection_plan` targets a root-path
///    statement;
///
/// and `unplaced` otherwise. A standing is a report category, not warrant.
pub fn standing(state: &str, category: Option<&str>, conclusion_established: bool) -> &'static str {
    match state {
        REACHING if conclusion_established => "established",
        REACHING => match category {
            Some(SUBSTANTIVE | "refutation_support") => "conditionally_supported",
            _ => "connected_only",
        },
        "placed_diagnostic" | "placed_rival" => "connected_only",
        "planned" => "planned",
        _ => UNPLACED,
    }
}

/// Every verified result's placement state, provenance key and standing,
/// by result id.
fn standings(checkout: &Path, corpus: &Corpus, root: &str) -> BTreeMap<String, Value> {
    let records = Records::from_corpus(corpus);
    let flags = crate::frontier::transcription_flags(checkout, &records);
    let frontier = thickness::frontier_inputs(root, &records, &flags);
    let superseded = superseded_results(corpus).into_iter().map(|entry| {
        (
            entry["result_id"].as_str().unwrap_or_default().to_owned(),
            json!({
                "argument_id": entry["argument_id"],
                "conclusion_statement_id": entry["conclusion_statement_id"],
                "state": SUPERSEDED,
                "provenance": null,
                "standing": SUPERSEDED,
            }),
        )
    });
    place(&records, &frontier)
        .into_iter()
        .map(|placement| {
            let conclusion = text(placement.argument, "conclusion_statement_id");
            let category = placement
                .provenance
                .as_ref()
                .and_then(|value| value["category"].as_str())
                .map(str::to_owned);
            let standing = standing(
                placement.state,
                category.as_deref(),
                frontier.established.contains(conclusion),
            );
            (
                text(placement.result, "id").to_owned(),
                json!({
                    "argument_id": text(placement.argument, "id"),
                    "conclusion_statement_id": conclusion,
                    "state": placement.state,
                    "provenance": category,
                    "standing": standing,
                }),
            )
        })
        .chain(superseded)
        .collect()
}

/// `truth orphans --standings`: every verified result's placement state,
/// provenance key and standing at the working tree, by result id
/// (superseded results included with standing `superseded`). Standings are
/// report categories (AGENTS.md, "Placement is plumbing, not warrant"), not
/// warrant; no count is reported.
pub fn standings_report(checkout: &Path, corpus: &Corpus, root: &str) -> Value {
    let results: Map<String, Value> = standings(checkout, corpus, root).into_iter().collect();
    json!({"root": root, "results": results})
}

/// Text form of [`standings_report`]: one line per result, by standing order.
pub fn format_standings(report: &Value) -> String {
    let mut lines = vec![format!(
        "Result standings for {}",
        report["root"].as_str().unwrap_or_default()
    )];
    if let Some(results) = report["results"].as_object() {
        for (id, entry) in results {
            lines.push(format!(
                "{id}  {}  {}  {}",
                entry["standing"].as_str().unwrap_or_default(),
                entry["state"].as_str().unwrap_or_default(),
                entry["provenance"].as_str().unwrap_or("-"),
            ));
        }
    }
    lines.join("\n")
}

/// The verified results whose placement state, provenance key or standing
/// differs between `base` and `head` (both judged by this binary's rules,
/// "head rules on base data"), including results new or no longer verified
/// at the head; each change gives the base and head `state`, `provenance`
/// and `standing` (`null` when absent). Ordered by head standing
/// ([`STANDINGS`], results no longer verified last), then by result id.
/// `base_count`/`head_count`/`delta` (results not reaching the root) are a
/// scale diagnostic, not progress (owner direction 2026-11-24).
pub fn placement_changes(
    head_checkout: &Path,
    head: &Corpus,
    head_root: &str,
    base_checkout: &Path,
    base: &Corpus,
    base_root: &str,
    base_label: &str,
) -> Value {
    let head_standings = standings(head_checkout, head, head_root);
    let base_standings = standings(base_checkout, base, base_root);
    let summary = |entry: Option<&Value>| {
        entry.map(|entry| {
            (
                entry["state"].clone(),
                entry["provenance"].clone(),
                entry["standing"].clone(),
            )
        })
    };
    let rank = |entry: &Value| {
        STANDINGS
            .iter()
            .position(|(key, _)| entry["head"]["standing"] == *key)
            .unwrap_or(STANDINGS.len())
    };
    let ids: BTreeSet<&String> = head_standings.keys().chain(base_standings.keys()).collect();
    let mut changes: Vec<Value> = ids
        .into_iter()
        .filter_map(|id| {
            let (old, new) = (base_standings.get(id), head_standings.get(id));
            if summary(old) == summary(new) {
                return None;
            }
            let side = |entry: Option<&Value>| {
                entry.map_or(Value::Null, |entry| {
                    json!({
                        "state": entry["state"],
                        "provenance": entry["provenance"],
                        "standing": entry["standing"],
                    })
                })
            };
            let either = new.or(old).expect("in one revision");
            Some(json!({
                "result_id": id,
                "argument_id": either["argument_id"],
                "conclusion_statement_id": either["conclusion_statement_id"],
                "base": side(old),
                "head": side(new),
            }))
        })
        .collect();
    changes.sort_by_key(|entry| rank(entry));
    let disconnected = |standings: &BTreeMap<String, Value>| {
        standings
            .values()
            .filter(|entry| entry["state"] != REACHING && entry["state"] != SUPERSEDED)
            .count()
    };
    let (base_count, head_count) = (disconnected(&base_standings), disconnected(&head_standings));
    json!({
        "root": head_root,
        "base": base_label,
        "changed": !changes.is_empty(),
        "changes": changes,
        "base_count": base_count,
        "head_count": head_count,
        "delta": head_count as i64 - base_count as i64,
    })
}

/// [`placement_changes`] against a Git revision of `checkout`, read like
/// [`revision_gate`] reads it. `root` is `None` for the default frontier
/// root, otherwise the root's uuid (a pre-migration revision is converted to
/// uuids first).
pub fn revision_changes(
    checkout: &Path,
    head: &Corpus,
    head_root: &str,
    revision: &str,
    root: Option<&str>,
) -> Result<Value, String> {
    let tree = crate::frontier::base_tree(checkout, revision)?;
    let base =
        Corpus::load(tree.path()).map_err(|error| format!("{}: {}", error.path, error.message))?;
    let base_root = root.unwrap_or(thickness::DEFAULT_ROOT);
    Ok(placement_changes(
        checkout,
        head,
        head_root,
        tree.path(),
        &base,
        base_root,
        revision,
    ))
}

/// The text form of [`placement_changes`]: the changed results by identity,
/// grouped by the standing they have now, then the scale diagnostic; exactly
/// `no change` below the heading when nothing changed. A report whose
/// `base_error` is set says the base is unavailable instead (no zero
/// baseline is assumed). Ids are left for the caller's alias humanization.
pub fn format_placement_changes(report: &Value) -> String {
    let mut lines = vec![format!(
        "result placement changes for {} since {} (placement is plumbing, not warrant)",
        report["root"].as_str().unwrap_or_default(),
        report["base"].as_str().unwrap_or_default(),
    )];
    if let Some(error) = report["base_error"].as_str() {
        lines.push(format!(
            "base unavailable, no comparison (no zero baseline is assumed): {error}"
        ));
        return lines.join("\n");
    }
    let changes = report["changes"].as_array().cloned().unwrap_or_default();
    if changes.is_empty() {
        lines.push("no change".into());
        return lines.join("\n");
    }
    let side = |side: &Value| -> String {
        if side.is_null() {
            return "absent".into();
        }
        let standing = side["standing"].as_str().unwrap_or_default();
        let title = match standing {
            UNPLACED => UNPLACED,
            _ => STANDINGS
                .iter()
                .find(|(key, _)| *key == standing)
                .map_or(standing, |(_, title)| *title),
        };
        // The placement state and provenance key, where the standing does
        // not already name them.
        match (
            side["state"].as_str().unwrap_or_default(),
            side["provenance"].as_str(),
        ) {
            (state, Some(category)) => format!("{title} ({state}, {category})"),
            ("placed_diagnostic", None) => format!("{title} (placed diagnostic)"),
            ("placed_rival", None) => format!("{title} (placed rival)"),
            _ => title.to_owned(),
        }
    };
    let groups = STANDINGS
        .iter()
        .map(|(key, title)| (Some(*key), format!("now {title}:")))
        .chain([
            (
                Some(SUPERSEDED),
                "now superseded (#2342; history, neither orphan nor support):".to_owned(),
            ),
            (None, "no longer a verified result:".to_owned()),
        ]);
    for (key, heading) in groups {
        let members: Vec<&Value> = changes
            .iter()
            .filter(|entry| entry["head"]["standing"].as_str() == key)
            .collect();
        if members.is_empty() {
            continue;
        }
        lines.push(heading);
        for entry in members {
            lines.push(format!(
                "  {} (conclusion {}): {} -> {}",
                entry["result_id"].as_str().unwrap_or_default(),
                entry["conclusion_statement_id"]
                    .as_str()
                    .unwrap_or_default(),
                side(&entry["base"]),
                side(&entry["head"]),
            ));
        }
    }
    if changes
        .iter()
        .any(|entry| entry["head"]["provenance"] == "refutation_support")
    {
        lines.push(
            "refutation_support counts as conditional support only for that refutation of a \
             recorded rival, not for a root route."
                .into(),
        );
    }
    lines.push(format!(
        "diagnostic (scale, not progress): verified results not reaching the root {} -> {}",
        report["base_count"], report["head_count"]
    ));
    lines.join("\n")
}

/// Conditional support is connection evidence, never frontier closure. Only
/// recorded statement rivals and verified argument refutations seed this walk.
fn refutation_support<'a>(
    records: &Records<'a>,
    root_path: &BTreeSet<String>,
) -> (BTreeSet<&'a str>, BTreeSet<&'a str>) {
    let arguments: HashMap<_, _> = records
        .arguments
        .iter()
        .map(|a| (text(a, "id"), *a))
        .collect();
    let verified: BTreeSet<_> = records
        .results
        .iter()
        .filter(|r| matches!(text(r, "status"), "solution-present" | "verified"))
        .map(|r| text(r, "argument_id"))
        .collect();
    let rivals: BTreeSet<_> = records
        .relations
        .iter()
        .filter(|r| {
            text(r, "predicate") == "alternative_to"
                && text(r, "subject_kind") == "statement"
                && text(r, "object_kind") == "statement"
                && root_path.contains(text(r, "object_id"))
        })
        .map(|r| text(r, "subject_id"))
        .collect();
    let mut connected_arguments = BTreeSet::new();
    let mut statements = BTreeSet::new();
    let mut pending = Vec::new();
    for relation in &records.relations {
        let id = text(relation, "subject_id");
        if text(relation, "predicate") == "refutes"
            && text(relation, "subject_kind") == "argument"
            && text(relation, "object_kind") == "statement"
            && rivals.contains(text(relation, "object_id"))
            && verified.contains(id)
            && arguments.contains_key(id)
        {
            connected_arguments.insert(id);
            pending.push(id);
        }
    }
    while let Some(id) = pending.pop() {
        for premise in list(arguments[id], "premise_statement_ids")
            .into_iter()
            .chain(list(arguments[id], "commitment_statement_ids"))
        {
            if !statements.insert(premise) {
                continue;
            }
            for (&candidate, argument) in &arguments {
                if text(argument, "conclusion_statement_id") == premise
                    && verified.contains(candidate)
                    && connected_arguments.insert(candidate)
                {
                    pending.push(candidate);
                }
            }
        }
    }
    (statements, connected_arguments)
}

fn build(checkout: &Path, records: &Records, frontier: &FrontierInputs, by: GroupBy) -> Value {
    let reaching = &frontier.reaching_root;
    let statements: BTreeMap<&str, &Record> = records
        .statements
        .iter()
        .map(|statement| (text(statement, "id"), *statement))
        .collect();
    let mut rivals: HashMap<&str, BTreeSet<&str>> = HashMap::new();
    let mut argument_relations: HashMap<&str, Vec<&Record>> = HashMap::new();
    for relation in &records.relations {
        let (subject, object) = (text(relation, "subject_id"), text(relation, "object_id"));
        if matches!(text(relation, "predicate"), "alternative_to" | "attacks")
            && text(relation, "subject_kind") == "statement"
            && text(relation, "object_kind") == "statement"
        {
            rivals.entry(subject).or_default().insert(object);
            rivals.entry(object).or_default().insert(subject);
        }
        if text(relation, "subject_kind") == "argument" {
            argument_relations
                .entry(subject)
                .or_default()
                .push(relation);
        }
    }
    let on_path = |statement: &str| reaching.contains(statement);
    let rival_of_path = |statement: &str| {
        rivals
            .get(statement)
            .is_some_and(|set| set.iter().any(|rival| on_path(rival)))
    };

    let placements = place(records, frontier);
    let verified: Vec<(&Record, &Record)> = placements
        .iter()
        .map(|placement| (placement.result, placement.argument))
        .collect();
    let state_totals = state_counts(placements.iter());
    let transcription_totals = state_counts(
        placements
            .iter()
            .filter(|placement| placement.transcription.is_some()),
    );
    let provenance_totals = provenance_counts(placements.iter());
    let mut connected = 0usize;
    let mut reaching_results: Vec<Value> = Vec::new();
    let mut orphans: Vec<Orphan> = Vec::new();
    for placement in &placements {
        let (result, argument) = (placement.result, placement.argument);
        if placement.state == REACHING {
            connected += 1;
            reaching_results.push(json!({
                "result_id": text(result, "id"),
                "argument_id": text(argument, "id"),
                "conclusion_statement_id": text(argument, "conclusion_statement_id"),
                "transcription": placement.transcription,
                "provenance": placement.provenance,
            }));
            continue;
        }
        let mut touches: Vec<String> = list(argument, "premise_statement_ids")
            .into_iter()
            .chain(list(argument, "commitment_statement_ids"))
            .filter(|premise| on_path(premise))
            .map(|premise| format!("premise {premise}"))
            .collect();
        for relation in argument_relations
            .get(text(argument, "id"))
            .into_iter()
            .flatten()
        {
            let object = text(relation, "object_id");
            if on_path(object) || rival_of_path(object) {
                touches.push(format!("{} {object}", text(relation, "predicate")));
            }
        }
        touches.sort();
        touches.dedup();
        orphans.push(Orphan {
            result,
            argument,
            transcription: placement.transcription.clone(),
            touches,
            state: placement.state,
            via: placement.via.clone(),
        });
    }

    let mut lean = Lean::new(checkout);
    let groups = group(&orphans, by);

    // Root-path vocabulary: declaration modules of root-path statements and
    // the Solution modules (and imports) of results concluding them.
    let mut path_modules: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    let mut solution_concludes: HashMap<String, Vec<(&str, &str)>> = HashMap::new();
    let mut import_users: HashMap<String, Vec<(&str, &str)>> = HashMap::new();
    let mut module_frequency: HashMap<String, usize> = HashMap::new();
    for statement in reaching {
        let Some(record) = statements.get(statement.as_str()) else {
            continue;
        };
        let declaration = text(record, "lean_declaration");
        if !declaration.is_empty()
            && let Some(module) = lean.declaration_module(declaration)
        {
            path_modules
                .entry(text(record, "id"))
                .or_default()
                .insert(module);
        }
    }
    for (result, argument) in &verified {
        let module = text(result, "solution_module").to_owned();
        let imports = lean.imports(&module).to_vec();
        for import in &imports {
            *module_frequency.entry(import.clone()).or_default() += 1;
        }
        let conclusion = text(argument, "conclusion_statement_id");
        let Some((statement, _)) = statements.get_key_value(conclusion) else {
            continue;
        };
        if !on_path(conclusion) {
            continue;
        }
        let id = text(result, "id");
        solution_concludes
            .entry(module.clone())
            .or_default()
            .push((statement, id));
        for import in imports {
            import_users
                .entry(import)
                .or_default()
                .push((statement, id));
        }
    }
    let common = (verified.len() as f64 * COMMON_MODULE_SHARE).max(3.0);
    let rare = |module: &str| (module_frequency.get(module).copied().unwrap_or(0) as f64) <= common;

    let tokens: BTreeMap<&str, BTreeSet<String>> = statements
        .iter()
        .map(|(id, record)| (*id, words(text(record, "paraphrase"))))
        .collect();
    let mut document_frequency: HashMap<&str, usize> = HashMap::new();
    for group in tokens.values() {
        for word in group {
            *document_frequency.entry(word.as_str()).or_default() += 1;
        }
    }
    let idf = |word: &str| {
        (1.0 + tokens.len() as f64 / document_frequency.get(word).copied().unwrap_or(1) as f64).ln()
    };

    let mut output_groups = Vec::new();
    for (key, members) in groups {
        let mut conclusions: BTreeSet<&str> = BTreeSet::new();
        let mut solutions: BTreeSet<String> = BTreeSet::new();
        let mut vocabulary: BTreeSet<String> = BTreeSet::new();
        let mut definitions: BTreeSet<&str> = BTreeSet::new();
        let mut group_words: BTreeSet<String> = BTreeSet::new();
        let mut transcriptions = 0usize;
        let mut touching = 0usize;
        let mut results = Vec::new();
        let mut group_states: BTreeMap<&str, usize> = BTreeMap::new();
        for orphan in &members {
            let conclusion = text(orphan.argument, "conclusion_statement_id");
            conclusions.insert(conclusion);
            let solution = text(orphan.result, "solution_module").to_owned();
            vocabulary.extend(lean.imports(&solution).iter().cloned());
            solutions.insert(solution);
            if let Some(statement) = statements.get(conclusion) {
                definitions.extend(list(statement, "definition_ids"));
                definitions.extend(list(statement, "disambiguation_ids"));
                let declaration = text(statement, "lean_declaration");
                if !declaration.is_empty()
                    && let Some(module) = lean.declaration_module(declaration)
                {
                    vocabulary.insert(module);
                }
                if let Some(found) = tokens.get(conclusion) {
                    group_words.extend(found.iter().cloned());
                }
            }
            transcriptions += usize::from(orphan.transcription.is_some());
            *group_states.entry(orphan.state).or_default() += 1;
            touching += usize::from(!orphan.touches.is_empty());
            results.push(json!({
                "result_id": text(orphan.result, "id"),
                "argument_id": text(orphan.argument, "id"),
                "conclusion_statement_id": conclusion,
                "solution_module": text(orphan.result, "solution_module"),
                "transcription": orphan.transcription,
                "touches_root_path": orphan.touches,
                "state": orphan.state,
                "placed_by": orphan.via,
            }));
        }

        let mut contacts: BTreeMap<String, Contact> = BTreeMap::new();
        let mut add = |statement: &str, tier: u8, score: f64, reason: Value| {
            let entry = contacts.entry(statement.to_owned()).or_insert(Contact {
                statement: statement.to_owned(),
                tier,
                score: 0.0,
                reasons: Vec::new(),
            });
            entry.tier = entry.tier.min(tier);
            if !entry.reasons.contains(&reason) {
                entry.score += score;
                entry.reasons.push(reason);
            }
        };
        // Tier 0: Lean import reuse across the corpus boundary.
        for solution in &solutions {
            for (statement, result) in import_users.get(solution).into_iter().flatten() {
                add(
                    statement,
                    0,
                    1.0,
                    json!({"kind": "root_path_result_imports_group_solution",
                           "result_id": result, "module": solution}),
                );
            }
            for import in lean.imports(solution).to_vec() {
                for (statement, result) in solution_concludes.get(&import).into_iter().flatten() {
                    add(
                        statement,
                        0,
                        1.0,
                        json!({"kind": "group_solution_imports_root_path_result",
                               "result_id": result, "module": import}),
                    );
                }
            }
        }
        for (statement, modules) in &path_modules {
            // Tier 1: shared vocabulary module.
            let shared: Vec<&String> = modules
                .iter()
                .filter(|module| vocabulary.contains(*module) && rare(module))
                .collect();
            if !shared.is_empty() {
                add(
                    statement,
                    1,
                    shared.len() as f64,
                    json!({"kind": "shared_vocabulary_module", "modules": shared}),
                );
            }
        }
        for statement in reaching {
            let Some(record) = statements.get(statement.as_str()) else {
                continue;
            };
            // Tier 2: shared definitions or disambiguations.
            let shared: Vec<&str> = list(record, "definition_ids")
                .into_iter()
                .chain(list(record, "disambiguation_ids"))
                .filter(|id| definitions.contains(id))
                .collect();
            if !shared.is_empty() {
                add(
                    statement,
                    2,
                    shared.len() as f64,
                    json!({"kind": "shared_definitions", "ids": shared}),
                );
            }
            // Tier 3: weighted paraphrase overlap.
            let overlap: Vec<&String> = tokens
                .get(statement.as_str())
                .into_iter()
                .flatten()
                .filter(|word| group_words.contains(*word))
                .collect();
            if overlap.len() >= 2 {
                let score = overlap.iter().map(|word| idf(word)).sum::<f64>();
                add(
                    statement,
                    3,
                    score / 100.0,
                    json!({"kind": "text_overlap", "words": overlap}),
                );
            }
        }
        let mut ranked: Vec<Contact> = contacts.into_values().collect();
        ranked.sort_by(|left, right| {
            left.tier
                .cmp(&right.tier)
                .then(right.score.total_cmp(&left.score))
                .then(left.statement.cmp(&right.statement))
        });
        let contacts: Vec<Value> = ranked
            .into_iter()
            .take(CONTACT_LIMIT)
            .map(|contact| {
                json!({
                    "statement_id": contact.statement,
                    "tier": contact.tier,
                    "paraphrase": statements.get(contact.statement.as_str())
                        .map(|record| text(record, "paraphrase")).unwrap_or_default(),
                    "reasons": contact.reasons,
                })
            })
            .collect();
        output_groups.push(json!({
            "group": key,
            "result_count": members.len(),
            "non_transcription_count": members.len() - transcriptions,
            "transcription_count": transcriptions,
            "touching_root_path_count": touching,
            // Placed (diagnostic or rival), planned and unplaced members.
            "placed_count": group_states.get("placed_diagnostic").copied().unwrap_or(0)
                + group_states.get("placed_rival").copied().unwrap_or(0),
            "planned_count": group_states.get("planned").copied().unwrap_or(0),
            "unplaced_count": group_states.get(UNPLACED).copied().unwrap_or(0),
            "state_counts": STATES[1..].iter()
                .map(|(key, _)| ((*key).to_owned(), json!(group_states.get(key).copied().unwrap_or(0))))
                .collect::<Map<String, Value>>(),
            "conclusion_statement_ids": conclusions,
            "results": results,
            "contacts": contacts,
        }));
    }
    output_groups.sort_by(|left, right| {
        right["result_count"]
            .as_u64()
            .cmp(&left["result_count"].as_u64())
            .then(left["group"].as_str().cmp(&right["group"].as_str()))
    });
    let transcriptions = orphans
        .iter()
        .filter(|orphan| orphan.transcription.is_some())
        .count();
    json!({
        "root": frontier.root,
        "by": by.name(),
        "mode": "discovery, not certification",
        "verified_result_count": verified.len(),
        "connected_result_count": connected,
        "disconnected_result_count": orphans.len(),
        "disconnected_non_transcription_count": orphans.len() - transcriptions,
        "disconnected_transcription_count": transcriptions,
        // Every verified result by placement state (`reaching` is the
        // connected count); transcriptions are also counted on their own.
        "state_counts": state_totals,
        "transcription_state_counts": transcription_totals,
        // How each reaching result reaches ([`provenance`]): plumbing, not
        // warrant.
        "provenance_counts": provenance_totals,
        "reaching_results": reaching_results,
        "reaching_root_statement_count": reaching.len(),
        "groups": output_groups,
        "scope": "Contacts are advisory leads (Lean import reuse, shared vocabulary modules, shared definitions, paraphrase overlap); no equivalence, entailment or closure is inferred.",
    })
}

/// Groups disconnected results by module area or by argument family.
fn group<'o, 'a>(orphans: &'o [Orphan<'a>], by: GroupBy) -> BTreeMap<String, Vec<&'o Orphan<'a>>> {
    let mut groups: BTreeMap<String, Vec<&Orphan>> = BTreeMap::new();
    match by {
        GroupBy::Module => {
            for orphan in orphans {
                groups
                    .entry(module_area(text(orphan.result, "solution_module")))
                    .or_default()
                    .push(orphan);
            }
        }
        GroupBy::Family => {
            // Union-find over statements joined by a disconnected argument.
            // Hub statements (shared by more than FAMILY_HUB_LIMIT arguments,
            // such as STMT-CONFIGURATION-FALSE) do not join families.
            let nodes_of = |orphan: &Orphan<'a>| -> Vec<&'a str> {
                list(orphan.argument, "premise_statement_ids")
                    .into_iter()
                    .chain(list(orphan.argument, "commitment_statement_ids"))
                    .chain([text(orphan.argument, "conclusion_statement_id")])
                    .collect()
            };
            let mut degree: HashMap<&str, usize> = HashMap::new();
            for orphan in orphans {
                let mut nodes = nodes_of(orphan);
                nodes.sort_unstable();
                nodes.dedup();
                for node in nodes {
                    *degree.entry(node).or_default() += 1;
                }
            }
            let mut parent: HashMap<&str, &str> = HashMap::new();
            fn find<'s>(parent: &mut HashMap<&'s str, &'s str>, node: &'s str) -> &'s str {
                let mut current = node;
                while let Some(&next) = parent.get(current) {
                    if next == current {
                        break;
                    }
                    current = next;
                }
                parent.insert(node, current);
                current
            }
            let joining = |orphan: &Orphan<'a>| -> Vec<&'a str> {
                nodes_of(orphan)
                    .into_iter()
                    .filter(|node| degree[node] <= FAMILY_HUB_LIMIT)
                    .collect()
            };
            for orphan in orphans {
                let nodes = joining(orphan);
                for node in &nodes {
                    parent.entry(node).or_insert(node);
                }
                for pair in nodes.windows(2) {
                    let (left, right) = (find(&mut parent, pair[0]), find(&mut parent, pair[1]));
                    if left != right {
                        let (low, high) = if left < right {
                            (left, right)
                        } else {
                            (right, left)
                        };
                        parent.insert(high, low);
                    }
                }
            }
            let mut members: BTreeMap<&str, Vec<&Orphan>> = BTreeMap::new();
            for orphan in orphans {
                let representative = match joining(orphan).first() {
                    Some(node) => find(&mut parent, node),
                    None => text(orphan.argument, "conclusion_statement_id"),
                };
                members.entry(representative).or_default().push(orphan);
            }
            for (representative, family) in members {
                let mut areas: BTreeMap<String, usize> = BTreeMap::new();
                for orphan in &family {
                    *areas
                        .entry(module_area(text(orphan.result, "solution_module")))
                        .or_default() += 1;
                }
                let area = areas
                    .iter()
                    .max_by(|left, right| left.1.cmp(right.1).then(right.0.cmp(left.0)))
                    .map(|(area, _)| area.clone())
                    .unwrap_or_default();
                groups.insert(format!("{area} family of {representative}"), family);
            }
        }
    }
    groups
}

/// Statement ID suffixes recognized as a coverage or exclusivity statement
/// when a disambiguation does not name one in its fork fields.
const COVERAGE_SUFFIXES: &[&str] = &["-SENSES-EXHAUSTIVE"];
const EXCLUSIVITY_SUFFIXES: &[&str] = &["-SENSE-UNIQUE", "-SENSES-EXCLUSIVE"];

/// Root-path disambiguations without a certified sense fork.
///
/// A fork needs three parts (docs/corpus-model.md, "Sense forks"): a
/// coverage statement (the listed senses are all the relevant ones), an
/// exclusivity statement (exactly one sense applies to the use) and a
/// verified joint theorem by cases over the sense enum that takes the
/// coverage statement as a premise. Each part is read from the optional
/// disambiguation fields `coverage_statement_id`, `exclusivity_statement_id`
/// and `fork_result_ids` (validated by `corpus.py check`); when a field is
/// absent, a statement linking the disambiguation whose ID ends in
/// `-SENSES-EXHAUSTIVE` (coverage) or `-SENSE-UNIQUE`/`-SENSES-EXCLUSIVE`
/// (exclusivity), and a verified result whose argument links the
/// disambiguation and takes that coverage statement as a premise, are
/// accepted as a heuristic fallback. A disambiguation is on a root path when
/// a statement reaching the root, or an argument concluding one, links it
/// or one of its sense definitions.
pub fn sense_report(checkout: &Path, corpus: &Corpus, root: &str) -> Value {
    let records = Records::from_corpus(corpus);
    let flags = crate::frontier::transcription_flags(checkout, &records);
    let frontier = thickness::frontier_inputs(root, &records, &flags);
    let reaching = &frontier.reaching_root;
    let statements: HashMap<&str, &Record> = records
        .statements
        .iter()
        .map(|statement| (text(statement, "id"), *statement))
        .collect();
    let arguments: HashMap<&str, &Record> = records
        .arguments
        .iter()
        .map(|argument| (text(argument, "id"), *argument))
        .collect();
    let verified: BTreeMap<&str, &Record> = records
        .results
        .iter()
        .filter(|result| matches!(text(result, "status"), "solution-present" | "verified"))
        .map(|result| (text(result, "id"), *result))
        .collect();
    let mut linkers: Vec<(&str, &str, &Record)> = reaching
        .iter()
        .filter_map(|id| {
            statements
                .get(id.as_str())
                .map(|record| ("statement", text(record, "id"), *record))
        })
        .collect();
    linkers.extend(
        records
            .arguments
            .iter()
            .filter(|argument| reaching.contains(text(argument, "conclusion_statement_id")))
            .map(|argument| ("argument", text(argument, "id"), *argument)),
    );
    let mut linking_statements: HashMap<&str, Vec<&str>> = HashMap::new();
    for statement in &records.statements {
        for disambiguation in list(statement, "disambiguation_ids") {
            linking_statements
                .entry(disambiguation)
                .or_default()
                .push(text(statement, "id"));
        }
    }
    let links_result = |result: &Record, id: &str| {
        list(result, "disambiguation_ids").contains(&id)
            || arguments
                .get(text(result, "argument_id"))
                .is_some_and(|argument| list(argument, "disambiguation_ids").contains(&id))
    };

    let mut disambiguations: Vec<&Record> = corpus.records("disambiguations");
    disambiguations.sort_by_key(|record| text(record, "id"));
    let mut entries = Vec::new();
    let mut forked = Vec::new();
    for disambiguation in disambiguations {
        let id = text(disambiguation, "id");
        let senses = list(disambiguation, "sense_definition_ids");
        if senses.len() < 2 {
            continue;
        }
        let linked: Vec<String> = linkers
            .iter()
            .filter(|(_, _, record)| {
                list(record, "disambiguation_ids").contains(&id)
                    || list(record, "definition_ids")
                        .iter()
                        .any(|definition| senses.contains(definition))
            })
            .map(|(kind, linker, _)| format!("{kind} {linker}"))
            .collect();
        if linked.is_empty() {
            continue;
        }
        let by_suffix = |suffixes: &[&str]| {
            linking_statements
                .get(id)
                .into_iter()
                .flatten()
                .find(|statement| {
                    let legacy = statements
                        .get(*statement)
                        .and_then(|record| record.get("legacy_id"))
                        .and_then(Value::as_str)
                        .unwrap_or(statement);
                    suffixes.iter().any(|suffix| legacy.ends_with(suffix))
                })
                .map(|statement| (*statement).to_owned())
        };
        let field = |name: &str| {
            disambiguation
                .get(name)
                .and_then(Value::as_str)
                .filter(|value| statements.contains_key(value))
                .map(str::to_owned)
        };
        let coverage = field("coverage_statement_id").or_else(|| by_suffix(COVERAGE_SUFFIXES));
        let exclusivity =
            field("exclusivity_statement_id").or_else(|| by_suffix(EXCLUSIVITY_SUFFIXES));
        let declared = list(disambiguation, "fork_result_ids");
        let joint: Vec<&str> = match &coverage {
            None => Vec::new(),
            Some(coverage) => verified
                .iter()
                .filter(|(result_id, result)| {
                    (declared.is_empty() || declared.contains(result_id))
                        && links_result(result, id)
                        && arguments
                            .get(text(result, "argument_id"))
                            .is_some_and(|argument| {
                                list(argument, "premise_statement_ids").contains(&coverage.as_str())
                            })
                })
                .map(|(result_id, _)| *result_id)
                .collect(),
        };
        let mut missing = Vec::new();
        if coverage.is_none() {
            missing.push("coverage");
        }
        if exclusivity.is_none() {
            missing.push("exclusivity");
        }
        if joint.is_empty() {
            missing.push("joint_theorem");
        }
        if missing.is_empty() {
            forked.push(id);
            continue;
        }
        entries.push(json!({
            "disambiguation_id": id,
            "term": text(disambiguation, "term"),
            "sense_count": senses.len(),
            "senses": senses,
            "missing": missing,
            "coverage_statement_id": coverage,
            "exclusivity_statement_id": exclusivity,
            "fork_result_ids": joint,
            "root_path_link_count": linked.len(),
            "root_path_links": linked,
        }));
    }
    entries.sort_by(|left, right| {
        right["root_path_link_count"]
            .as_u64()
            .cmp(&left["root_path_link_count"].as_u64())
            .then(
                right["sense_count"]
                    .as_u64()
                    .cmp(&left["sense_count"].as_u64()),
            )
            .then(
                left["disambiguation_id"]
                    .as_str()
                    .cmp(&right["disambiguation_id"].as_str()),
            )
    });
    json!({
        "root": root,
        "mode": "structural check, not certification",
        "root_path_disambiguation_count": entries.len() + forked.len(),
        "forked_disambiguation_ids": forked,
        "unforked_count": entries.len(),
        "disambiguations": entries,
        "rule": "A sense fork needs a coverage statement, an exclusivity statement and a verified joint theorem by cases taking the coverage statement as a premise: the disambiguation's coverage_statement_id, exclusivity_statement_id and fork_result_ids, or statements linking it whose IDs end in -SENSES-EXHAUSTIVE / -SENSE-UNIQUE (or -SENSES-EXCLUSIVE) and a verified result whose argument links it and takes that coverage premise.",
        "remedy": "First state coverage and exclusivity; then prove each sense's branch (yields the step) or refute it (countermodel or refutes relation); then the joint theorem by cases (docs/configuration-elimination-loop.md, certified forks). Only then pursue rival definitions and worldviews.",
    })
}

pub fn format_senses(report: &Value) -> String {
    let mut lines = vec![
        format!(
            "Unforked senses on root paths (root {}; structural check, not certification)",
            report["root"].as_str().unwrap_or_default()
        ),
        format!(
            "root-path disambiguations: {}; with a certified sense fork: {}; without: {}",
            report["root_path_disambiguation_count"],
            report["forked_disambiguation_ids"]
                .as_array()
                .map_or(0, Vec::len),
            report["unforked_count"]
        ),
        "A fork needs coverage, exclusivity and a joint theorem by cases (docs/corpus-model.md, \"Sense forks\").".into(),
    ];
    for entry in report["disambiguations"].as_array().into_iter().flatten() {
        let strings = |field: &str| -> Vec<&str> {
            entry[field]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(Value::as_str)
                .collect()
        };
        let links = strings("root_path_links");
        lines.push(String::new());
        lines.push(format!(
            "{} ({}): {} senses; missing {}; {} root-path links",
            entry["disambiguation_id"].as_str().unwrap_or_default(),
            entry["term"].as_str().unwrap_or_default(),
            entry["sense_count"],
            strings("missing").join(", "),
            links.len(),
        ));
        lines.push(format!("  senses: {}", strings("senses").join(", ")));
        let more = links.len().saturating_sub(3);
        lines.push(format!(
            "  root-path links: {}{}",
            links[..links.len().min(3)].join(", "),
            if more > 0 {
                format!(" (+{more} more)")
            } else {
                String::new()
            }
        ));
    }
    lines.join("\n")
}

/// One `title N; title N; ...` line over the [`STATES`] from `skip` on.
fn states_line(counts: &Value, skip: usize) -> String {
    STATES[skip..]
        .iter()
        .map(|(key, title)| format!("{title} {}", counts[*key].as_u64().unwrap_or(0)))
        .collect::<Vec<_>>()
        .join("; ")
}

/// The text form of [`report`]. By default each group lists only its
/// unplaced conclusions, and groups without unplaced results are summarized;
/// `all` lists every disconnected result with its state.
pub fn format(report: &Value, all: bool) -> String {
    let count = |field: &str| report[field].as_u64().unwrap_or(0);
    let mut lines = vec![
        format!(
            "Disconnected verified work (root {}; grouped by {}; discovery, not certification)",
            report["root"].as_str().unwrap_or_default(),
            report["by"].as_str().unwrap_or_default()
        ),
        format!(
            "verified results: {}; connected to the root: {}; disconnected: {} ({} non-transcription, {} transcription)",
            count("verified_result_count"),
            count("connected_result_count"),
            count("disconnected_result_count"),
            count("disconnected_non_transcription_count"),
            count("disconnected_transcription_count"),
        ),
        format!(
            "placement of every verified result: {}",
            states_line(&report["state_counts"], 0)
        ),
        format!(
            "placement of transcriptions among them: {}",
            states_line(&report["transcription_state_counts"], 0)
        ),
        format!(
            "how the reaching results reach (plumbing, not warrant; --json lists each with a \
             route): {}",
            provenance_line(&report["provenance_counts"])
        ),
        if all {
            "Listing every disconnected result with its state.".into()
        } else {
            "Listing unplaced results only (--all lists every disconnected result with its state)."
                .into()
        },
        "Contacts are advisory leads, not equivalences or entailments; each contact line names a \
         statement ON the root path, not a disconnected result."
            .into(),
    ];
    let mut omitted = 0usize;
    for group in report["groups"].as_array().into_iter().flatten() {
        let results = group["results"].as_array().cloned().unwrap_or_default();
        let unplaced: BTreeSet<&str> = results
            .iter()
            .filter(|result| result["state"] == UNPLACED)
            .filter_map(|result| result["conclusion_statement_id"].as_str())
            .collect();
        if !all && unplaced.is_empty() {
            omitted += 1;
            continue;
        }
        lines.push(String::new());
        lines.push(format!(
            "{}  {} results ({} non-transcription, {} transcription; {} touch the root path)",
            group["group"].as_str().unwrap_or_default(),
            group["result_count"],
            group["non_transcription_count"],
            group["transcription_count"],
            group["touching_root_path_count"],
        ));
        lines.push(format!(
            "  placed {}, planned {}, unplaced {} ({})",
            group["placed_count"],
            group["planned_count"],
            group["unplaced_count"],
            states_line(&group["state_counts"], 1),
        ));
        if all {
            for result in &results {
                lines.push(format!(
                    "  {}{}: {} (result {})",
                    result["state"].as_str().unwrap_or_default(),
                    result["transcription"]
                        .as_str()
                        .map(|kind| format!(", transcription {kind}"))
                        .unwrap_or_default(),
                    result["conclusion_statement_id"]
                        .as_str()
                        .unwrap_or_default(),
                    result["result_id"].as_str().unwrap_or_default(),
                ));
            }
        } else {
            let shown: Vec<&str> = unplaced
                .iter()
                .take(TEXT_CONCLUSION_LIMIT)
                .copied()
                .collect();
            let more = unplaced.len().saturating_sub(TEXT_CONCLUSION_LIMIT);
            lines.push(format!(
                "  unplaced conclusions: {}{}",
                shown.join(", "),
                if more > 0 {
                    format!(" (+{more} more; --all or --json lists all)")
                } else {
                    String::new()
                }
            ));
        }
        let contacts = group["contacts"].as_array().cloned().unwrap_or_default();
        if contacts.is_empty() {
            lines.push("  nearest root-path contacts: none found".into());
            continue;
        }
        lines.push("  nearest root-path contacts (connection leads ON the root path):".into());
        for contact in contacts {
            let reasons: Vec<String> = contact["reasons"]
                .as_array()
                .into_iter()
                .flatten()
                .take(2)
                .map(describe)
                .collect();
            lines.push(format!(
                "    contact (on root path): {}  {}",
                contact["statement_id"].as_str().unwrap_or_default(),
                reasons.join("; ")
            ));
        }
    }
    if omitted > 0 {
        lines.push(String::new());
        lines.push(format!(
            "{omitted} group(s) with no unplaced result omitted (--all lists them)."
        ));
    }
    lines.extend(superseded_lines(&report["superseded_results"]));
    lines.join("\n")
}

fn describe(reason: &Value) -> String {
    let strings = |field: &str| -> String {
        let items: Vec<&str> = reason[field]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .collect();
        let more = items.len().saturating_sub(4);
        let shown = items[..items.len().min(4)].join(", ");
        if more > 0 {
            format!("{shown} (+{more})")
        } else {
            shown
        }
    };
    let field = |name: &str| reason[name].as_str().unwrap_or_default().to_owned();
    match reason["kind"].as_str().unwrap_or_default() {
        "root_path_result_imports_group_solution" => {
            format!("{} imports {}", field("result_id"), field("module"))
        }
        "group_solution_imports_root_path_result" => {
            format!("group imports {} ({})", field("module"), field("result_id"))
        }
        "shared_vocabulary_module" => format!("shares vocabulary {}", strings("modules")),
        "shared_definitions" => format!("shares {}", strings("ids")),
        "text_overlap" => format!("words {}", strings("words")),
        other => other.to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Corpus;
    use std::path::PathBuf;

    struct Dir(PathBuf);
    impl Drop for Dir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn write(root: &Path, relative: &str, value: &str) {
        let path = root.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, value).unwrap();
    }

    fn fixture() -> Dir {
        use std::sync::atomic::{AtomicU32, Ordering};
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let root = std::env::temp_dir().join(format!(
            "truth-orphans-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let statement = |id: &str, paraphrase: &str, lean: &str| {
            write(
                &root,
                &format!("corpus/statements/{id}.json"),
                &json!({"id": id, "paraphrase": paraphrase, "lean_declaration": lean}).to_string(),
            )
        };
        statement("ROOT", "The root holds.", "TruthCore.Case.root");
        statement(
            "P",
            "Necessary being exists in every world.",
            "TruthCore.Case.p",
        );
        statement(
            "Q",
            "Kripke frames are reflexive.",
            "TruthCore.Modal.Kripke.q",
        );
        statement(
            "M",
            "Necessary being exists in every accessible world.",
            "TruthCore.Modal.Kripke.m",
        );
        statement("N", "Kripke frame lemma.", "TruthCore.Modal.Kripke.n");
        statement("C", "A causal chain is finite.", "TruthCore.Causality.c");
        let argument =
            |id: &str, premises: &[&str], conclusion: &str, area: &str, transcription: bool| {
                write(
                    &root,
                    &format!("corpus/arguments/{id}.json"),
                    &json!({"id": id, "premise_statement_ids": premises, "inference_ids": ["I"],
                        "conclusion_statement_id": conclusion, "meaning": "m"})
                    .to_string(),
                );
                let module = format!("TruthCore.Results.{area}.{id}");
                let mut result = json!({"id": id, "argument_id": id,
                "challenge_module": format!("{module}.Challenge"),
                "solution_module": format!("{module}.Solution"),
                "theorem": format!("{module}.t"), "comparator_config": "c",
                "status": "solution-present"});
                if transcription {
                    result["transcription"] = json!("single_application");
                }
                write(
                    &root,
                    &format!("corpus/results/{id}.json"),
                    &result.to_string(),
                );
            };
        argument("ROOT-ARG", &["P"], "ROOT", "Case", false);
        argument("MODAL-A", &["Q"], "M", "Modal", false);
        argument("MODAL-B", &["N"], "Q", "Modal", true);
        argument("CAUSE-A", &["P"], "C", "Causality", false);
        write(&root, "TruthCore/Case.lean", "module\n");
        write(&root, "TruthCore/Modal/Kripke.lean", "module\n");
        write(
            &root,
            "TruthCore/Results/Modal/MODAL-A/Solution.lean",
            "module\n\npublic import TruthCore.Modal.Kripke\npublic import TruthCore.Imports.Modal\n",
        );
        write(
            &root,
            "TruthCore/Results/Case/ROOT-ARG/Solution.lean",
            "module\n\npublic import TruthCore.Results.Modal.MODAL-A.Solution\n",
        );
        Dir(root)
    }

    #[test]
    fn module_areas() {
        assert_eq!(
            module_area("TruthCore.Results.Modal.K.Solution"),
            "TruthCore.Modal"
        );
        assert_eq!(module_area("TruthCore.Modal.Kripke"), "TruthCore.Modal");
        assert_eq!(module_area(""), "(no module)");
    }

    #[test]
    fn groups_disconnected_results_with_contacts() {
        let dir = fixture();
        let corpus = Corpus::load(&dir.0).unwrap();
        let report = report(&dir.0, &corpus, "ROOT", GroupBy::Module);
        assert_eq!(report["verified_result_count"], 4);
        assert_eq!(report["connected_result_count"], 1);
        assert_eq!(report["disconnected_result_count"], 3);
        assert_eq!(report["disconnected_transcription_count"], 1);
        let groups = report["groups"].as_array().unwrap();
        assert_eq!(groups[0]["group"], "TruthCore.Modal");
        assert_eq!(groups[0]["result_count"], 2);
        assert_eq!(groups[0]["transcription_count"], 1);
        assert_eq!(groups[0]["conclusion_statement_ids"], json!(["M", "Q"]));
        // The root-path result imports MODAL-A's Solution: a tier-0 lead.
        let contact = &groups[0]["contacts"][0];
        assert_eq!(contact["statement_id"], "ROOT");
        assert_eq!(contact["tier"], 0);
        // CAUSE-A consumes a root-path premise without reaching the root.
        assert_eq!(groups[1]["group"], "TruthCore.Causality");
        assert_eq!(groups[1]["touching_root_path_count"], 1);
        assert_eq!(
            groups[1]["results"][0]["touches_root_path"],
            json!(["premise P"])
        );
        let text = format(&report, true);
        assert!(text.contains("TruthCore.Modal  2 results (1 non-transcription, 1 transcription"));
        assert!(text.contains("ROOT-ARG imports TruthCore.Results.Modal.MODAL-A.Solution"));
    }

    #[test]
    fn verified_refutation_support_connects_without_closing_open_premises() {
        let dir = fixture();
        let relation = |predicate: &str, kind: &str, object: &str| {
            write(
                &dir.0,
                "corpus/relations/refute.json",
                &json!({
                    "id": "REFUTE", "subject_kind": kind, "subject_id": "MODAL-A",
                    "predicate": predicate, "object_kind": "statement", "object_id": object
                })
                .to_string(),
            );
        };
        write(
            &dir.0,
            "corpus/statements/R.json",
            &json!({"id": "R", "paraphrase": "rival"}).to_string(),
        );
        write(
            &dir.0,
            "corpus/relations/rival.json",
            &json!({"id": "RIVAL",
            "subject_kind": "statement", "subject_id": "R", "predicate": "alternative_to",
            "object_kind": "statement", "object_id": "P"})
            .to_string(),
        );
        relation("refutes", "argument", "R");
        let corpus = Corpus::load(&dir.0).unwrap();
        let records = Records::from_corpus(&corpus);
        let flags = crate::frontier::transcription_flags(&dir.0, &records);
        let frontier = thickness::frontier_inputs("ROOT", &records, &flags);
        assert!(!frontier.reaching_root.contains("Q"));
        assert!(!frontier.established.contains("Q"));
        let result = report(&dir.0, &corpus, "ROOT", GroupBy::Module);
        assert_eq!(result["connected_result_count"], 3);
        assert_eq!(result["disconnected_result_count"], 1); // genuine CAUSE-A orphan
        // Wrong target, wrong kind and an attack are not refutation support.
        for (predicate, kind, object) in [
            ("refutes", "argument", "C"),
            ("refutes", "statement", "R"),
            ("attacks", "argument", "R"),
        ] {
            relation(predicate, kind, object);
            assert_eq!(
                report(
                    &dir.0,
                    &Corpus::load(&dir.0).unwrap(),
                    "ROOT",
                    GroupBy::Module
                )["connected_result_count"],
                1
            );
        }
        relation("refutes", "argument", "R");
        let path = dir.0.join("corpus/results/MODAL-A.json");
        let mut result: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        result["status"] = json!("pending");
        fs::write(path, result.to_string()).unwrap();
        assert_eq!(
            report(
                &dir.0,
                &Corpus::load(&dir.0).unwrap(),
                "ROOT",
                GroupBy::Module
            )["connected_result_count"],
            1
        );
    }

    #[test]
    fn families_join_arguments_through_shared_statements() {
        let dir = fixture();
        let corpus = Corpus::load(&dir.0).unwrap();
        let report = report(&dir.0, &corpus, "ROOT", GroupBy::Family);
        let groups = report["groups"].as_array().unwrap();
        assert_eq!(groups.len(), 2);
        assert_eq!(groups[0]["group"], "TruthCore.Modal family of M");
        assert_eq!(groups[0]["result_count"], 2);
    }

    #[test]
    fn sense_forks_need_coverage_exclusivity_and_a_joint_theorem() {
        let dir = fixture();
        let root = &dir.0;
        for sense in ["DEF-S1", "DEF-S2"] {
            write(
                root,
                &format!("corpus/definitions/{sense}.json"),
                &json!({"id": sense, "term": "t", "definition": "d", "basis": "stipulative"})
                    .to_string(),
            );
        }
        let disambiguation = |fields: Value| {
            let mut record = json!({"id": "DISAMB-T", "term": "t", "resolution": "r",
                "sense_definition_ids": ["DEF-S1", "DEF-S2"]});
            for (key, value) in fields.as_object().unwrap() {
                record[key] = value.clone();
            }
            write(
                root,
                "corpus/disambiguations/DISAMB-T.json",
                &record.to_string(),
            );
        };
        // P reaches the root and uses one sense: the term is on a root path.
        write(
            root,
            "corpus/statements/P.json",
            &json!({"id": "P", "paraphrase": "p", "definition_ids": ["DEF-S1"]}).to_string(),
        );
        for id in ["T-SENSES-EXHAUSTIVE", "T-SENSE-UNIQUE"] {
            write(
                root,
                &format!("corpus/statements/{id}.json"),
                &json!({"id": id, "paraphrase": "x", "disambiguation_ids": ["DISAMB-T"]})
                    .to_string(),
            );
        }
        disambiguation(json!({}));
        let unforked = sense_report(root, &Corpus::load(root).unwrap(), "ROOT");
        assert_eq!(unforked["unforked_count"], 1);
        assert_eq!(
            unforked["disambiguations"][0]["missing"],
            json!(["joint_theorem"])
        );
        assert_eq!(
            unforked["disambiguations"][0]["coverage_statement_id"],
            "T-SENSES-EXHAUSTIVE"
        );
        // UUID identity keeps the legacy suffix as navigation, not identity.
        write(
            root,
            "corpus/statements/T-SENSES-EXHAUSTIVE.json",
            &json!({"id": "11111111-1111-5111-8111-111111111111",
                "legacy_id": "T-SENSES-EXHAUSTIVE", "paraphrase": "x",
                "disambiguation_ids": ["DISAMB-T"]})
            .to_string(),
        );
        let migrated = sense_report(root, &Corpus::load(root).unwrap(), "ROOT");
        assert_eq!(
            migrated["disambiguations"][0]["coverage_statement_id"],
            "11111111-1111-5111-8111-111111111111"
        );
        write(
            root,
            "corpus/statements/T-SENSES-EXHAUSTIVE.json",
            &json!({"id": "T-SENSES-EXHAUSTIVE", "paraphrase": "x",
                "disambiguation_ids": ["DISAMB-T"]})
            .to_string(),
        );
        // A verified joint theorem taking the coverage premise completes it.
        write(
            root,
            "corpus/arguments/FORK.json",
            &json!({"id": "FORK", "premise_statement_ids": ["T-SENSES-EXHAUSTIVE"],
                    "inference_ids": ["I"], "conclusion_statement_id": "C", "meaning": "m",
                    "disambiguation_ids": ["DISAMB-T"]})
            .to_string(),
        );
        write(
            root,
            "corpus/results/FORK.json",
            &json!({"id": "FORK", "argument_id": "FORK", "challenge_module": "c",
                    "solution_module": "s", "theorem": "t", "comparator_config": "c",
                    "status": "solution-present"})
            .to_string(),
        );
        let forked = sense_report(root, &Corpus::load(root).unwrap(), "ROOT");
        assert_eq!(forked["unforked_count"], 0);
        assert_eq!(forked["forked_disambiguation_ids"], json!(["DISAMB-T"]));
        // Declared fields win: a named result that is not the fork leaves it open.
        disambiguation(json!({"fork_result_ids": ["MODAL-A"]}));
        let declared = sense_report(root, &Corpus::load(root).unwrap(), "ROOT");
        assert_eq!(declared["unforked_count"], 1);
        assert!(format_senses(&declared).contains("DISAMB-T (t): 2 senses; missing joint_theorem"));
    }

    #[test]
    fn real_corpus_shows_modal_as_a_large_disconnected_group() {
        let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let Ok(corpus) = Corpus::load(&checkout) else {
            return;
        };
        let report = report(&checkout, &corpus, thickness::DEFAULT_ROOT, GroupBy::Module);
        let modal = report["groups"]
            .as_array()
            .unwrap()
            .iter()
            .find(|group| group["group"] == "TruthCore.Modal")
            .expect("TruthCore.Modal is a disconnected group");
        assert!(
            modal["result_count"].as_u64().unwrap() >= 40,
            "{}",
            modal["result_count"]
        );
    }

    fn relation(
        root: &Path,
        id: &str,
        subject: (&str, &str),
        predicate: &str,
        object: (&str, &str),
    ) {
        write(
            root,
            &format!("corpus/relations/{id}.json"),
            &json!({"id": id, "subject_kind": subject.0, "subject_id": subject.1,
                    "predicate": predicate, "object_kind": object.0, "object_id": object.1})
            .to_string(),
        );
    }

    /// A premise-free argument and result `id` concluding statement `id`.
    fn premise_free(root: &Path, id: &str) {
        write(
            root,
            &format!("corpus/statements/{id}.json"),
            &json!({"id": id, "paraphrase": "A finite model satisfies the bundle."}).to_string(),
        );
        write(
            root,
            &format!("corpus/arguments/{id}.json"),
            &json!({"id": id, "premise_statement_ids": [], "inference_ids": ["I"],
                    "conclusion_statement_id": id, "meaning": "m"})
            .to_string(),
        );
        write(
            root,
            &format!("corpus/results/{id}.json"),
            &json!({"id": id, "argument_id": id, "challenge_module": "c",
                    "solution_module": format!("TruthCore.Results.Models.{id}.Solution"),
                    "theorem": "t", "comparator_config": "c", "status": "solution-present"})
            .to_string(),
        );
    }

    fn plan(root: &Path, id: &str, paraphrase: &str, lean: &str, plan: Value) {
        write(
            root,
            &format!("corpus/statements/{id}.json"),
            &json!({"id": id, "paraphrase": paraphrase, "lean_declaration": lean,
                    "connection_plan": plan})
            .to_string(),
        );
    }

    fn states(root: &Path) -> BTreeMap<String, (String, bool)> {
        let corpus = Corpus::load(root).unwrap();
        let records = Records::from_corpus(&corpus);
        let flags = crate::frontier::transcription_flags(root, &records);
        let frontier = thickness::frontier_inputs("ROOT", &records, &flags);
        place(&records, &frontier)
            .into_iter()
            .map(|placement| {
                (
                    text(placement.result, "id").to_owned(),
                    (
                        placement.state.to_owned(),
                        placement.transcription.is_some(),
                    ),
                )
            })
            .collect()
    }

    fn state(root: &Path, result: &str) -> String {
        states(root)[result].0.clone()
    }

    #[test]
    fn placement_states_reaching_diagnostic_rival_planned_and_unplaced() {
        let dir = fixture();
        let root = &dir.0;
        // Baseline: only ROOT-ARG reaches; the rest is unplaced.
        assert_eq!(state(root, "ROOT-ARG"), REACHING);
        for id in ["MODAL-A", "MODAL-B", "CAUSE-A"] {
            assert_eq!(state(root, id), UNPLACED, "{id}");
        }

        // Diagnostic: a premise-free result that `tests` a root-path statement
        // (by its result) or an argument concluding one (by its argument).
        premise_free(root, "MODEL");
        premise_free(root, "CONTROL");
        relation(root, "T1", ("result", "MODEL"), "tests", ("statement", "P"));
        relation(
            root,
            "T2",
            ("argument", "CONTROL"),
            "tests",
            ("argument", "ROOT-ARG"),
        );
        assert_eq!(state(root, "MODEL"), "placed_diagnostic");
        assert_eq!(state(root, "CONTROL"), "placed_diagnostic");
        // Testing an off-path statement places nothing.
        relation(root, "T1", ("result", "MODEL"), "tests", ("statement", "Q"));
        assert_eq!(state(root, "MODEL"), UNPLACED);
        // A `tests` link does not place a result that has premises.
        relation(
            root,
            "T3",
            ("result", "CAUSE-A"),
            "tests",
            ("statement", "P"),
        );
        assert_eq!(state(root, "CAUSE-A"), UNPLACED);

        // Rival: the conclusion is `alternative_to` a root-path statement
        // (either direction), or the argument attacks or refutes one.
        relation(
            root,
            "R1",
            ("statement", "C"),
            "alternative_to",
            ("statement", "P"),
        );
        assert_eq!(state(root, "CAUSE-A"), "placed_rival");
        relation(
            root,
            "R1",
            ("statement", "P"),
            "alternative_to",
            ("statement", "C"),
        );
        assert_eq!(state(root, "CAUSE-A"), "placed_rival");
        relation(
            root,
            "R1",
            ("statement", "C"),
            "alternative_to",
            ("statement", "Q"),
        );
        assert_eq!(state(root, "CAUSE-A"), UNPLACED);
        relation(
            root,
            "R1",
            ("argument", "CAUSE-A"),
            "attacks",
            ("statement", "P"),
        );
        assert_eq!(state(root, "CAUSE-A"), "placed_rival");
        relation(
            root,
            "R1",
            ("argument", "CAUSE-A"),
            "refutes",
            ("statement", "P"),
        );
        assert_eq!(state(root, "CAUSE-A"), "placed_rival");
        // A root-path argument refuting the conclusion places it as a rival.
        relation(
            root,
            "R1",
            ("argument", "ROOT-ARG"),
            "refutes",
            ("statement", "C"),
        );
        assert_eq!(state(root, "CAUSE-A"), "placed_rival");
        // Argument-level `attacks` counts in both directions, like `refutes`.
        relation(
            root,
            "R1",
            ("argument", "ROOT-ARG"),
            "attacks",
            ("statement", "C"),
        );
        assert_eq!(state(root, "CAUSE-A"), "placed_rival");

        // A root-path argument must be verified: an argument record concluding
        // the root without a result places nothing, as a `tests` object or as
        // the subject of a placing `refutes` or `attacks`.
        write(
            root,
            "corpus/arguments/UNVERIFIED.json",
            &json!({"id": "UNVERIFIED", "premise_statement_ids": ["P"], "inference_ids": ["I"],
                    "conclusion_statement_id": "ROOT", "meaning": "m"})
            .to_string(),
        );
        for predicate in ["refutes", "attacks"] {
            relation(
                root,
                "R1",
                ("argument", "UNVERIFIED"),
                predicate,
                ("statement", "C"),
            );
            assert_eq!(state(root, "CAUSE-A"), UNPLACED, "{predicate}");
        }
        relation(
            root,
            "T2",
            ("argument", "CONTROL"),
            "tests",
            ("argument", "UNVERIFIED"),
        );
        assert_eq!(state(root, "CONTROL"), UNPLACED);
        relation(
            root,
            "T2",
            ("argument", "CONTROL"),
            "tests",
            ("argument", "ROOT-ARG"),
        );
        relation(
            root,
            "R1",
            ("argument", "ROOT-ARG"),
            "refutes",
            ("statement", "C"),
        );
        assert_eq!(state(root, "CAUSE-A"), "placed_rival");

        // Planned: a valid plan on the conclusion targeting a root-path node.
        let paraphrase = "Necessary being exists in every accessible world.";
        let lean = "TruthCore.Modal.Kripke.m";
        let good = json!({"target_statement_id": "P", "missing_bridge": "accessible to every world",
                          "blocker": "no accessibility bridge yet"});
        plan(root, "M", paraphrase, lean, good);
        assert_eq!(state(root, "MODAL-A"), "planned");
        // An off-path target or an invalid plan places nothing.
        let off = json!({"target_statement_id": "N", "missing_bridge": "b", "blocker": "c"});
        plan(root, "M", paraphrase, lean, off);
        assert_eq!(state(root, "MODAL-A"), UNPLACED);
        let invalid = json!({"target_statement_id": "P", "missing_bridge": "b"});
        plan(root, "M", paraphrase, lean, invalid);
        assert_eq!(state(root, "MODAL-A"), UNPLACED);

        // A transcription keeps a computed state and is counted on its own.
        assert_eq!(states(root)["MODAL-B"], (UNPLACED.to_owned(), true));
        let counts = super::report(root, &Corpus::load(root).unwrap(), "ROOT", GroupBy::Module);
        assert_eq!(counts["state_counts"][REACHING], 1);
        assert_eq!(counts["state_counts"]["placed_diagnostic"], 1);
        assert_eq!(counts["state_counts"]["placed_rival"], 1);
        assert_eq!(counts["state_counts"][UNPLACED], 3);
        assert_eq!(counts["transcription_state_counts"][UNPLACED], 1);
        assert_eq!(counts["transcription_state_counts"][REACHING], 0);
        let modal = counts["groups"]
            .as_array()
            .unwrap()
            .iter()
            .find(|group| group["group"] == "TruthCore.Modal")
            .unwrap();
        assert_eq!(modal["unplaced_count"], 2);
        assert_eq!(modal["placed_count"], 0);
        assert_eq!(modal["planned_count"], 0);

        // Text: by default only unplaced conclusions and the groups with one;
        // `--all` lists each disconnected result with its state.
        plan(
            root,
            "M",
            paraphrase,
            lean,
            json!({"target_statement_id": "P",
            "missing_bridge": "b", "blocker": "c"}),
        );
        let listed = super::report(root, &Corpus::load(root).unwrap(), "ROOT", GroupBy::Module);
        let text = format(&listed, false);
        assert!(text.contains("placed diagnostic 1; placed rival 1; planned 1; unplaced 2"));
        assert!(text.contains("  unplaced conclusions: Q\n"), "{text}");
        assert!(!text.contains("TruthCore.Causality  1 results"), "{text}");
        assert!(text.contains("group(s) with no unplaced result omitted"));
        assert!(
            text.contains("    contact (on root path): ROOT  "),
            "{text}"
        );
        let all = format(&listed, true);
        assert!(all.contains("  planned: M (result MODAL-A)"), "{all}");
        assert!(all.contains("  unplaced, transcription single_application: Q (result MODAL-B)"));
        assert!(all.contains("  placed_rival: C (result CAUSE-A)"));
        assert!(all.contains("  placed_diagnostic: CONTROL (result CONTROL)"));
    }

    /// Copies the fixture tree (corpus and Lean files) to a fresh directory.
    fn copy(from: &Path) -> Dir {
        use std::sync::atomic::{AtomicU32, Ordering};
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let to = std::env::temp_dir().join(format!(
            "truth-orphans-copy-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fn walk(from: &Path, to: &Path) {
            fs::create_dir_all(to).unwrap();
            for entry in fs::read_dir(from).unwrap() {
                let entry = entry.unwrap();
                let target = to.join(entry.file_name());
                if entry.file_type().unwrap().is_dir() {
                    walk(&entry.path(), &target);
                } else {
                    fs::copy(entry.path(), target).unwrap();
                }
            }
        }
        walk(from, &to);
        Dir(to)
    }

    fn run_gate(head: &Path, base: &Path) -> Value {
        let (head_corpus, base_corpus) = (Corpus::load(head).unwrap(), Corpus::load(base).unwrap());
        gate(
            head,
            &head_corpus,
            "ROOT",
            base,
            &base_corpus,
            "ROOT",
            "BASE",
        )
    }

    fn offending(report: &Value) -> Vec<(String, String)> {
        report["offending"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| {
                (
                    entry["result_id"].as_str().unwrap().to_owned(),
                    entry["change"].as_str().unwrap().to_owned(),
                )
            })
            .collect()
    }

    #[test]
    fn the_gate_fails_new_unplaced_results_and_reports_the_backlog() {
        let base = fixture();
        relation(
            &base.0,
            "RIVAL",
            ("statement", "C"),
            "alternative_to",
            ("statement", "P"),
        );
        let head = copy(&base.0);
        // Unchanged: the three unplaced-at-base results are backlog, not failures.
        let report = run_gate(&head.0, &base.0);
        assert_eq!(report["passed"], true);
        assert_eq!(report["backlog_count"], 2); // MODAL-A, MODAL-B (CAUSE-A is a rival)
        assert_eq!(report["backlog_transcription_count"], 1);
        assert_eq!(report["judged"], json!([]));

        // A new unplaced result fails; the honest options are spelled out.
        write(
            &head.0,
            "corpus/statements/Y.json",
            &json!({"id": "Y", "paraphrase": "y"}).to_string(),
        );
        write(
            &head.0,
            "corpus/arguments/NEW.json",
            &json!({"id": "NEW", "premise_statement_ids": ["Q"], "inference_ids": ["I"],
                    "conclusion_statement_id": "Y", "meaning": "m"})
            .to_string(),
        );
        write(
            &head.0,
            "corpus/results/NEW.json",
            &json!({"id": "NEW", "argument_id": "NEW", "challenge_module": "c",
                    "solution_module": "TruthCore.Results.Mereology.NEW.Solution",
                    "theorem": "t", "comparator_config": "c", "status": "solution-present",
                    "transcription": "assembly"})
            .to_string(),
        );
        let report = run_gate(&head.0, &base.0);
        assert_eq!(report["passed"], false);
        assert_eq!(offending(&report), [("NEW".to_owned(), "new".to_owned())]);
        assert_eq!(report["offending"][0]["transcription"], "assembly");
        let text = format_gate(&report);
        assert!(text.contains("FAILED"));
        assert!(text.contains("a `connection_plan` on its conclusion"));
        assert!(text.contains("a `tests` relation"));
        assert!(text.contains("Contrived edges and tautological bridges are not acceptable"));
        assert!(
            text.contains("  Y (result NEW; new result; transcription assembly)"),
            "{text}"
        );

        // A connection plan to a root-path node places it: the gate passes.
        write(
            &head.0,
            "corpus/statements/Y.json",
            &json!({"id": "Y", "paraphrase": "y", "connection_plan": {
                "target_statement_id": "P", "missing_bridge": "Y entails P", "blocker": "open"}})
            .to_string(),
        );
        let report = run_gate(&head.0, &base.0);
        assert_eq!(report["passed"], true);
        assert_eq!(report["judged_state_counts"]["planned"], 1);

        // A pre-existing result whose argument changes is judged again.
        write(
            &head.0,
            "corpus/arguments/MODAL-A.json",
            &json!({"id": "MODAL-A", "premise_statement_ids": ["Q", "N"], "inference_ids": ["I"],
                    "conclusion_statement_id": "M", "meaning": "m"})
            .to_string(),
        );
        assert_eq!(
            offending(&run_gate(&head.0, &base.0)),
            [("MODAL-A".to_owned(), "argument_changed".to_owned())]
        );
        let path = head.0.join("corpus/arguments/MODAL-A.json");
        fs::copy(base.0.join("corpus/arguments/MODAL-A.json"), &path).unwrap();

        // Removing the rival link that placed a pre-existing result fails it.
        fs::remove_file(head.0.join("corpus/relations/RIVAL.json")).unwrap();
        assert_eq!(
            offending(&run_gate(&head.0, &base.0)),
            [("CAUSE-A".to_owned(), "placement_lost".to_owned())]
        );
    }

    /// Writes a verified argument and its result, both `id`.
    fn successor(dir: &Path, id: &str, premises: &[&str], conclusion: &str) {
        write(
            dir,
            &format!("corpus/arguments/{id}.json"),
            &json!({"id": id, "premise_statement_ids": premises, "inference_ids": ["I"],
                    "conclusion_statement_id": conclusion, "meaning": "m"})
            .to_string(),
        );
        write(
            dir,
            &format!("corpus/results/{id}.json"),
            &json!({"id": id, "argument_id": id, "challenge_module": "c",
                    "solution_module": format!("TruthCore.Results.Modal.{id}.Solution"),
                    "theorem": "t", "comparator_config": "c", "status": "solution-present",
                    "transcription": "single_application"})
            .to_string(),
        );
    }

    fn supersede(dir: &Path, old: &str, by: &str) {
        let path = dir.join(format!("corpus/arguments/{old}.json"));
        let mut record: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        record["superseded"] = json!({"by": by, "reason": "r", "reference": "#2350"});
        fs::write(path, record.to_string()).unwrap();
    }

    /// A successor inherits its predecessor's placement standing (owner
    /// decision 2026-12-03, #2350).
    #[test]
    fn a_successor_inherits_its_predecessors_placement_standing() {
        let base = fixture();
        relation(
            &base.0,
            "RIVAL",
            ("statement", "C"),
            "alternative_to",
            ("statement", "P"),
        );

        // Backlog predecessor: its unplaced successor is backlog, not a failure.
        let head = copy(&base.0);
        successor(&head.0, "SUCC-B", &["N"], "Q");
        supersede(&head.0, "MODAL-B", "SUCC-B");
        let report = run_gate(&head.0, &base.0);
        assert_eq!(report["passed"], true, "{}", format_gate(&report));
        assert_eq!(report["judged"], json!([]));
        let inherited: Vec<&Value> = report["backlog"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|entry| entry["result_id"] == "SUCC-B")
            .collect();
        assert_eq!(inherited.len(), 1);
        assert_eq!(inherited[0]["inherited_from"], json!(["MODAL-B"]));
        assert_eq!(report["backlog_inherited_count"], 1);
        assert!(format_gate(&report).contains("1 successors inheriting"));

        // Placed predecessor: the successor must still be placed or reach.
        let head = copy(&base.0);
        successor(&head.0, "SUCC-C", &["P"], "N");
        supersede(&head.0, "CAUSE-A", "SUCC-C");
        assert_eq!(
            offending(&run_gate(&head.0, &base.0)),
            [("SUCC-C".to_owned(), "new".to_owned())]
        );
        // Placed like its predecessor (a rival), it passes.
        successor(&head.0, "SUCC-C", &["P"], "C");
        let report = run_gate(&head.0, &base.0);
        assert_eq!(report["passed"], true, "{}", format_gate(&report));
        assert_eq!(report["judged"][0]["result_id"], "SUCC-C");

        // A predecessor new since the base and unplaced was itself gated:
        // superseding it does not launder its debt into the backlog.
        let head = copy(&base.0);
        write(
            &head.0,
            "corpus/statements/Y.json",
            &json!({"id": "Y", "paraphrase": "y"}).to_string(),
        );
        successor(&head.0, "NEW", &["Q"], "Y");
        successor(&head.0, "SUCC-NEW", &["Q"], "Y");
        supersede(&head.0, "NEW", "SUCC-NEW");
        assert_eq!(
            offending(&run_gate(&head.0, &base.0)),
            [("SUCC-NEW".to_owned(), "new".to_owned())]
        );
        // A chain within one diff (MODAL-B, backlog, superseded by MID,
        // superseded by END) is followed back: END inherits MODAL-B's standing.
        let chained = copy(&base.0);
        successor(&chained.0, "MID", &["N"], "Q");
        successor(&chained.0, "END", &["N"], "Q");
        supersede(&chained.0, "MODAL-B", "MID");
        supersede(&chained.0, "MID", "END");
        let report = run_gate(&chained.0, &base.0);
        assert_eq!(report["passed"], true, "{}", format_gate(&report));
        let end = report["backlog"]
            .as_array()
            .unwrap()
            .iter()
            .find(|entry| entry["result_id"] == "END")
            .unwrap();
        assert_eq!(end["inherited_from"], json!(["MODAL-B"]));
        // The same chain from a placed base argument stays judged.
        let chained = copy(&base.0);
        successor(&chained.0, "MID", &["P"], "C");
        successor(&chained.0, "END", &["P"], "Y");
        write(
            &chained.0,
            "corpus/statements/Y.json",
            &json!({"id": "Y", "paraphrase": "y"}).to_string(),
        );
        supersede(&chained.0, "CAUSE-A", "MID");
        supersede(&chained.0, "MID", "END");
        assert_eq!(
            offending(&run_gate(&chained.0, &base.0)),
            [("END".to_owned(), "new".to_owned())]
        );

        // Mixed predecessors (one backlog, one gated) leave the successor gated.
        successor(&head.0, "SUCC-NEW", &["N"], "Q");
        supersede(&head.0, "MODAL-B", "SUCC-NEW");
        assert_eq!(
            offending(&run_gate(&head.0, &base.0)),
            [("SUCC-NEW".to_owned(), "new".to_owned())]
        );
    }

    #[test]
    fn the_gate_warns_on_new_undeclared_heuristic_transcriptions() {
        let base = fixture();
        let head = copy(&base.0);
        // A new result on the root path whose proof only applies its premise.
        write(
            &head.0,
            "corpus/arguments/APPLY.json",
            &json!({"id": "APPLY", "premise_statement_ids": ["C"], "inference_ids": ["I"],
                    "conclusion_statement_id": "P", "meaning": "m"})
            .to_string(),
        );
        let result = json!({"id": "APPLY", "argument_id": "APPLY", "challenge_module": "c",
                "solution_module": "TruthCore.Results.Case.APPLY.Solution",
                "theorem": "TruthCore.Results.Case.APPLY.t", "comparator_config": "c",
                "status": "solution-present"});
        write(&head.0, "corpus/results/APPLY.json", &result.to_string());
        write(
            &head.0,
            "TruthCore/Results/Case/APPLY/Solution.lean",
            "theorem t (P Q : Prop) (h : P → Q) (hp : P) : Q := by\n  exact h hp\n",
        );
        let report = run_gate(&head.0, &base.0);
        assert_eq!(report["passed"], true, "a warning never fails the gate");
        let warnings = report["undeclared_transcription_warnings"]
            .as_array()
            .unwrap();
        assert_eq!(warnings.len(), 1);
        assert_eq!(warnings[0]["result_id"], "APPLY");
        assert_eq!(warnings[0]["heuristic_kind"], "single_application");
        let text = format_gate(&report);
        assert!(text.contains("Warning (not failed)"), "{text}");
        assert!(text.contains("  P (result APPLY; heuristic single_application)"));
        // The judged reaching result is reported with its provenance.
        assert_eq!(
            report["judged"][0]["provenance"]["category"],
            "transcription_self"
        );
        assert_eq!(report["judged_provenance_counts"]["transcription_self"], 1);

        // Declared: no warning. Flagged at the base already: no warning.
        let mut declared = result.clone();
        declared["transcription"] = json!("single_application");
        write(&head.0, "corpus/results/APPLY.json", &declared.to_string());
        assert_eq!(
            run_gate(&head.0, &base.0)["undeclared_transcription_warnings"],
            json!([])
        );
        write(&head.0, "corpus/results/APPLY.json", &result.to_string());
        assert_eq!(
            run_gate(&head.0, &head.0)["undeclared_transcription_warnings"],
            json!([])
        );
    }

    #[test]
    fn the_gate_fails_lost_reaching_and_planned_placements() {
        // At the base, CAUSE-A reaches the root (a verified argument C -> ROOT)
        // and MODAL-A is planned (M targets P); the head drops both.
        let base = fixture();
        write(
            &base.0,
            "corpus/arguments/C-ROOT.json",
            &json!({"id": "C-ROOT", "premise_statement_ids": ["C"], "inference_ids": ["I"],
                    "conclusion_statement_id": "ROOT", "meaning": "m"})
            .to_string(),
        );
        write(
            &base.0,
            "corpus/results/C-ROOT.json",
            &json!({"id": "C-ROOT", "argument_id": "C-ROOT", "challenge_module": "c",
                    "solution_module": "TruthCore.Results.Case.C-ROOT.Solution",
                    "theorem": "t", "comparator_config": "c", "status": "solution-present"})
            .to_string(),
        );
        let paraphrase = "Necessary being exists in every accessible world.";
        let lean = "TruthCore.Modal.Kripke.m";
        plan(
            &base.0,
            "M",
            paraphrase,
            lean,
            json!({"target_statement_id": "P", "missing_bridge": "b", "blocker": "c"}),
        );
        assert_eq!(state(&base.0, "CAUSE-A"), REACHING);
        assert_eq!(state(&base.0, "MODAL-A"), "planned");
        let head = copy(&base.0);
        assert_eq!(run_gate(&head.0, &base.0)["passed"], true);

        fs::remove_file(head.0.join("corpus/arguments/C-ROOT.json")).unwrap();
        fs::remove_file(head.0.join("corpus/results/C-ROOT.json")).unwrap();
        assert_eq!(
            offending(&run_gate(&head.0, &base.0)),
            [("CAUSE-A".to_owned(), "placement_lost".to_owned())]
        );
        write(
            &head.0,
            "corpus/statements/M.json",
            &json!({"id": "M", "paraphrase": paraphrase, "lean_declaration": lean}).to_string(),
        );
        let report = run_gate(&head.0, &base.0);
        let mut lost = offending(&report);
        lost.sort();
        assert_eq!(
            lost,
            [
                ("CAUSE-A".to_owned(), "placement_lost".to_owned()),
                ("MODAL-A".to_owned(), "placement_lost".to_owned())
            ]
        );
        assert!(
            format_gate(&report).contains("  M (result MODAL-A; placed at the base, unplaced now)")
        );
    }

    #[test]
    fn standings_follow_the_agents_md_provenance_mapping() {
        for (state, category, established, expected) in [
            (REACHING, Some(SUBSTANTIVE), true, "established"),
            (REACHING, Some("transcription_closed"), true, "established"),
            (
                REACHING,
                Some(SUBSTANTIVE),
                false,
                "conditionally_supported",
            ),
            (
                REACHING,
                Some("refutation_support"),
                false,
                "conditionally_supported",
            ),
            (
                REACHING,
                Some("transcription_closed"),
                false,
                "connected_only",
            ),
            (
                REACHING,
                Some("transcription_self"),
                false,
                "connected_only",
            ),
            (REACHING, Some(RESTATES_CONCLUSION), false, "connected_only"),
            (
                REACHING,
                Some("transcription_open"),
                false,
                "connected_only",
            ),
            (REACHING, Some("loop_back"), false, "connected_only"),
            (REACHING, Some("registration_bare"), false, "connected_only"),
            (REACHING, Some("unverified_route"), false, "connected_only"),
            ("placed_diagnostic", None, false, "connected_only"),
            ("placed_rival", None, false, "connected_only"),
            ("planned", None, true, "planned"),
            (UNPLACED, None, true, UNPLACED),
        ] {
            assert_eq!(
                standing(state, category, established),
                expected,
                "{state} {category:?} {established}"
            );
        }
        // Every provenance key has a standing other than unplaced.
        for (key, _) in PROVENANCES {
            assert_ne!(standing(REACHING, Some(key), false), UNPLACED);
        }
    }

    #[test]
    fn placement_changes_lead_with_identities_and_close_with_the_count() {
        // At the base, CAUSE-A reaches the root through C-ROOT (C -> ROOT).
        let base = fixture();
        write(
            &base.0,
            "corpus/arguments/C-ROOT.json",
            &json!({"id": "C-ROOT", "premise_statement_ids": ["C"], "inference_ids": ["I"],
                    "conclusion_statement_id": "ROOT", "meaning": "m"})
            .to_string(),
        );
        write(
            &base.0,
            "corpus/results/C-ROOT.json",
            &json!({"id": "C-ROOT", "argument_id": "C-ROOT", "challenge_module": "c",
                    "solution_module": "TruthCore.Results.Case.C-ROOT.Solution",
                    "theorem": "t", "comparator_config": "c", "status": "solution-present"})
            .to_string(),
        );
        let run = |head: &Path| {
            let (head_corpus, base_corpus) =
                (Corpus::load(head).unwrap(), Corpus::load(&base.0).unwrap());
            placement_changes(
                head,
                &head_corpus,
                "ROOT",
                &base.0,
                &base_corpus,
                "ROOT",
                "BASE",
            )
        };
        let head = copy(&base.0);
        let report = run(&head.0);
        assert_eq!(report["changed"], false);
        assert_eq!(
            format_placement_changes(&report),
            "result placement changes for ROOT since BASE (placement is plumbing, not warrant)\n\
             no change"
        );

        // The head drops C-ROOT (CAUSE-A loses its route) and plans M -> P
        // (MODAL-A becomes planned).
        fs::remove_file(head.0.join("corpus/arguments/C-ROOT.json")).unwrap();
        fs::remove_file(head.0.join("corpus/results/C-ROOT.json")).unwrap();
        plan(
            &head.0,
            "M",
            "Necessary being exists in every accessible world.",
            "TruthCore.Modal.Kripke.m",
            json!({"target_statement_id": "P", "missing_bridge": "b", "blocker": "c"}),
        );
        let report = run(&head.0);
        assert_eq!(report["changed"], true);
        let changed: Vec<&str> = report["changes"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| entry["result_id"].as_str().unwrap())
            .collect();
        assert_eq!(changed, ["MODAL-A", "CAUSE-A", "C-ROOT"]);
        assert_eq!(report["changes"][1]["base"]["provenance"], SUBSTANTIVE);
        assert_eq!(report["changes"][1]["head"]["standing"], UNPLACED);
        assert_eq!(report["changes"][2]["head"], Value::Null);
        assert_eq!(
            (report["base_count"].as_u64(), report["head_count"].as_u64()),
            (Some(2), Some(3))
        );
        assert_eq!(
            format_placement_changes(&report),
            "result placement changes for ROOT since BASE (placement is plumbing, not warrant)
now planned:
  MODAL-A (conclusion M): unplaced -> planned
now unplaced (none of the four standings):
  CAUSE-A (conclusion C): conditionally supported by a substantive derivation (reaching, substantive) -> unplaced
no longer a verified result:
  C-ROOT (conclusion ROOT): conditionally supported by a substantive derivation (reaching, substantive) -> absent
diagnostic (scale, not progress): verified results not reaching the root 2 -> 3"
        );

        // An unavailable base is said so, with no comparison.
        let unavailable = json!({"root": "ROOT", "base": "GONE", "base_error": "no such revision"});
        assert_eq!(
            format_placement_changes(&unavailable),
            "result placement changes for ROOT since GONE (placement is plumbing, not warrant)\n\
             base unavailable, no comparison (no zero baseline is assumed): no such revision"
        );
    }

    /// The provenance of every reaching result of `root`, by result id.
    fn provenances(root: &Path) -> BTreeMap<String, Value> {
        let corpus = Corpus::load(root).unwrap();
        let records = Records::from_corpus(&corpus);
        let flags = crate::frontier::transcription_flags(root, &records);
        let frontier = thickness::frontier_inputs("ROOT", &records, &flags);
        place(&records, &frontier)
            .into_iter()
            .filter_map(|placement| {
                placement
                    .provenance
                    .map(|value| (text(placement.result, "id").to_owned(), value))
            })
            .collect()
    }

    #[test]
    fn provenance_separates_substantive_transcription_loop_back_and_bare_registration() {
        use std::sync::atomic::{AtomicU32, Ordering};
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let dir = Dir(std::env::temp_dir().join(format!(
            "truth-orphans-provenance-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        )));
        let root = &dir.0;
        for id in ["ROOT", "A", "X", "B", "D", "E", "S", "W", "R", "F", "G"] {
            write(
                root,
                &format!("corpus/statements/{id}.json"),
                &json!({"id": id, "paraphrase": format!("{id} holds.")}).to_string(),
            );
        }
        let argument = |id: &str, premises: &[&str], conclusion: &str, kind: Option<&str>| {
            write(
                root,
                &format!("corpus/arguments/{id}.json"),
                &json!({"id": id, "premise_statement_ids": premises, "inference_ids": ["I"],
                        "conclusion_statement_id": conclusion, "meaning": "m"})
                .to_string(),
            );
            let mut result = json!({"id": id, "argument_id": id, "challenge_module": "c",
                "solution_module": format!("TruthCore.Results.Case.{id}.Solution"),
                "theorem": "t", "comparator_config": "c", "status": "solution-present"});
            if let Some(kind) = kind {
                result["transcription"] = json!(kind);
            }
            write(
                root,
                &format!("corpus/results/{id}.json"),
                &result.to_string(),
            );
        };
        // A reaches the root by a sound derivation; X supports A soundly.
        argument("TOP", &["A"], "ROOT", None);
        argument("SUB", &["X"], "A", None);
        // B reaches only through BUP back to A: LOOP derives B from A.
        argument("BUP", &["B"], "A", None);
        argument("LOOP", &["A"], "B", None);
        // D reaches only through the declared transcription TR; E supports D.
        argument("TR", &["D"], "A", Some("assembly"));
        argument("DER", &["E"], "D", None);
        // F reaches only through the undeclared transcription TRO, whose other
        // premise G is open: no closure passes through it.
        argument("TRO", &["F", "G"], "A", None);
        write(
            root,
            "TruthCore/Results/Case/TRO/Solution.lean",
            "theorem t (P Q R : Prop) (h : P → Q → R) (hp : P) (hq : Q) : R := by\n  exact h hp hq\n",
        );
        argument("DERF", &["E"], "F", None);
        // S strengthens W (W on the root path); S is bare and open.
        argument("WUP", &["W"], "A", None);
        argument("REG", &["S"], "W", None);
        write(
            root,
            "corpus/relations/REL-S.json",
            &json!({"id": "REL-S", "subject_kind": "statement", "subject_id": "S",
                    "predicate": "strengthens", "object_kind": "statement", "object_id": "W",
                    "verification_result_id": "REG"})
            .to_string(),
        );
        // An unrelated, unplaced result has no provenance.
        argument("OFF", &["E"], "R", None);
        let found = provenances(root);
        let category = |id: &str| found[id]["category"].as_str().unwrap().to_owned();
        for id in ["TOP", "SUB", "BUP", "WUP"] {
            assert_eq!(category(id), SUBSTANTIVE, "{id}");
        }
        assert_eq!(category("LOOP"), "loop_back");
        assert_eq!(found["LOOP"]["reentered_premises"], json!(["A"]));
        assert_eq!(
            found["LOOP"]["route"],
            json!(["B", "BUP", "A", "TOP", "ROOT"])
        );
        assert_eq!(category("TR"), "transcription_self");
        assert_eq!(category("DER"), "transcription_closed");
        // D is closed as the conclusion of the verified non-transcription
        // DER (rule (a)), so rule (d) carries closure through TR.
        assert_eq!(
            found["DER"]["transcription_arguments"],
            json!([{"argument_id": "TR", "declared": true, "premises_closed": true}])
        );
        assert_eq!(category("TRO"), "transcription_self");
        assert_eq!(category("DERF"), "transcription_open");
        assert_eq!(
            found["DERF"]["transcription_arguments"],
            json!([{"argument_id": "TRO", "declared": false, "premises_closed": false}])
        );
        assert_eq!(category("REG"), "registration_bare");
        assert_eq!(found["SUB"]["route"], json!(["A", "TOP", "ROOT"]));
        assert!(!found.contains_key("OFF"));

        // A second route for D through a sound argument makes DER substantive.
        argument("DUP", &["D"], "ROOT", None);
        assert_eq!(provenances(root)["DER"]["category"], SUBSTANTIVE);

        // `--standings` lists every verified result, unplaced ones included,
        // with the standing its state and provenance give.
        let report = standings_report(root, &Corpus::load(root).unwrap(), "ROOT");
        let results = &report["results"];
        assert_eq!(results["DER"]["standing"], "conditionally_supported");
        assert_eq!(results["DER"]["provenance"], SUBSTANTIVE);
        assert_eq!(results["TR"]["standing"], "connected_only");
        assert_eq!(results["LOOP"]["standing"], "connected_only");
        assert_eq!(results["OFF"]["standing"], UNPLACED);
        assert!(results["OFF"]["provenance"].is_null());
        assert!(
            format_standings(&report)
                .contains("DER  conditionally_supported  reaching  substantive")
        );
    }
    /// #2190: a result that declares `restates_conclusion` is connected only
    /// (its own provenance key), and a route through it is a transcription
    /// route: closed only when all its premises are closed.
    #[test]
    fn restating_results_are_connected_only() {
        use std::sync::atomic::{AtomicU32, Ordering};
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let dir = Dir(std::env::temp_dir().join(format!(
            "truth-orphans-restates-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        )));
        let root = &dir.0;
        for id in ["ROOT", "A", "P", "Q", "H"] {
            write(
                root,
                &format!("corpus/statements/{id}.json"),
                &json!({"id": id, "paraphrase": format!("{id} holds.")}).to_string(),
            );
        }
        let argument = |id: &str, premises: &[&str], conclusion: &str, restates: bool| {
            write(
                root,
                &format!("corpus/arguments/{id}.json"),
                &json!({"id": id, "premise_statement_ids": premises, "inference_ids": ["I"],
                        "conclusion_statement_id": conclusion, "meaning": "m"})
                .to_string(),
            );
            let mut result = json!({"id": id, "argument_id": id, "challenge_module": "c",
                "solution_module": format!("TruthCore.Results.Case.{id}.Solution"),
                "theorem": "t", "comparator_config": "c", "status": "solution-present"});
            if restates {
                result["restates_conclusion"] = json!({"lemma": "Ns.iff", "note": "n"});
            }
            write(
                root,
                &format!("corpus/results/{id}.json"),
                &result.to_string(),
            );
        };
        argument("TOP", &["A"], "ROOT", false);
        // A reaches the root; RST derives it from P and Q, which restate it.
        argument("RST", &["P", "Q"], "A", true);
        // P is proved from H; Q stays open, so RST carries no closure.
        argument("DP", &["H"], "P", false);
        let found = provenances(root);
        let category = |id: &str| found[id]["category"].as_str().unwrap().to_owned();
        assert_eq!(category("TOP"), SUBSTANTIVE);
        assert_eq!(category("RST"), RESTATES_CONCLUSION);
        assert_eq!(category("DP"), "transcription_open");
        assert_eq!(
            found["DP"]["transcription_arguments"],
            json!([{"argument_id": "RST", "declared": true, "premises_closed": false}])
        );
        // With Q proved as well, rule (d) carries closure through RST.
        argument("DQ", &["H"], "Q", false);
        let found = provenances(root);
        assert_eq!(found["DP"]["category"], "transcription_closed");
        assert_eq!(found["RST"]["category"], RESTATES_CONCLUSION);
    }
}
