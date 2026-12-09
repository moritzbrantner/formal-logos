//! Sense-indexed terms.
//!
//! Each disambiguation gives its term a `term_label` (PRIOR) and its senses
//! an opaque uuid plus a stable display label TERM_n (PRIOR_1).
//!
//! - [`SenseLabels`]: which sense label each disambiguated term takes in a
//!   record (Python `scripts/sense_labels.py`);
//! - the sense index `truth check` validates arguments against (Python
//!   `corpus.sense_index`, `argument_term_senses`, `bridged`);
//! - the sense-mixing report, the legacy allowlist and its shrink-only
//!   ratchet (Python `scripts/sense_index.py report|allowlist|ratchet`).

use crate::{Corpus, Record as Entry, identity::Aliases};
use serde::Serialize;
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;

pub mod inclusions;
pub mod repoints;
pub mod triage;

type Record = Map<String, Value>;

struct Sense<'a> {
    label: &'a str,
    term: &'a str,
}

/// Python `sense_labels_from_data`: senses by definition, with the
/// statements and arguments records refer to.
pub struct SenseLabels<'a> {
    statements: HashMap<&'a str, &'a Record>,
    arguments: HashMap<&'a str, &'a Record>,
    by_definition: HashMap<&'a str, Vec<Sense<'a>>>,
    by_id: HashMap<&'a str, &'a str>,
}

fn text<'a>(record: &'a Record, field: &str) -> &'a str {
    record
        .get(field)
        .and_then(Value::as_str)
        .unwrap_or_default()
}

fn string<'a>(record: &'a Record, field: &str) -> Option<&'a str> {
    record.get(field).and_then(Value::as_str)
}

/// Whether a disambiguation's sense entry is retired (#1376). A retired entry
/// keeps its uuid, label and definition so that neither is ever reused or
/// renumbered, but it is no longer a sense of the term: linking its
/// definition is not a use of the term, and no `term_senses`, `sense_bridges`
/// or parameter tag may name it. `truth check` requires a non-empty reason.
pub(crate) fn is_retired(sense: &Value) -> bool {
    sense.get("retired").is_some()
}

/// The senses of a disambiguation that are not retired, in order.
pub fn active_senses(disambiguation: &Record) -> impl Iterator<Item = &Value> {
    disambiguation
        .get("senses")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter(|sense| !is_retired(sense))
}

/// The categories a retirement may give (#1376): the entry names no meaning
/// of the term (for example a shared dictionary type), it duplicates
/// another active sense of the same record, or (#2266) it names a meaning of
/// another term, registered under this one by mistake. A `misregistered`
/// entry may name a Prop-valued declaration, but its definition must stay an
/// active sense of some other term ([`sense_index`] checks this).
pub const RETIREMENT_CATEGORIES: &[&str] = &["not_a_meaning", "duplicate_of", "misregistered"];

/// Whether `reference` cites an issue (`#1376`) or a decision entry
/// (`docs/decisions/<date>-<NN>-<slug>.md`). Existence of the decision file
/// is checked by `truth senses ratchet`, which has the checkout.
pub fn retirement_reference(reference: &str) -> bool {
    let issue = reference.strip_prefix('#').is_some_and(|n| {
        !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) && !n.starts_with('0')
    });
    let decision = reference
        .strip_prefix("docs/decisions/")
        .is_some_and(|name| name.ends_with(".md") && !name.contains('/') && name.len() > 3);
    issue || decision
}

/// The problem with a sense's `retired` object, if any: `{category, reason,
/// reference[, duplicate_of]}`, where `duplicate_of` (required exactly for
/// that category) names another active sense of the same record.
pub(crate) fn retirement_problem(retired: &Value, active: &[&str]) -> Option<String> {
    let Some(object) = retired.as_object() else {
        return Some(
            "retired must be an object {category, reason, reference[, duplicate_of]}".into(),
        );
    };
    if let Some(key) = object.keys().find(|key| {
        !matches!(
            key.as_str(),
            "category" | "reason" | "reference" | "duplicate_of"
        )
    }) {
        return Some(format!(
            "retired has unknown field {key}; allowed: category, reason, reference, duplicate_of"
        ));
    }
    let field = |key: &str| object.get(key).and_then(Value::as_str).map(str::trim);
    let category = field("category").unwrap_or_default();
    if !RETIREMENT_CATEGORIES.contains(&category) {
        return Some(format!(
            "retired.category must be one of {}",
            RETIREMENT_CATEGORIES.join(", ")
        ));
    }
    if field("reason").is_none_or(str::is_empty) {
        return Some("retired.reason must be a non-empty string".into());
    }
    if !field("reference").is_some_and(retirement_reference) {
        return Some(
            "retired.reference must cite an issue (#NNNN) or a decision entry (docs/decisions/<file>.md)"
                .into(),
        );
    }
    match (category, field("duplicate_of")) {
        ("duplicate_of", Some(other)) if active.contains(&other) => None,
        ("duplicate_of", _) => {
            Some("retired.duplicate_of must name an active sense of the same record".into())
        }
        (_, Some(_)) => Some("retired.duplicate_of is only for the duplicate_of category".into()),
        _ => None,
    }
}

fn list<'a>(record: &'a Record, field: &str) -> Vec<&'a str> {
    record
        .get(field)
        .and_then(Value::as_array)
        .map(|items| items.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default()
}

impl<'a> SenseLabels<'a> {
    pub fn new(corpus: &'a Corpus) -> Self {
        let by_id_of = |kind| {
            corpus
                .records(kind)
                .into_iter()
                .map(|record| (text(record, "id"), record))
                .collect::<HashMap<_, _>>()
        };
        let mut by_definition: HashMap<&str, Vec<Sense>> = HashMap::new();
        let mut by_id = HashMap::new();
        let mut seen = HashSet::new();
        for disambiguation in corpus.records("disambiguations") {
            let term = text(disambiguation, "term_label");
            for sense in active_senses(disambiguation).filter_map(Value::as_object) {
                let id = text(sense, "id");
                if !seen.insert(id) {
                    continue;
                }
                let label = text(sense, "label");
                by_id.insert(id, label);
                by_definition
                    .entry(text(sense, "definition_id"))
                    .or_default()
                    .push(Sense { label, term });
            }
        }
        SenseLabels {
            statements: by_id_of("statements"),
            arguments: by_id_of("arguments"),
            by_definition,
            by_id,
        }
    }

    /// Python `record_definitions`.
    fn definitions(&self, record: &'a Record, with_argument: bool) -> Vec<&'a str> {
        let mut definitions = Vec::new();
        if record.contains_key("definition") && record.contains_key("term") {
            definitions.push(text(record, "id"));
        }
        definitions.extend(list(record, "definition_ids"));
        if let Some(statement) = self.statements.get(text(record, "statement_id")) {
            definitions.extend(list(statement, "definition_ids"));
        }
        if with_argument && let Some(argument) = self.arguments.get(text(record, "argument_id")) {
            definitions.extend(self.definitions(argument, false));
        }
        if record.contains_key("conclusion_statement_id") {
            let ids = std::iter::once(text(record, "conclusion_statement_id"))
                .chain(list(record, "premise_statement_ids"))
                .chain(list(record, "commitment_statement_ids"));
            for sid in ids {
                if let Some(statement) = self.statements.get(sid) {
                    definitions.extend(list(statement, "definition_ids"));
                }
            }
        }
        definitions
    }

    /// Python `record_sense_labels`: term -> sorted sense labels.
    pub fn labels(&self, record: &'a Record) -> BTreeMap<String, Vec<String>> {
        let mut labels: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for definition in self.definitions(record, true) {
            for sense in self.by_definition.get(definition).into_iter().flatten() {
                labels
                    .entry(sense.term.to_owned())
                    .or_default()
                    .insert(sense.label.to_owned());
            }
        }
        let mut declared: Vec<(&String, &Value)> = Vec::new();
        if let Some(Value::Object(map)) = record.get("term_senses") {
            declared.extend(map);
        }
        if let Some(argument) = self.arguments.get(text(record, "argument_id"))
            && let Some(Value::Object(map)) = argument.get("term_senses")
        {
            declared.extend(map);
        }
        for (term, sense) in declared {
            if let Some(label) = sense.as_str().and_then(|id| self.by_id.get(id)) {
                labels
                    .entry(term.clone())
                    .or_default()
                    .insert((*label).to_owned());
            }
        }
        labels
            .into_iter()
            .map(|(term, values)| (term, values.into_iter().collect()))
            .collect()
    }
}

/// Python `format_sense_labels`: `PRIOR_1, CAUSE_2`.
pub fn format_labels(labels: &BTreeMap<String, Vec<String>>) -> String {
    labels
        .values()
        .flatten()
        .cloned()
        .collect::<Vec<_>>()
        .join(", ")
}
/// One sense of the index (Python `sense_index` entry).
#[derive(Clone, PartialEq)]
pub(crate) struct IndexedSense {
    pub(crate) id: String,
    pub(crate) label: String,
    pub(crate) definition_id: String,
    pub(crate) term: String,
}

/// Python `sense_index`: senses by uuid and the senses each definition carries.
#[derive(Default)]
pub(crate) struct SenseIndex {
    pub(crate) by_id: HashMap<String, IndexedSense>,
    pub(crate) by_definition: HashMap<String, Vec<String>>,
    /// Definitional inclusions (#2212): `(stronger, weaker)` sense uuids of
    /// one disambiguation, the stronger sense's declaration reaching the
    /// weaker one's ([`inclusions`]). Empty unless loaded with
    /// [`SenseIndex::with_inclusions`].
    pub(crate) includes: HashSet<(String, String)>,
    /// Sense uuid -> its Lean declaration (with the inclusions).
    pub(crate) declarations: HashMap<String, String>,
    /// Statement declaration -> the sense declarations its type states
    /// (`direct`), states outside negative positions (`positive`) and
    /// reaches (`reached`), for the fresh entries of the generated file.
    pub(crate) record_reach: HashMap<String, inclusions::Reach>,
    /// `(sense uuid, declaration)` for every `lean_parameters` tag (#1784)
    /// of an active sense: in that declaration a binder expresses the sense.
    pub(crate) tagged: HashSet<(String, String)>,
    /// `(term, declaration, parameter)` of every tag of an active sense: a
    /// binder whose reading is recorded for that term. A tag records what the
    /// binder is for its own term only, so it accounts for the binder only
    /// there (a sense of another term may still be written inline from it).
    pub(crate) tagged_parameters: HashSet<(String, String, String)>,
    /// `(term, declaration, parameter)` of every `neutral_parameters` marker
    /// (#2352): an authored reading that the binder expresses no sense of
    /// the term in that declaration. It accounts for the binder for that
    /// term only, like a tag of the term, without naming a sense.
    pub(crate) neutral: HashSet<(String, String, String)>,
    /// Whether each marker counts (#2380): `Ok` only when every filling of
    /// the binder in the results that bind its declaration is a theorem
    /// variable or reaches no sense declaration of the term beyond the
    /// declaration's own type ([`inclusions::judge`]); `Err` gives the
    /// reason. A marker without an entry does not count.
    pub(crate) neutral_checks: HashMap<(String, String, String), Result<(), String>>,
}

impl SenseIndex {
    /// The index with the fresh data of the committed
    /// `corpus/sense-inclusions.json` at `root`; also returns the stale
    /// entries, which are ignored.
    pub(crate) fn with_inclusions(
        mut self,
        root: &Path,
        disambiguations: &[&Entry],
        statements: &[&Entry],
        arguments: &[&Entry],
        results: &[&Entry],
    ) -> Result<(Self, Vec<inclusions::Stale>), String> {
        let loaded = inclusions::load(root, disambiguations, statements, arguments, results)?;
        self.includes = loaded.edges;
        self.declarations = loaded.declarations;
        self.record_reach = loaded.records;
        self.neutral_checks = loaded.neutral;
        Ok((self, loaded.stale))
    }

    /// Copies the inclusion data of `other`.
    pub(crate) fn inclusions_from(&mut self, other: &SenseIndex) {
        self.includes = other.includes.clone();
        self.declarations = other.declarations.clone();
        self.record_reach = other.record_reach.clone();
        self.neutral_checks = other.neutral_checks.clone();
    }

    /// Whether the neutral marker `(term, declaration, parameter)` accounts
    /// for its binder: it is authored and its fillings pass the mechanical
    /// check of the generated file (#2380, [`inclusions::judge`]). Without
    /// fresh fillings it does not count, and the link stays used.
    pub(crate) fn neutral_counts(&self, key: &inclusions::MarkerKey) -> bool {
        self.neutral.contains(key) && matches!(self.neutral_checks.get(key), Some(Ok(())))
    }

    /// Whether `sense`, linked by the statement whose Lean declaration is
    /// `record`, is vocabulary documentation rather than a use (owner
    /// decision 2026-12-03, #2352; strict variant after the semantic
    /// challenge of #2362). It is, only when fresh data shows all of:
    /// the statement's type does not reach the sense's declaration; the type
    /// has no explicit `Prop`-valued binder without a parameter tag of the
    /// sense's own term (an untagged free predicate may formalize the sense,
    /// so the reading is unknown; a tag of another term does not say that
    /// no sense of this term is written from the binder); and no parameter tag of the sense sits on the statement's
    /// declaration or on a definition its entry unfolded. A binder marked
    /// neutral for the sense's term (`neutral_parameters`, #2352) is
    /// accounted for like a tagged one, for that term only. Without fresh data
    /// for the statement or a declaration for the sense, the link is a use
    /// (the rule before the decision). No name is read.
    pub(crate) fn unreached(&self, sense: &str, record: Option<&str>) -> bool {
        let Some(decl) = record else {
            return false;
        };
        let Some(reach) = self.record_reach.get(decl) else {
            return false;
        };
        let Some(own) = self.declarations.get(sense) else {
            return false;
        };
        if reach.coverage.is_empty() || reach.reached.contains(own) {
            return false;
        }
        let term = self
            .by_id
            .get(sense)
            .map(|entry| entry.term.clone())
            .unwrap_or_default();
        if !self.open_binders(&term, decl, reach).is_empty() {
            return false;
        }
        let tagged = std::iter::once(decl)
            .chain(reach.unfolded.iter().map(String::as_str))
            .any(|place| self.tagged.contains(&(sense.to_owned(), place.to_owned())));
        !tagged
    }

    /// The explicit `Prop`-valued binders of `decl` (whose fresh entry is
    /// `reach`) that neither a tag of `term` nor a neutral marker for `term`
    /// accounts for: while one is left, an unreached link of a sense of
    /// `term` on that statement stays a use ([`SenseIndex::unreached`]).
    pub(crate) fn open_binders(
        &self,
        term: &str,
        decl: &str,
        reach: &inclusions::Reach,
    ) -> Vec<String> {
        let mut open: Vec<String> = reach
            .binders
            .iter()
            .filter(|binder| {
                let key = (term.to_owned(), decl.to_owned(), (*binder).clone());
                !self.tagged_parameters.contains(&key) && !self.neutral_counts(&key)
            })
            .cloned()
            .collect();
        open.sort();
        open
    }

    /// Whether `sense`, linked by a record whose Lean declaration is
    /// `record` together with `senses`, is only an unfolding of another of
    /// them (#2212). Lean must show that the record's type states an including
    /// sense outside negative positions and does not state `sense` itself;
    /// without that data (an argument, a statement without fresh data) no
    /// sense is set aside.
    fn derived(&self, sense: &str, senses: &BTreeSet<String>, record: Option<&str>) -> bool {
        let Some(inclusions::Reach {
            coverage,
            direct,
            positive,
            ..
        }) = record.and_then(|decl| self.record_reach.get(decl))
        else {
            return false;
        };
        let Some(own) = self.declarations.get(sense) else {
            return false;
        };
        if coverage.is_empty() || direct.contains(own) {
            return false;
        }
        senses.iter().any(|other| {
            other != sense
                && self.includes.contains(&(other.clone(), sense.to_owned()))
                && !self.includes.contains(&(sense.to_owned(), other.clone()))
                && self
                    .declarations
                    .get(other)
                    .is_some_and(|decl| positive.contains(decl))
        })
    }
}

pub(crate) fn sense_index<'a>(
    disambiguations: impl IntoIterator<Item = &'a Entry>,
) -> Result<SenseIndex, String> {
    sense_index_activating(disambiguations, None)
}

/// [`sense_index`] with the retired sense `activate` treated as active: what
/// the corpus would use if that retirement were undone (`truth senses report`).
pub(crate) fn sense_index_activating<'a>(
    disambiguations: impl IntoIterator<Item = &'a Entry>,
    activate: Option<&str>,
) -> Result<SenseIndex, String> {
    let mut index = SenseIndex::default();
    // Every entry, retired ones included: a retired sense keeps its uuid,
    // label and definition reserved, so they take part in the consistency
    // and label checks, but only active senses enter the index (#1376).
    let mut all: HashMap<String, (IndexedSense, bool)> = HashMap::new();
    let mut order: Vec<String> = Vec::new();
    let mut term_definition: HashMap<(String, String), String> = HashMap::new();
    // `misregistered` retirements (#2266), checked once every record is read.
    let mut misregistered: Vec<(String, IndexedSense)> = Vec::new();
    for disambiguation in disambiguations {
        let fields = &disambiguation.fields;
        for marker in fields
            .get("neutral_parameters")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            let field = |key| marker.get(key).and_then(Value::as_str);
            if let (Some(decl), Some(parameter)) = (field("declaration"), field("parameter")) {
                index.neutral.insert((
                    text(fields, "term_label").to_owned(),
                    decl.to_owned(),
                    parameter.to_owned(),
                ));
            }
        }
        let senses = fields.get("senses").and_then(Value::as_array);
        for sense in senses.into_iter().flatten() {
            let field = |key| sense.get(key).and_then(Value::as_str).unwrap_or_default();
            let entry = IndexedSense {
                id: field("id").to_owned(),
                label: field("label").to_owned(),
                definition_id: field("definition_id").to_owned(),
                term: text(fields, "term_label").to_owned(),
            };
            let retired = is_retired(sense);
            if retired
                && sense["retired"].get("category").and_then(Value::as_str) == Some("misregistered")
            {
                misregistered.push((disambiguation.path.clone(), entry.clone()));
            }
            let known = all.get(&entry.id);
            if let Some((known, known_retired)) = known
                && (*known != entry || *known_retired != retired)
            {
                return Err(format!(
                    "{}: sense {} is already {} ({}{}) of {}",
                    disambiguation.path,
                    entry.id,
                    known.label,
                    known.definition_id,
                    if *known_retired { ", retired" } else { "" },
                    known.term
                ));
            }
            let key = (entry.term.clone(), entry.definition_id.clone());
            let first = term_definition
                .entry(key)
                .or_insert_with(|| entry.id.clone());
            if *first != entry.id {
                return Err(format!(
                    "{}: {} already has sense {first} under {}",
                    disambiguation.path, entry.definition_id, entry.term
                ));
            }
            if known.is_none() {
                if !retired || activate == Some(entry.id.as_str()) {
                    for tag in sense
                        .get("lean_parameters")
                        .and_then(Value::as_array)
                        .into_iter()
                        .flatten()
                    {
                        if let Some(decl) = tag.get("declaration").and_then(Value::as_str) {
                            index.tagged.insert((entry.id.clone(), decl.to_owned()));
                            if let Some(parameter) = tag.get("parameter").and_then(Value::as_str) {
                                index.tagged_parameters.insert((
                                    entry.term.clone(),
                                    decl.to_owned(),
                                    parameter.to_owned(),
                                ));
                            }
                        }
                    }
                    index
                        .by_definition
                        .entry(entry.definition_id.clone())
                        .or_default()
                        .push(entry.id.clone());
                    index.by_id.insert(entry.id.clone(), entry.clone());
                }
                order.push(entry.id.clone());
                all.insert(entry.id.clone(), (entry, retired));
            }
        }
    }
    // A misregistered entry names a meaning of another term (#2266): its
    // definition must remain an active sense of a different term, so the
    // retirement moves the meaning rather than silencing it.
    for (path, entry) in &misregistered {
        let elsewhere = all.values().any(|(other, other_retired)| {
            !other_retired && other.definition_id == entry.definition_id && other.term != entry.term
        });
        if !elsewhere {
            return Err(format!(
                "{path}: sense {}: a misregistered retirement must name a definition that is an active sense of another term ({} is not)",
                entry.label, entry.definition_id
            ));
        }
    }
    let mut labels: HashMap<(&str, &str), &str> = HashMap::new();
    for id in &order {
        let entry = &all[id].0;
        let first = labels
            .entry((entry.term.as_str(), entry.label.as_str()))
            .or_insert(entry.id.as_str());
        if *first != entry.id {
            return Err(format!(
                "corpus/disambiguations: sense label {} names two senses",
                entry.label
            ));
        }
    }
    Ok(index)
}

/// The records an argument's senses are read from, each with its Lean
/// declaration and definition ids: the argument itself (no declaration),
/// then its conclusion, premise and commitment statements.
fn sense_records<'r>(
    argument: &'r Record,
    statements: &HashMap<&str, &'r Record>,
) -> Vec<(Option<&'r str>, Vec<&'r str>)> {
    let mut records = vec![(None, list(argument, "definition_ids"))];
    let ids = std::iter::once(text(argument, "conclusion_statement_id"))
        .chain(list(argument, "premise_statement_ids"))
        .chain(list(argument, "commitment_statement_ids"));
    for sid in ids {
        if let Some(statement) = statements.get(sid) {
            records.push((
                string(statement, "lean_declaration"),
                list(statement, "definition_ids"),
            ));
        }
    }
    records
}

/// The senses one record links, by term label.
fn record_term_senses(
    definitions: &[&str],
    index: &SenseIndex,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut used: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for definition in definitions {
        for id in index.by_definition.get(*definition).into_iter().flatten() {
            let sense = &index.by_id[id];
            used.entry(sense.term.clone())
                .or_default()
                .insert(sense.id.clone());
        }
    }
    used
}

/// Every sense an argument's records link, by term label (Python
/// `argument_term_senses` before #2212): no inclusion is applied.
pub(crate) fn argument_linked_term_senses(
    argument: &Record,
    statements: &HashMap<&str, &Record>,
    index: &SenseIndex,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut used: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (_, definitions) in sense_records(argument, statements) {
        for (term, senses) in record_term_senses(&definitions, index) {
            used.entry(term).or_default().extend(senses);
        }
    }
    used
}

/// The senses an argument uses, by term label: what the mixing rule judges.
///
/// Used senses (owner decision 2026-12-03, #2352): a statement uses a linked
/// sense only when Lean shows that its type reaches the sense's declaration
/// (`reached`: direct occurrence or through the values of the sense
/// constants it states, any position), or a parameter tag of the sense sits
/// on the statement's declaration ([`SenseIndex::unreached`]); other links
/// document vocabulary. A statement without fresh data uses every sense it
/// links. The argument record's own links count only for senses some
/// statement uses.
///
/// Definitional inclusion (#2212): a statement that links a sense A whose
/// declaration reaches the declaration of another sense B of the term, and
/// whose own Lean type states A outside negative positions but not B, links
/// B only as an unfolding of A ("Which senses a statement links",
/// docs/corpus-model.md), so B is not a use of its own there. The argument
/// uses B when some record links B otherwise. A pure-A argument therefore
/// uses A alone, while an argument with a record in B (alone, stated
/// directly, or linked without Lean data) still uses both senses and needs a
/// bridge in either direction.
pub(crate) fn argument_term_senses(
    argument: &Record,
    statements: &HashMap<&str, &Record>,
    index: &SenseIndex,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut used: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    // The first record is the argument itself: its own links count only for
    // senses some statement uses, so they add nothing to the statements'.
    for (record, definitions) in sense_records(argument, statements).into_iter().skip(1) {
        for (term, senses) in record_term_senses(&definitions, index) {
            // A statement uses a linked sense it reaches (or links without
            // data), unless it is only the unfolding of another linked
            // sense (#2212).
            let own = senses
                .iter()
                .filter(|sense| {
                    !index.unreached(sense, record) && !index.derived(sense, &senses, record)
                })
                .cloned()
                .collect::<Vec<_>>();
            if !own.is_empty() {
                used.entry(term).or_default().extend(own);
            }
        }
    }
    used
}

/// Python `bridged`: the bridges for `term` connect every sense it uses.
pub(crate) fn bridged(term: &str, used: &BTreeSet<String>, bridges: &[Value]) -> bool {
    let mut edges: HashMap<&str, Vec<&str>> = HashMap::new();
    for bridge in bridges {
        let end = |key| bridge.get(key).and_then(Value::as_str).unwrap_or_default();
        if end("term") == term {
            edges.entry(end("from")).or_default().push(end("to"));
            edges.entry(end("to")).or_default().push(end("from"));
        }
    }
    let Some(start) = used.iter().next() else {
        return true;
    };
    let mut seen: HashSet<&str> = HashSet::from([start.as_str()]);
    let mut frontier = vec![start.as_str()];
    while let Some(node) = frontier.pop() {
        for next in edges.get(node).into_iter().flatten() {
            if seen.insert(next) {
                frontier.push(next);
            }
        }
    }
    used.iter().all(|sense| seen.contains(sense.as_str()))
}

/// Python `senses_without_distinct_declaration`: (path, sense) for every
/// sense without a `lean_declaration` or sharing one within its record.
pub(crate) fn senses_without_distinct_declaration<'a>(
    disambiguations: impl IntoIterator<Item = &'a Entry>,
) -> Vec<(&'a str, &'a Record)> {
    let mut missing = Vec::new();
    for disambiguation in disambiguations {
        let senses: Vec<&Record> = active_senses(&disambiguation.fields)
            .filter_map(Value::as_object)
            .collect();
        let mut declared: HashMap<Option<&str>, usize> = HashMap::new();
        for sense in &senses {
            *declared
                .entry(string(sense, "lean_declaration"))
                .or_default() += 1;
        }
        for sense in senses {
            let declaration = string(sense, "lean_declaration");
            if declaration.is_none() || declared[&declaration] > 1 {
                missing.push((disambiguation.path.as_str(), sense));
            }
        }
    }
    missing
}

// ---------------------------------------------------------------------------
// The sense-mixing report and the legacy allowlist (Python
// `scripts/sense_index.py report|allowlist|ratchet`, `corpus.sense_mixing`).

/// The legacy allowlists (#1233), relative to the checkout.
pub const ALLOWLIST: &str = "corpus/sense-index-allowlist.json";
/// The generated migration note (`report --write`).
pub const NOTE: &str = "docs/notes/sense-index-migration.md";

/// One argument using several senses of one term without a connecting
/// sense bridge (Python `sense_mixing` entry).
#[derive(Debug, Serialize, PartialEq)]
pub struct Mixing {
    pub path: String,
    pub argument_id: String,
    pub term: String,
    /// Sorted sense uuids.
    pub sense_ids: Vec<String>,
    /// Sorted sense labels.
    pub labels: Vec<String>,
}

/// A sense that is not its own Lean type (Python
/// `senses_without_distinct_declaration` entry).
#[derive(Debug, Serialize, PartialEq)]
pub struct Undeclared {
    pub path: String,
    pub disambiguation_id: String,
    pub id: String,
    pub label: String,
    pub lean_declaration: Option<String>,
}

/// Python `sense_mixing`: arguments whose terms take several senses without
/// connecting bridges, in argument file order and term order; a premise-free
/// `sense_mixing_control` argument is skipped.
pub(crate) fn mixing_in<'a>(
    arguments: impl IntoIterator<Item = &'a Entry>,
    statements: &HashMap<&str, &Record>,
    index: &SenseIndex,
) -> Vec<Mixing> {
    let empty = Vec::new();
    let mut mixing = Vec::new();
    for argument in arguments {
        let fields = &argument.fields;
        // A control is exempt; a superseded argument (#2342) no longer counts.
        if fields.get("sense_mixing_control") == Some(&Value::Bool(true))
            || crate::supersession::is_superseded(fields)
        {
            continue;
        }
        let bridges = fields
            .get("sense_bridges")
            .and_then(Value::as_array)
            .unwrap_or(&empty);
        for (term, senses) in argument_term_senses(fields, statements, index) {
            if senses.len() > 1 && !bridged(&term, &senses, bridges) {
                let mut labels: Vec<String> = senses
                    .iter()
                    .map(|id| index.by_id[id].label.clone())
                    .collect();
                labels.sort();
                mixing.push(Mixing {
                    path: argument.path.clone(),
                    argument_id: text(fields, "id").to_owned(),
                    term,
                    sense_ids: senses.into_iter().collect(),
                    labels,
                });
            }
        }
    }
    mixing
}

/// The sense-mixing report of a corpus.
#[derive(Debug, Serialize)]
pub struct Report {
    pub mixing: Vec<Mixing>,
    pub senses_without_lean_declaration: Vec<Undeclared>,
    /// Number of disambiguation records.
    pub disambiguations: usize,
    /// Number of active (not retired) senses they list.
    pub senses: usize,
    /// Every retired sense (#1376), with the arguments that would mix
    /// senses without a bridge if it were active again.
    pub retired: Vec<Retired>,
    /// Arguments whose linked senses would mix without a bridge but for a
    /// definitional inclusion (#2212).
    pub inclusions: Vec<InclusionEffect>,
    /// Committed inclusion entries ignored because their sources changed.
    pub stale_inclusions: Vec<String>,
}

/// What definitional inclusion (#2212) changes for one argument and term:
/// the senses its records link, the senses it uses once senses that are
/// only unfoldings of another linked sense are set aside, and the
/// inclusions that did so.
#[derive(Debug, Serialize, PartialEq)]
pub struct InclusionEffect {
    pub path: String,
    pub argument_id: String,
    pub term: String,
    /// Sorted labels of every linked sense.
    pub linked: Vec<String>,
    /// Sorted labels of the senses the argument uses.
    pub used: Vec<String>,
    /// `STRONGER ⊑ WEAKER` labels of the inclusions among the linked senses.
    pub inclusions: Vec<String>,
    /// Whether the used senses still mix without a bridge.
    pub still_mixing: bool,
}

/// The arguments whose unbridged mixing an inclusion clears or narrows.
pub(crate) fn inclusion_effects_in<'a>(
    arguments: impl IntoIterator<Item = &'a Entry>,
    statements: &HashMap<&str, &Record>,
    index: &SenseIndex,
) -> Vec<InclusionEffect> {
    let empty = Vec::new();
    let mut effects = Vec::new();
    let labels = |ids: &BTreeSet<String>| {
        let mut labels: Vec<String> = ids.iter().map(|id| index.by_id[id].label.clone()).collect();
        labels.sort();
        labels
    };
    for argument in arguments {
        let fields = &argument.fields;
        // A control is exempt; a superseded argument (#2342) no longer counts.
        if fields.get("sense_mixing_control") == Some(&Value::Bool(true))
            || crate::supersession::is_superseded(fields)
        {
            continue;
        }
        let bridges = fields
            .get("sense_bridges")
            .and_then(Value::as_array)
            .unwrap_or(&empty);
        let used = argument_term_senses(fields, statements, index);
        for (term, linked) in argument_linked_term_senses(fields, statements, index) {
            let own = used.get(&term).cloned().unwrap_or_default();
            if linked.len() < 2 || bridged(&term, &linked, bridges) || own == linked {
                continue;
            }
            let mut pairs: Vec<String> = index
                .includes
                .iter()
                .filter(|(a, b)| linked.contains(a) && linked.contains(b))
                .map(|(a, b)| format!("{} ⊑ {}", index.by_id[a].label, index.by_id[b].label))
                .collect();
            pairs.sort();
            effects.push(InclusionEffect {
                path: argument.path.clone(),
                argument_id: text(fields, "id").to_owned(),
                still_mixing: own.len() > 1 && !bridged(&term, &own, bridges),
                linked: labels(&linked),
                used: labels(&own),
                term,
                inclusions: pairs,
            });
        }
    }
    effects
}

/// One retired sense and what its retirement does.
#[derive(Debug, Serialize, PartialEq)]
pub struct Retired {
    pub path: String,
    pub disambiguation_id: String,
    pub id: String,
    pub label: String,
    pub term: String,
    pub category: String,
    pub reference: String,
    pub reason: String,
    /// The active sense of the same record a `duplicate_of` retirement
    /// names, or `None` (also when the named sense is not such a sense).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub duplicate_of: Option<String>,
    /// Arguments that would use this sense and another sense of the term
    /// without a bridge if the sense were active (sorted, deduplicated).
    pub would_mix: Vec<String>,
    /// Statements linking the retired sense's definition: the sense
    /// attributions the retirement withdraws.
    pub linking_statements: usize,
}

/// The statement records of `corpus` by id.
fn statements_by_id(corpus: &Corpus) -> HashMap<&str, &Record> {
    corpus
        .records("statements")
        .into_iter()
        .map(|record| (text(record, "id"), record))
        .collect()
}

/// The unbridged mixing of `corpus` checked out at `root`, with the
/// definitional inclusions committed there (the first part of [`report`]).
fn mixing_at(root: &Path, corpus: &Corpus) -> Result<Vec<Mixing>, String> {
    let disambiguations = corpus.entries("disambiguations");
    let (index, _) = sense_index(disambiguations.iter().copied())?.with_inclusions(
        root,
        &disambiguations,
        &corpus.entries("statements"),
        &corpus.entries("arguments"),
        &corpus.entries("results"),
    )?;
    let statements = statements_by_id(corpus);
    Ok(mixing_in(corpus.entries("arguments"), &statements, &index))
}

/// The current mixing and undeclared senses (Python `sense_index.mixing()`
/// and `undeclared()`), with the definitional inclusions committed at `root`
/// (#2212); fails on an inconsistent sense index.
pub fn report(root: &Path, corpus: &Corpus) -> Result<Report, String> {
    let disambiguations = corpus.entries("disambiguations");
    let (index, stale) = sense_index(disambiguations.iter().copied())?.with_inclusions(
        root,
        &disambiguations,
        &corpus.entries("statements"),
        &corpus.entries("arguments"),
        &corpus.entries("results"),
    )?;
    let stale_inclusions: Vec<String> = stale.iter().map(ToString::to_string).collect();
    let statements = statements_by_id(corpus);
    let mixing = mixing_in(corpus.entries("arguments"), &statements, &index);
    let ids: HashMap<&str, &str> = disambiguations
        .iter()
        .map(|record| (record.path.as_str(), text(&record.fields, "id")))
        .collect();
    let undeclared = senses_without_distinct_declaration(disambiguations.iter().copied())
        .into_iter()
        .map(|(path, sense)| Undeclared {
            path: path.to_owned(),
            disambiguation_id: ids[path].to_owned(),
            id: text(sense, "id").to_owned(),
            label: text(sense, "label").to_owned(),
            lean_declaration: string(sense, "lean_declaration").map(str::to_owned),
        })
        .collect();
    let senses = disambiguations
        .iter()
        .map(|record| active_senses(&record.fields).count())
        .sum();
    let mut retired = Vec::new();
    for disambiguation in &disambiguations {
        let fields = &disambiguation.fields;
        let entries = fields.get("senses").and_then(Value::as_array);
        for sense in entries
            .into_iter()
            .flatten()
            .filter(|sense| is_retired(sense))
        {
            let id = sense.get("id").and_then(Value::as_str).unwrap_or_default();
            let definition = sense
                .get("definition_id")
                .and_then(Value::as_str)
                .unwrap_or_default();
            let mut activated = sense_index_activating(disambiguations.iter().copied(), Some(id))?;
            activated.inclusions_from(&index);
            let would_mix: BTreeSet<String> =
                mixing_in(corpus.entries("arguments"), &statements, &activated)
                    .into_iter()
                    .filter(|entry| entry.sense_ids.iter().any(|sense| sense == id))
                    .map(|entry| entry.argument_id)
                    .collect();
            let field = |key: &str| {
                sense["retired"]
                    .get(key)
                    .and_then(Value::as_str)
                    .unwrap_or_default()
                    .to_owned()
            };
            retired.push(Retired {
                path: disambiguation.path.clone(),
                disambiguation_id: text(fields, "id").to_owned(),
                id: id.to_owned(),
                label: sense
                    .get("label")
                    .and_then(Value::as_str)
                    .unwrap_or_default()
                    .to_owned(),
                term: text(fields, "term_label").to_owned(),
                category: field("category"),
                reference: field("reference"),
                reason: field("reason"),
                duplicate_of: Some(field("duplicate_of")).filter(|other| {
                    active_senses(fields)
                        .any(|sense| sense.get("id").and_then(Value::as_str) == Some(other))
                }),
                would_mix: would_mix.into_iter().collect(),
                linking_statements: statements
                    .values()
                    .filter(|statement| list(statement, "definition_ids").contains(&definition))
                    .count(),
            });
        }
    }
    let inclusions = inclusion_effects_in(corpus.entries("arguments"), &statements, &index);
    Ok(Report {
        mixing,
        senses_without_lean_declaration: undeclared,
        disambiguations: disambiguations.len(),
        senses,
        retired,
        inclusions,
        stale_inclusions,
    })
}

impl Report {
    /// Python `allowlist_data`: `{arguments: {argument: {term: [sense ids]}},
    /// senses_without_lean_declaration: [sense ids]}`, sorted.
    pub fn allowlist(&self) -> Value {
        let mut arguments: BTreeMap<&str, BTreeMap<&str, &Vec<String>>> = BTreeMap::new();
        for entry in &self.mixing {
            arguments
                .entry(&entry.argument_id)
                .or_default()
                .insert(&entry.term, &entry.sense_ids);
        }
        let senses: BTreeSet<&str> = self
            .senses_without_lean_declaration
            .iter()
            .map(|sense| sense.id.as_str())
            .collect();
        json!({"arguments": arguments, "senses_without_lean_declaration": senses})
    }

    /// The allowlist file as `allowlist --write` writes it (Python
    /// `json.dumps(data, indent=2, ensure_ascii=False) + "\n"`).
    pub fn allowlist_text(&self) -> String {
        let mut text = serde_json::to_string_pretty(&self.allowlist()).unwrap_or_default();
        text.push('\n');
        text
    }

    /// Python `report_text`: the generated migration note.
    pub fn text(&self) -> String {
        let entries = &self.mixing;
        let arguments: BTreeSet<&str> = entries.iter().map(|e| e.argument_id.as_str()).collect();
        let single: Vec<&Mixing> = entries.iter().filter(|e| !e.term.contains('_')).collect();
        let single_arguments: BTreeSet<&str> =
            single.iter().map(|e| e.argument_id.as_str()).collect();
        let undeclared: BTreeSet<&str> = self
            .senses_without_lean_declaration
            .iter()
            .map(|sense| sense.id.as_str())
            .collect();
        let mut lines = vec![
            "# Sense-index migration".to_owned(),
            String::new(),
            "Generated by `truth senses report --write`; do not edit by hand.".to_owned(),
            String::new(),
            "Owner direction (2026-11-07): one argument uses one sense per disambiguated term,".to_owned(),
            "and an argument valid in several senses is recorded once per sense".to_owned(),
            "(docs/corpus-model.md, \"Sense-indexed terms\"). The migration gave each of the".to_owned(),
            format!("{} disambiguations a `term_label` and uuid senses labelled TERM_n.", self.disambiguations),
            String::new(),
            format!("{} existing arguments use two or more senses of one term without a", arguments.len()),
            format!("sense bridge ({} term uses). They are not rewritten: each is listed in", entries.len()),
            format!("`{ALLOWLIST}`, so `truth check` reports them as one"),
            "warning. A new argument, or an existing one that starts using a sense not".to_owned(),
            "allowlisted for it, is an error. To clear an entry, split the argument into one".to_owned(),
            "argument per sense, or list the premise relating the senses in `sense_bridges`,".to_owned(),
            "then regenerate the allowlist (`truth senses allowlist --write`).".to_owned(),
            String::new(),
            format!("Of these, {} arguments mix senses of a single-word", single_arguments.len()),
            format!("term ({} uses, e.g. PRIOR, CAUSE, GOD, NECESSARY). The rest mix the senses", single.len()),
            "of a compound disambiguation whose `term` names several related words (for example".to_owned(),
            "\"potency and mutability\"); there the senses are often different words rather than".to_owned(),
            "rival senses of one word, and splitting the record into one disambiguation per word".to_owned(),
            "may clear the entry without splitting the argument.".to_owned(),
            String::new(),
            "Senses are distinct Lean types: each sense names its own `lean_declaration`. Of the".to_owned(),
            format!("{} senses, {} have no distinct Lean declaration (none, or", self.senses, undeclared.len()),
            "the same constant as another sense of the record); they are allowlisted in the same file".to_owned(),
            "and are not finished senses. The allowlists may only shrink (#1233):".to_owned(),
            "`truth senses ratchet --base <merge-base>` fails on any added entry.".to_owned(),
            String::new(),
            "| Argument | Term | Senses |".to_owned(),
            "| --- | --- | --- |".to_owned(),
        ];
        let mut sorted: Vec<&Mixing> = entries.iter().collect();
        sorted.sort_by(|a, b| (&a.argument_id, &a.term).cmp(&(&b.argument_id, &b.term)));
        for entry in sorted {
            lines.push(format!(
                "| `{}` | {} | {} |",
                entry.argument_id,
                entry.term,
                entry.labels.join(", ")
            ));
        }
        lines.extend(self.retired_lines());
        lines.extend(self.inclusion_lines());
        lines.join("\n") + "\n"
    }

    /// The definitional-inclusion section (#2212): each argument whose
    /// linked senses would mix but for an inclusion, so that what the
    /// inclusions clear stays inspectable.
    pub fn inclusion_lines(&self) -> Vec<String> {
        if self.inclusions.is_empty() && self.stale_inclusions.is_empty() {
            return Vec::new();
        }
        let cleared = self.inclusions.iter().filter(|e| !e.still_mixing).count();
        let mut lines = vec![
            String::new(),
            "## Definitional inclusions".to_owned(),
            String::new(),
            "A sense whose Lean declaration is defined from another sense's declaration".to_owned(),
            "is linked together with it, so a record linking both uses the weaker sense only"
                .to_owned(),
            "as an unfolding of the stronger one (docs/corpus-model.md, \"Definitional".to_owned(),
            "inclusion between senses\"; `corpus/sense-inclusions.json`). These arguments"
                .to_owned(),
            "would mix the linked senses without a bridge; the inclusions leave the used"
                .to_owned(),
            format!(
                "senses. {cleared} of {} entr{} no longer mix.",
                self.inclusions.len(),
                if self.inclusions.len() == 1 {
                    "y"
                } else {
                    "ies"
                }
            ),
            String::new(),
            "| Argument | Term | Linked | Used | Inclusions | Still mixing |".to_owned(),
            "| --- | --- | --- | --- | --- | --- |".to_owned(),
        ];
        for effect in &self.inclusions {
            lines.push(format!(
                "| `{}` | {} | {} | {} | {} | {} |",
                effect.argument_id,
                effect.term,
                effect.linked.join(", "),
                effect.used.join(", "),
                effect.inclusions.join("; "),
                if effect.still_mixing { "yes" } else { "no" }
            ));
        }
        if !self.stale_inclusions.is_empty() {
            lines.push(String::new());
            lines.push(format!(
                "Stale inclusion entries, ignored until `truth senses inclusions --write`: {}.",
                self.stale_inclusions
                    .iter()
                    .map(|name| format!("`{name}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
        lines
    }

    /// The retired-senses section: each retirement and the arguments it
    /// keeps from mixing (#1376), so that its effect stays inspectable.
    pub fn retired_lines(&self) -> Vec<String> {
        if self.retired.is_empty() {
            return Vec::new();
        }
        let mut lines = vec![
            String::new(),
            "## Retired senses".to_owned(),
            String::new(),
            "A retired sense keeps its uuid and label but is no longer a sense of its term".to_owned(),
            "(docs/corpus-model.md, \"Retired senses\"). \"Linking statements\" counts the statements whose".to_owned(),
            "sense attribution the retirement withdraws; \"would mix\" lists the arguments that".to_owned(),
            "would use it with another sense of the term, unbridged, if it were active.".to_owned(),
            String::new(),
            "| Sense | Category | Reference | Linking statements | Would mix |".to_owned(),
            "| --- | --- | --- | --- | --- |".to_owned(),
        ];
        for retired in &self.retired {
            let mix = if retired.would_mix.is_empty() {
                "none".to_owned()
            } else {
                retired
                    .would_mix
                    .iter()
                    .map(|id| format!("`{id}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            lines.push(format!(
                "| {} `{}` | {} | {} | {} | {} |",
                retired.label,
                retired.id,
                retired.category,
                retired.reference,
                retired.linking_statements,
                mix
            ));
        }
        lines
    }
}

/// One flat allowlist entry: (argument, term, sense) or (sense,).
pub type AllowlistEntry = Vec<String>;

/// Python `allowlist_entries`: the flat entries of allowlist `data`, each
/// argument named by the uuid it resolves to among `aliases` (arguments)
/// when given. Fields of the wrong shape contribute nothing.
pub fn allowlist_entries(
    data: &Value,
    aliases: Option<&Aliases>,
) -> Result<BTreeSet<AllowlistEntry>, String> {
    let mut flat = BTreeSet::new();
    let arguments = data.get("arguments").and_then(Value::as_object);
    for (argument, terms) in arguments.into_iter().flatten() {
        let identity = match aliases {
            None => argument.clone(),
            Some(aliases) => match aliases.resolve(argument, Some(&["arguments"])) {
                Ok(id) => id,
                Err(crate::identity::Unresolved::Unknown) => argument.clone(),
                Err(crate::identity::Unresolved::Ambiguous(found)) => {
                    return Err(format!(
                        "{argument:?} names several records: {}; pass a uuid",
                        aliases.describe(&found)
                    ));
                }
            },
        };
        for (term, ids) in terms.as_object().into_iter().flatten() {
            for sense in ids
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(Value::as_str)
            {
                flat.insert(vec![identity.clone(), term.clone(), sense.to_owned()]);
            }
        }
    }
    let senses = data
        .get("senses_without_lean_declaration")
        .and_then(Value::as_array);
    for sense in senses.into_iter().flatten().filter_map(Value::as_str) {
        flat.insert(vec![sense.to_owned()]);
    }
    Ok(flat)
}

/// The outcome of [`ratchet`].
#[derive(Debug, Serialize)]
pub struct Ratchet {
    /// Senses retired at the head but not at the base (#1376); each is
    /// listed, and the ratchet fails when one cites no issue or decision.
    pub newly_retired: Vec<NewlyRetired>,
    /// Head entries no longer needed (may be removed).
    pub stale: Vec<AllowlistEntry>,
    /// Head entries the base did not have (the failure).
    pub added: Vec<AllowlistEntry>,
    /// Head entries the base did not have that only rename a sense retired
    /// as `duplicate_of` to its target (permitted; listed, never silent).
    pub relabels: Vec<Relabel>,
    /// Whether the allowlist exists at the base revision.
    pub compared: bool,
    /// Declaration-only re-points since the base and refused redefinitions
    /// (#2297): listed for review, never counted as progress.
    pub repoints: repoints::Repoints,
    /// Arguments superseded since the base (#2342): listed for review, never
    /// counted as progress; the ratchet fails when one's reference is bad.
    pub superseded: Vec<crate::supersession::Supersession>,
    /// Head entries the base did not have that only carry a superseded
    /// argument's base entry over to its successor (permitted; listed).
    pub transfers: Vec<Transfer>,
    /// Neutral markers added since the base (#2352), with the entries each
    /// clears or narrows: listed for review, never counted as progress.
    pub new_neutral: Vec<NewNeutral>,
    /// Results added or changed since the base that bind a declaration
    /// carrying a neutral marker, with the Challenge lines applying it: each
    /// new filling is reviewed like a new marker (#2352).
    pub marked_bindings: Vec<MarkedBinding>,
}

/// An allowlist entry carried from a superseded argument to the argument
/// that supersedes it (#2342): the base listed `from`/`term` with exactly
/// `senses`; `from` is superseded since the base by `to`; the head lists
/// `to`/`term` with the same senses, no longer lists `from`/`term`, the
/// successor actually mixes those senses, and the base had no entry for
/// `to`/`term` (owner approval 2026-12-03). The successor inherits that legacy mixing unchanged; it
/// adds none. Any other new entry is still an addition.
#[derive(Debug, Serialize, PartialEq)]
pub struct Transfer {
    pub from: String,
    pub to: String,
    pub term: String,
    pub senses: Vec<String>,
    pub reference: String,
}

/// Split the head entries the base lacks into permitted transfers and real
/// additions (see [`Transfer`]).
pub fn split_transfers(
    added: Vec<AllowlistEntry>,
    head: &BTreeSet<AllowlistEntry>,
    base: &BTreeSet<AllowlistEntry>,
    needed: &BTreeSet<AllowlistEntry>,
    superseded: &[crate::supersession::Supersession],
) -> (Vec<AllowlistEntry>, Vec<Transfer>) {
    let head_senses = senses_by_argument_term(head);
    let base_senses = senses_by_argument_term(base);
    let mut additions = Vec::new();
    let mut transfers: Vec<Transfer> = Vec::new();
    for entry in added {
        let transfer = match entry.as_slice() {
            [argument, term, _] => {
                let key = (argument.clone(), term.clone());
                let now = head_senses.get(&key);
                superseded
                    .iter()
                    .filter(|supersession| supersession.by == *argument)
                    .find(|supersession| {
                        let old_key = (supersession.argument_id.clone(), term.clone());
                        !base_senses.contains_key(&key)
                            && now.is_some()
                            // The superseded argument's entry is removed…
                            && !head_senses.contains_key(&old_key)
                            // …and the successor really mixes the term.
                            && now.is_some_and(|senses| {
                                senses.iter().all(|sense| {
                                    needed.contains(&vec![
                                        argument.clone(),
                                        term.clone(),
                                        sense.clone(),
                                    ])
                                })
                            })
                            && base_senses.get(&(supersession.argument_id.clone(), term.clone()))
                                == now
                    })
                    .map(|supersession| Transfer {
                        from: supersession.argument_id.clone(),
                        to: argument.clone(),
                        term: term.clone(),
                        senses: now.into_iter().flatten().cloned().collect(),
                        reference: supersession.reference.clone(),
                    })
            }
            _ => None,
        };
        match transfer {
            Some(transfer) => {
                if !transfers.contains(&transfer) {
                    transfers.push(transfer);
                }
            }
            None => additions.push(entry),
        }
    }
    (additions, transfers)
}

/// An allowlist entry renamed by a `duplicate_of` retirement (#2222): the
/// base listed `argument`/`term` with the retired sense `from`; the head lists
/// the retirement's target `to` in its place and keeps every other sense of
/// the entry unchanged. The ratchet permits it and lists it under the
/// retirement; any other new entry is still an addition.
#[derive(Debug, Serialize, PartialEq)]
pub struct Relabel {
    pub argument: String,
    pub term: String,
    pub from: String,
    pub to: String,
    pub retired_label: String,
    pub reference: String,
}

/// The per-(argument, term) sense sets of flattened allowlist entries.
fn senses_by_argument_term(
    entries: &BTreeSet<AllowlistEntry>,
) -> BTreeMap<(String, String), BTreeSet<String>> {
    let mut grouped: BTreeMap<(String, String), BTreeSet<String>> = BTreeMap::new();
    for entry in entries {
        if let [argument, term, sense] = entry.as_slice() {
            grouped
                .entry((argument.clone(), term.clone()))
                .or_default()
                .insert(sense.clone());
        }
    }
    grouped
}

/// Split the head entries the base lacks into permitted relabels and real
/// additions. An added entry `[argument, term, to]` is a relabel only when
/// (i) the base had an entry for `argument`/`term` naming a sense `from`,
/// (ii) `from` is retired at the head as `duplicate_of` `to`, (iii) the head
/// entry names `to` and no longer names `from`, and (iv) the entry's other
/// senses are unchanged.
pub fn split_relabels(
    added: Vec<AllowlistEntry>,
    head: &BTreeSet<AllowlistEntry>,
    base: &BTreeSet<AllowlistEntry>,
    retired: &[Retired],
) -> (Vec<AllowlistEntry>, Vec<Relabel>) {
    let head_senses = senses_by_argument_term(head);
    let base_senses = senses_by_argument_term(base);
    let mut additions = Vec::new();
    let mut relabels = Vec::new();
    for entry in added {
        let relabel = match entry.as_slice() {
            [argument, term, to] => {
                let key = (argument.clone(), term.clone());
                let empty = BTreeSet::new();
                let now = head_senses.get(&key).unwrap_or(&empty);
                base_senses.get(&key).and_then(|before| {
                    retired
                        .iter()
                        .find(|retirement| {
                            let from = &retirement.id;
                            retirement.term == *term
                                && retirement.category == "duplicate_of"
                                && retirement.duplicate_of.as_deref() == Some(to.as_str())
                                && before.contains(from)
                                && !now.contains(from)
                                && !before.contains(to)
                                && {
                                    let mut expected = before.clone();
                                    expected.remove(from);
                                    expected.insert(to.clone());
                                    expected == *now
                                }
                        })
                        .map(|retirement| Relabel {
                            argument: argument.clone(),
                            term: term.clone(),
                            from: retirement.id.clone(),
                            to: to.clone(),
                            retired_label: retirement.label.clone(),
                            reference: retirement.reference.clone(),
                        })
                })
            }
            _ => None,
        };
        match relabel {
            Some(relabel) => relabels.push(relabel),
            None => additions.push(entry),
        }
    }
    (additions, relabels)
}

/// A sense retired since the ratchet's base, and whether its reference holds.
#[derive(Debug, Serialize, PartialEq)]
pub struct NewlyRetired {
    pub id: String,
    pub label: String,
    pub term: String,
    pub category: String,
    pub reference: String,
    pub reason: String,
    pub would_mix: Vec<String>,
    pub linking_statements: usize,
    /// Why the retirement is not accepted (a malformed reference, a
    /// decision entry absent at the head, or, for `not_a_meaning`, no fresh
    /// definition-status entry confirming a Type-valued declaration), or
    /// `None`.
    pub problem: Option<String>,
}

/// One allowlisted mixing that untagged, unmarked binders keep: in the
/// statement whose declaration is `declaration`, the linked senses
/// `senses` of `term` are not reached and no tag of theirs is reached, so
/// only the `binders` keep them used (#2352). Each binder is a candidate for
/// a tag of the sense it expresses or, when it expresses no sense of the
/// term, a `neutral_parameters` marker; nothing is inferred.
#[derive(Debug, Serialize, PartialEq)]
pub struct BinderCandidate {
    pub argument_id: String,
    pub term: String,
    pub statement_id: String,
    pub declaration: String,
    pub senses: Vec<String>,
    pub binders: Vec<String>,
}

/// Whether each `neutral_parameters` marker of `corpus` counts under the
/// mechanical filling check (#2380): `Ok`, or why the binder stays open.
pub fn neutral_checks(
    root: &Path,
    corpus: &Corpus,
) -> Result<BTreeMap<inclusions::MarkerKey, Result<(), String>>, String> {
    let loaded = inclusions::load(
        root,
        &corpus.entries("disambiguations"),
        &corpus.entries("statements"),
        &corpus.entries("arguments"),
        &corpus.entries("results"),
    )?;
    Ok(loaded.neutral.into_iter().collect())
}

/// The [`BinderCandidate`]s of the current unbridged mixing of `corpus`.
pub fn binder_candidates(root: &Path, corpus: &Corpus) -> Result<Vec<BinderCandidate>, String> {
    let disambiguations = corpus.entries("disambiguations");
    let (index, _) = sense_index(disambiguations.iter().copied())?.with_inclusions(
        root,
        &disambiguations,
        &corpus.entries("statements"),
        &corpus.entries("arguments"),
        &corpus.entries("results"),
    )?;
    let statements = statements_by_id(corpus);
    let mixing = mixing_in(corpus.entries("arguments"), &statements, &index);
    let arguments: HashMap<&str, &Entry> = corpus
        .entries("arguments")
        .into_iter()
        .map(|entry| (text(&entry.fields, "id"), entry))
        .collect();
    let mut out = Vec::new();
    for entry in &mixing {
        let Some(argument) = arguments.get(entry.argument_id.as_str()) else {
            continue;
        };
        for (record, definitions) in sense_records(&argument.fields, &statements)
            .into_iter()
            .skip(1)
        {
            let Some(decl) = record else { continue };
            let Some(reach) = index.record_reach.get(decl) else {
                continue;
            };
            if reach.coverage.is_empty() {
                continue;
            }
            let linked = record_term_senses(&definitions, &index);
            let Some(senses) = linked.get(&entry.term) else {
                continue;
            };
            let binders = index.open_binders(&entry.term, decl, reach);
            if binders.is_empty() {
                continue;
            }
            // The senses only the binders keep used: unreached, no tag of
            // theirs reached.
            let kept: Vec<String> = senses
                .iter()
                .filter(|sense| {
                    index
                        .declarations
                        .get(*sense)
                        .is_some_and(|own| !reach.reached.contains(own))
                        && !std::iter::once(decl)
                            .chain(reach.unfolded.iter().map(String::as_str))
                            .any(|place| {
                                index.tagged.contains(&((*sense).clone(), place.to_owned()))
                            })
                })
                .map(|sense| index.by_id[sense].label.clone())
                .collect();
            if kept.is_empty() {
                continue;
            }
            let statement_id = sense_statement_id(&argument.fields, &statements, decl);
            out.push(BinderCandidate {
                argument_id: entry.argument_id.clone(),
                term: entry.term.clone(),
                statement_id,
                declaration: decl.to_owned(),
                senses: kept,
                binders,
            });
        }
    }
    out.dedup();
    Ok(out)
}

/// The id of the argument's statement whose declaration is `decl`.
fn sense_statement_id(
    argument: &Record,
    statements: &HashMap<&str, &Record>,
    decl: &str,
) -> String {
    std::iter::once(text(argument, "conclusion_statement_id"))
        .chain(list(argument, "premise_statement_ids"))
        .chain(list(argument, "commitment_statement_ids"))
        .find(|sid| {
            statements
                .get(sid)
                .is_some_and(|statement| string(statement, "lean_declaration") == Some(decl))
        })
        .unwrap_or_default()
        .to_owned()
}

/// A `neutral_parameters` marker added since the ratchet's base (#2352),
/// with the mixing entries (`argument / term: senses`) it clears or narrows
/// (the entry as it is without the marker): it removes a
/// binder from the used-sense rule, so it is listed for review like a
/// retirement, never counted as progress.
#[derive(Debug, Serialize, PartialEq)]
pub struct NewNeutral {
    pub term: String,
    pub declaration: String,
    pub parameter: String,
    pub reason: String,
    pub clears: Vec<String>,
}

/// The `(term, declaration, parameter)` neutral markers at `base`.
fn neutral_at(root: &Path, base: &str) -> BTreeSet<(String, String, String)> {
    let git = |args: &[&str]| {
        std::process::Command::new("git")
            .arg("-C")
            .arg(root)
            .args(args)
            .output()
            .ok()
            .filter(|output| output.status.success())
            .map(|output| output.stdout)
    };
    let mut out = BTreeSet::new();
    let Some(listed) = git(&[
        "grep",
        "-l",
        "\"neutral_parameters\"",
        base,
        "--",
        "corpus/disambiguations",
    ]) else {
        return out;
    };
    for line in String::from_utf8_lossy(&listed).lines() {
        let Some(shown) = git(&["show", line]) else {
            continue;
        };
        let Ok(record) = serde_json::from_slice::<Value>(&shown) else {
            continue;
        };
        let term = record
            .get("term_label")
            .and_then(Value::as_str)
            .unwrap_or_default();
        for marker in record
            .get("neutral_parameters")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            let field = |key| marker.get(key).and_then(Value::as_str);
            if let (Some(decl), Some(parameter)) = (field("declaration"), field("parameter")) {
                out.insert((term.to_owned(), decl.to_owned(), parameter.to_owned()));
            }
        }
    }
    out
}

/// The neutral markers added since `base`, each with the mixing entries
/// that come back when it alone is removed.
pub fn new_neutral(root: &Path, corpus: &Corpus, base: &str) -> Result<Vec<NewNeutral>, String> {
    let disambiguations = corpus.entries("disambiguations");
    let (index, _) = sense_index(disambiguations.iter().copied())?.with_inclusions(
        root,
        &disambiguations,
        &corpus.entries("statements"),
        &corpus.entries("arguments"),
        &corpus.entries("results"),
    )?;
    let before = neutral_at(root, base);
    let markers = crate::parameter_tags::read_neutral(
        disambiguations
            .iter()
            .map(|record| (record.path.as_str(), &record.fields)),
    )?;
    let statements = statements_by_id(corpus);
    // Keyed on the senses too, so that a marker that only narrows an entry
    // (three senses to two) is attributed as well.
    let key = |entry: &Mixing| {
        format!(
            "{} / {}: {}",
            entry.argument_id,
            entry.term,
            entry.labels.join(", ")
        )
    };
    let now: BTreeSet<String> = mixing_in(corpus.entries("arguments"), &statements, &index)
        .iter()
        .map(key)
        .collect();
    let mut out = Vec::new();
    for marker in markers {
        let id = (
            marker.term.clone(),
            marker.declaration.clone(),
            marker.parameter.clone(),
        );
        if before.contains(&id) {
            continue;
        }
        let mut without = sense_index(disambiguations.iter().copied())?;
        without.inclusions_from(&index);
        without.neutral.remove(&id);
        let clears = mixing_in(corpus.entries("arguments"), &statements, &without)
            .iter()
            .map(key)
            .filter(|entry| !now.contains(entry))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        out.push(NewNeutral {
            term: marker.term,
            declaration: marker.declaration,
            parameter: marker.parameter,
            reason: marker.reason,
            clears,
        });
    }
    Ok(out)
}

/// A result added or changed since the ratchet's base that binds a statement
/// whose declaration carries a neutral marker (#2352): the marker's
/// criterion quantifies over every filling, so each new binding is listed
/// for review with the lines of the result's Challenge that apply the
/// declaration, where the filler of the marked binder is written (a filling
/// such as `JointTrue A {x | NecessaryAt m w x} w` would state a sense the
/// marker denies). Read from the source text; nothing is judged.
#[derive(Debug, Serialize, PartialEq)]
pub struct MarkedBinding {
    pub result_id: String,
    pub argument_id: String,
    pub statement_id: String,
    pub declaration: String,
    /// `parameter (TERM)` of each marker on the declaration.
    pub markers: Vec<String>,
    /// Trimmed Challenge lines naming the declaration (its last component).
    pub applications: Vec<String>,
}

/// The [`MarkedBinding`]s among `results` whose record, argument record or
/// Challenge file is in `changed` (repository-relative paths); `source`
/// reads a repository-relative file.
pub(crate) fn marked_bindings_in(
    changed: &BTreeSet<String>,
    results: &[&Entry],
    arguments: &HashMap<&str, &Entry>,
    statements: &HashMap<&str, &Record>,
    markers: &[crate::parameter_tags::NeutralParameter],
    source: &dyn Fn(&str) -> Option<String>,
) -> Vec<MarkedBinding> {
    let mut by_declaration: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for marker in markers {
        by_declaration
            .entry(marker.declaration.as_str())
            .or_default()
            .push(format!("{} ({})", marker.parameter, marker.term));
    }
    let mut out = Vec::new();
    if by_declaration.is_empty() {
        return out;
    }
    for result in results {
        let fields = &result.fields;
        let argument_id = text(fields, "argument_id");
        let Some(argument) = arguments.get(argument_id) else {
            continue;
        };
        let challenge = format!(
            "{}.lean",
            text(fields, "challenge_module").replace('.', "/")
        );
        let touched = [
            result.path.as_str(),
            argument.path.as_str(),
            challenge.as_str(),
        ]
        .iter()
        .any(|path| changed.contains(*path));
        if !touched {
            continue;
        }
        let ids = std::iter::once(text(&argument.fields, "conclusion_statement_id"))
            .chain(list(&argument.fields, "premise_statement_ids"))
            .chain(list(&argument.fields, "commitment_statement_ids"));
        let text_of = source(&challenge).unwrap_or_default();
        for sid in ids {
            let Some(decl) = statements
                .get(sid)
                .and_then(|statement| string(statement, "lean_declaration"))
            else {
                continue;
            };
            let Some(marked) = by_declaration.get(decl) else {
                continue;
            };
            let short = decl.rsplit('.').next().unwrap_or(decl);
            let applications = text_of
                .lines()
                .filter(|line| {
                    line.match_indices(short).any(|(index, _)| {
                        let before = line[..index].chars().next_back();
                        let after = line[index + short.len()..].chars().next();
                        let ident = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
                        !before.is_some_and(ident) && !after.is_some_and(ident)
                    })
                })
                .map(|line| line.trim().to_owned())
                .collect();
            out.push(MarkedBinding {
                result_id: text(fields, "id").to_owned(),
                argument_id: argument_id.to_owned(),
                statement_id: sid.to_owned(),
                declaration: decl.to_owned(),
                markers: marked.clone(),
                applications,
            });
        }
    }
    out
}

/// The results added or changed since `base` that bind a marked declaration.
pub fn marked_bindings(
    root: &Path,
    corpus: &Corpus,
    base: &str,
) -> Result<Vec<MarkedBinding>, String> {
    let markers = crate::parameter_tags::read_neutral(
        corpus
            .entries("disambiguations")
            .iter()
            .map(|record| (record.path.as_str(), &record.fields)),
    )?;
    if markers.is_empty() {
        return Ok(Vec::new());
    }
    let output = std::process::Command::new("git")
        .arg("-C")
        .arg(root)
        .args([
            "diff",
            "--name-only",
            base,
            "--",
            "corpus/results",
            "corpus/arguments",
            "TruthCore",
        ])
        .output()
        .map_err(|error| format!("git diff: {error}"))?;
    let mut changed: BTreeSet<String> = String::from_utf8_lossy(&output.stdout)
        .lines()
        .map(str::to_owned)
        .collect();
    // Untracked new files count as added.
    if let Ok(untracked) = std::process::Command::new("git")
        .arg("-C")
        .arg(root)
        .args([
            "ls-files",
            "--others",
            "--exclude-standard",
            "--",
            "corpus/results",
            "corpus/arguments",
            "TruthCore",
        ])
        .output()
    {
        changed.extend(
            String::from_utf8_lossy(&untracked.stdout)
                .lines()
                .map(str::to_owned),
        );
    }
    let arguments: HashMap<&str, &Entry> = corpus
        .entries("arguments")
        .into_iter()
        .map(|entry| (text(&entry.fields, "id"), entry))
        .collect();
    let statements = statements_by_id(corpus);
    let results = corpus.entries("results");
    Ok(marked_bindings_in(
        &changed,
        &results,
        &arguments,
        &statements,
        &markers,
        &|path| std::fs::read_to_string(root.join(path)).ok(),
    ))
}

/// The sense uuids retired in the disambiguations at `base` (empty when the
/// revision has none or cannot be read).
fn retired_at(root: &Path, base: &str) -> BTreeSet<String> {
    let git = |args: &[&str]| {
        std::process::Command::new("git")
            .arg("-C")
            .arg(root)
            .args(args)
            .output()
            .ok()
            .filter(|output| output.status.success())
            .map(|output| output.stdout)
    };
    let mut ids = BTreeSet::new();
    let Some(listed) = git(&[
        "grep",
        "-l",
        "\"retired\"",
        base,
        "--",
        "corpus/disambiguations",
    ]) else {
        return ids;
    };
    for line in String::from_utf8_lossy(&listed).lines() {
        let Some(shown) = git(&["show", line]) else {
            continue;
        };
        let Ok(record) = serde_json::from_slice::<Value>(&shown) else {
            continue;
        };
        let senses = record.get("senses").and_then(Value::as_array);
        for sense in senses
            .into_iter()
            .flatten()
            .filter(|sense| is_retired(sense))
        {
            if let Some(id) = sense.get("id").and_then(Value::as_str) {
                ids.insert(id.to_owned());
            }
        }
    }
    ids
}

/// The senses retired at the head and not at `base`, with reference checks.
///
/// A `not_a_meaning` retirement new since the base must also be confirmed
/// by a fresh `corpus/definition-status.json` entry (#2242): `carriers`
/// gives the retirements the cache cannot confirm, and their reason becomes
/// the problem. `truth check` only warns on those, since an older
/// retirement's entry may go stale with any edit to its module.
pub fn newly_retired(
    root: &Path,
    report: &Report,
    base: &str,
    carriers: &crate::definition_status::CarrierRetirements,
) -> Vec<NewlyRetired> {
    let before = retired_at(root, base);
    report
        .retired
        .iter()
        .filter(|retired| !before.contains(&retired.id))
        .map(|retired| {
            let problem = if !retirement_reference(&retired.reference) {
                Some("the reference cites no issue (#NNNN) or decision entry".to_owned())
            } else if retired.reference.starts_with("docs/")
                && !root.join(&retired.reference).is_file()
            {
                Some(format!(
                    "decision entry {} does not exist",
                    retired.reference
                ))
            } else {
                carriers.unconfirmed.get(&retired.id).cloned()
            };
            NewlyRetired {
                id: retired.id.clone(),
                label: retired.label.clone(),
                term: retired.term.clone(),
                category: retired.category.clone(),
                reference: retired.reference.clone(),
                reason: retired.reason.clone(),
                would_mix: retired.would_mix.clone(),
                linking_statements: retired.linking_statements,
                problem,
            }
        })
        .collect()
}

/// Python `sense_index.ratchet`: the head allowlist (`head`, the validated
/// file or `{}`) against the current needs and against the allowlist at
/// `base`; the legacy allowlists may only shrink (#1233).
pub fn ratchet(
    root: &Path,
    corpus: &Corpus,
    report: &Report,
    head: &Value,
    base: &str,
) -> Result<Ratchet, String> {
    let aliases = corpus.aliases();
    let head = allowlist_entries(head, Some(&aliases))?;
    let needed = allowlist_entries(&report.allowlist(), None)?;
    let stale = head.difference(&needed).cloned().collect();
    let carriers = crate::definition_status::carrier_retirements(root, corpus)?;
    let newly_retired = newly_retired(root, report, base, &carriers);
    let repoints = repoints::since(root, corpus, &report.mixing, base)?;
    let superseded = crate::supersession::since(root, corpus, base);
    let new_neutral = new_neutral(root, corpus, base)?;
    let marked_bindings = marked_bindings(root, corpus, base)?;
    let shown = std::process::Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["show", &format!("{base}:{ALLOWLIST}")])
        .output()
        .map_err(|error| format!("git show: {error}"))?;
    if !shown.status.success() {
        return Ok(Ratchet {
            newly_retired,
            stale,
            added: Vec::new(),
            relabels: Vec::new(),
            compared: false,
            repoints,
            superseded,
            transfers: Vec::new(),
            new_neutral,
            marked_bindings,
        });
    }
    let base_data: Value = serde_json::from_slice(&shown.stdout)
        .map_err(|error| format!("{ALLOWLIST} at {base}: {error}"))?;
    let base_entries = allowlist_entries(&base_data, Some(&aliases))?;
    let (added, relabels) = split_relabels(
        head.difference(&base_entries).cloned().collect(),
        &head,
        &base_entries,
        &report.retired,
    );
    let (added, transfers) = split_transfers(added, &head, &base_entries, &needed, &superseded);
    Ok(Ratchet {
        newly_retired,
        stale,
        added,
        relabels,
        compared: true,
        repoints,
        superseded,
        transfers,
        new_neutral,
        marked_bindings,
    })
}

/// The head allowlist as `truth check` validates it (Python
/// `load_sense_allowlist`): `{}`-shaped empty lists when the file is absent.
pub fn read_allowlist(root: &Path) -> Result<Value, String> {
    crate::check::load_sense_allowlist(root)?;
    match std::fs::read_to_string(root.join(ALLOWLIST)) {
        Ok(text) => serde_json::from_str(&text).map_err(|error| format!("{ALLOWLIST}: {error}")),
        Err(_) => Ok(json!({"arguments": {}, "senses_without_lean_declaration": []})),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn allowlist_entries_flatten_arguments_and_senses() {
        let data = json!({"arguments": {"A": {"PRIOR": ["s1", "s2"]}},
                          "senses_without_lean_declaration": ["s3"]});
        let entries = allowlist_entries(&data, None).unwrap();
        let expected: BTreeSet<AllowlistEntry> = [
            vec!["A".into(), "PRIOR".into(), "s1".into()],
            vec!["A".into(), "PRIOR".into(), "s2".into()],
            vec!["s3".into()],
        ]
        .into_iter()
        .collect();
        assert_eq!(entries, expected);
        assert!(allowlist_entries(&json!({}), None).unwrap().is_empty());
    }

    #[test]
    fn a_superseded_arguments_entry_may_move_to_its_successor() {
        let entry = |argument: &str, term: &str, sense: &str| -> AllowlistEntry {
            vec![argument.into(), term.into(), sense.into()]
        };
        let base: BTreeSet<AllowlistEntry> =
            [entry("OLD", "T", "s1"), entry("OLD", "T", "s2")].into();
        let head: BTreeSet<AllowlistEntry> = [
            entry("NEW", "T", "s1"),
            entry("NEW", "T", "s2"),
            entry("NEW", "U", "u1"),
            entry("NEW", "U", "u2"),
        ]
        .into();
        let supersession = |by: &str| crate::supersession::Supersession {
            argument_id: "OLD".into(),
            label: String::new(),
            by: by.into(),
            by_label: String::new(),
            conclusion_statement_id: "C".into(),
            reason: "r".into(),
            reference: "#2342".into(),
            result_ids: Vec::new(),
            premises_added: Vec::new(),
            premises_removed: Vec::new(),
            premises_added_underived: Vec::new(),
            problem: None,
        };
        let added: Vec<AllowlistEntry> = head.difference(&base).cloned().collect();
        let (additions, transfers) =
            split_transfers(added.clone(), &head, &base, &head, &[supersession("NEW")]);
        // T moves unchanged; U is new mixing and still an addition.
        assert_eq!(transfers.len(), 1);
        assert_eq!(transfers[0].term, "T");
        assert_eq!(transfers[0].senses, vec!["s1", "s2"]);
        assert_eq!(
            additions,
            vec![entry("NEW", "U", "u1"), entry("NEW", "U", "u2")]
        );
        // Another successor gets no transfer.
        let (additions, transfers) =
            split_transfers(added, &head, &base, &head, &[supersession("OTHER")]);
        assert!(transfers.is_empty());
        assert_eq!(additions.len(), 4);
        // A changed sense set is not a transfer.
        let grown: BTreeSet<AllowlistEntry> = [
            entry("NEW", "T", "s1"),
            entry("NEW", "T", "s2"),
            entry("NEW", "T", "s3"),
        ]
        .into();
        let added: Vec<AllowlistEntry> = grown.difference(&base).cloned().collect();
        let (additions, transfers) =
            split_transfers(added, &grown, &base, &grown, &[supersession("NEW")]);
        assert!(transfers.is_empty());
        assert_eq!(additions.len(), 3);
        // The superseded argument's entry must be removed at the head.
        let both: BTreeSet<AllowlistEntry> = head.union(&base).cloned().collect();
        let added: Vec<AllowlistEntry> = both.difference(&base).cloned().collect();
        let (_, transfers) = split_transfers(added, &both, &base, &both, &[supersession("NEW")]);
        assert!(transfers.is_empty());
        // The successor must actually mix the term.
        let added: Vec<AllowlistEntry> = head.difference(&base).cloned().collect();
        let needed: BTreeSet<AllowlistEntry> =
            [entry("NEW", "U", "u1"), entry("NEW", "U", "u2")].into();
        let (_, transfers) = split_transfers(added, &head, &base, &needed, &[supersession("NEW")]);
        assert!(transfers.is_empty());
    }

    /// One term with senses s1 (declaration N.A) and s2 (N.B); a statement
    /// `stmt` (declaration N.stmt) and argument `arg` linking both.
    fn two_sense_fixture(tags: Value) -> (SenseIndex, Entry, Entry) {
        let disambiguation = Entry {
            path: "corpus/disambiguations/t.json".into(),
            fields: json!({"id": "d", "term_label": "T", "senses": [
                {"id": "s1", "label": "T_1", "definition_id": "D1", "lean_declaration": "N.A",
                 "lean_parameters": tags},
                {"id": "s2", "label": "T_2", "definition_id": "D2", "lean_declaration": "N.B"}]})
            .as_object()
            .unwrap()
            .clone(),
        };
        let mut index = sense_index([&disambiguation]).unwrap();
        index.declarations = [("s1", "N.A"), ("s2", "N.B")]
            .map(|(s, d)| (s.to_owned(), d.to_owned()))
            .into();
        let statement = Entry {
            path: "corpus/statements/s.json".into(),
            fields:
                json!({"id": "S", "lean_declaration": "N.stmt", "definition_ids": ["D1", "D2"]})
                    .as_object()
                    .unwrap()
                    .clone(),
        };
        let argument = Entry {
            path: "corpus/arguments/a.json".into(),
            fields:
                json!({"id": "A", "conclusion_statement_id": "S", "definition_ids": ["D1", "D2"]})
                    .as_object()
                    .unwrap()
                    .clone(),
        };
        (index, statement, argument)
    }

    fn used_of(index: &SenseIndex, statement: &Entry, argument: &Entry) -> Vec<String> {
        let statements: HashMap<&str, &Record> = [("S", &statement.fields)].into();
        argument_term_senses(&argument.fields, &statements, index)
            .get("T")
            .map(|senses| senses.iter().cloned().collect())
            .unwrap_or_default()
    }

    fn reach(reached: &[&str]) -> inclusions::Reach {
        let set = |names: &[&str]| names.iter().map(|n| (*n).to_owned()).collect();
        inclusions::Reach {
            coverage: set(&["N.A", "N.B"]),
            direct: set(reached),
            positive: set(reached),
            reached: set(reached),
            binders: HashSet::new(),
            unfolded: set(&["N.stmt"]),
        }
    }

    #[test]
    fn a_linked_sense_is_used_only_when_its_declaration_is_reached() {
        let (mut index, statement, argument) = two_sense_fixture(json!([]));
        // Fresh data: the type reaches N.A only, so s2 documents vocabulary
        // and the argument (whose own link to s2 adds nothing) uses s1 alone.
        index.record_reach.insert("N.stmt".into(), reach(&["N.A"]));
        assert_eq!(used_of(&index, &statement, &argument), vec!["s1"]);
        // Reaching both: both are used, so the argument mixes.
        index
            .record_reach
            .insert("N.stmt".into(), reach(&["N.A", "N.B"]));
        assert_eq!(used_of(&index, &statement, &argument), vec!["s1", "s2"]);
        // Reaching neither: no use at all.
        index.record_reach.insert("N.stmt".into(), reach(&[]));
        assert!(used_of(&index, &statement, &argument).is_empty());
    }

    #[test]
    fn missing_or_stale_data_keeps_every_link_a_use() {
        // No entry for the statement (missing, or dropped as stale by
        // `inclusions::load`): the rule before the decision applies.
        let (index, statement, argument) = two_sense_fixture(json!([]));
        assert_eq!(used_of(&index, &statement, &argument), vec!["s1", "s2"]);
        // A sense without a declaration is never judged unreached.
        let (mut index, statement, argument) = two_sense_fixture(json!([]));
        index.declarations.remove("s2");
        index.record_reach.insert("N.stmt".into(), reach(&["N.A"]));
        assert_eq!(used_of(&index, &statement, &argument), vec!["s1", "s2"]);
    }

    #[test]
    fn a_parameter_tag_on_the_statement_or_an_unfolded_declaration_counts_as_use() {
        let (mut index, statement, argument) = two_sense_fixture(json!([
            {"declaration": "N.stmt", "parameter": "R"}
        ]));
        index.record_reach.insert("N.stmt".into(), reach(&["N.B"]));
        assert_eq!(used_of(&index, &statement, &argument), vec!["s1", "s2"]);
        // A tag on a definition the statement's entry unfolded counts too.
        let (mut index, statement, argument) = two_sense_fixture(json!([
            {"declaration": "N.helper", "parameter": "R"}
        ]));
        let mut through = reach(&["N.B"]);
        through.unfolded.insert("N.helper".into());
        index.record_reach.insert("N.stmt".into(), through);
        assert_eq!(used_of(&index, &statement, &argument), vec!["s1", "s2"]);
        // A tag on an unrelated declaration does not.
        let (mut index, statement, argument) = two_sense_fixture(json!([
            {"declaration": "N.other", "parameter": "R"}
        ]));
        index.record_reach.insert("N.stmt".into(), reach(&["N.B"]));
        assert_eq!(used_of(&index, &statement, &argument), vec!["s2"]);
    }

    #[test]
    fn an_untagged_prop_binder_keeps_every_link_used_until_tagged() {
        // `N.stmt` has a free predicate `P`: the reading of s1 is unknown.
        let (mut index, statement, argument) = two_sense_fixture(json!([]));
        let mut open = reach(&["N.B"]);
        open.binders.insert("P".into());
        index.record_reach.insert("N.stmt".into(), open.clone());
        assert_eq!(used_of(&index, &statement, &argument), vec!["s1", "s2"]);
        // Tagged (here with s2), the binder is accounted for and s1 is
        // vocabulary again.
        let tagged = Entry {
            path: "corpus/disambiguations/t.json".into(),
            fields: json!({"id": "d", "term_label": "T", "senses": [
                {"id": "s1", "label": "T_1", "definition_id": "D1", "lean_declaration": "N.A"},
                {"id": "s2", "label": "T_2", "definition_id": "D2", "lean_declaration": "N.B",
                 "lean_parameters": [{"declaration": "N.stmt", "parameter": "P"}]}]})
            .as_object()
            .unwrap()
            .clone(),
        };
        let mut index2 = sense_index([&tagged]).unwrap();
        index2.declarations = index.declarations.clone();
        index2.record_reach.insert("N.stmt".into(), open.clone());
        assert_eq!(used_of(&index2, &statement, &argument), vec!["s2"]);
        // A tag of another term on the binder does not account for it here:
        // a sense of T may be written inline from a binder tagged for U.
        let other = Entry {
            path: "corpus/disambiguations/u.json".into(),
            fields: json!({"id": "u", "term_label": "U", "senses": [
                {"id": "u1", "label": "U_1", "definition_id": "E1", "lean_declaration": "N.U1",
                 "lean_parameters": [{"declaration": "N.stmt", "parameter": "P"}]},
                {"id": "u2", "label": "U_2", "definition_id": "E2", "lean_declaration": "N.U2"}]})
            .as_object()
            .unwrap()
            .clone(),
        };
        let plain = Entry {
            path: "corpus/disambiguations/t.json".into(),
            fields: json!({"id": "d", "term_label": "T", "senses": [
                {"id": "s1", "label": "T_1", "definition_id": "D1", "lean_declaration": "N.A"},
                {"id": "s2", "label": "T_2", "definition_id": "D2", "lean_declaration": "N.B"}]})
            .as_object()
            .unwrap()
            .clone(),
        };
        let mut index3 = sense_index([&plain, &other]).unwrap();
        index3.declarations = index.declarations.clone();
        index3.record_reach.insert("N.stmt".into(), open);
        assert_eq!(used_of(&index3, &statement, &argument), vec!["s1", "s2"]);
    }

    fn record(path: &str, fields: Value) -> Entry {
        Entry {
            path: path.into(),
            fields: fields.as_object().unwrap().clone(),
        }
    }

    #[test]
    fn a_neutral_marker_accounts_for_a_binder_for_its_own_term_only() {
        let (index, statement, argument) = two_sense_fixture(json!([]));
        let mut open = reach(&["N.B"]);
        open.binders.insert("P".into());
        let senses = json!([
            {"id": "s1", "label": "T_1", "definition_id": "D1", "lean_declaration": "N.A"},
            {"id": "s2", "label": "T_2", "definition_id": "D2", "lean_declaration": "N.B"}]);
        let neutral = json!([{"declaration": "N.stmt", "parameter": "P", "reason": "data"}]);
        let key = |term: &str| (term.to_owned(), "N.stmt".to_owned(), "P".to_owned());
        let build = |records: &[&Entry], open: &inclusions::Reach| {
            let mut built = sense_index(records.iter().copied()).unwrap();
            built.declarations = index.declarations.clone();
            built.record_reach.insert("N.stmt".into(), open.clone());
            // The fillings of both markers passed the check (#2380).
            built.neutral_checks.insert(key("T"), Ok(()));
            built.neutral_checks.insert(key("U"), Ok(()));
            built
        };
        // Without the marker the untagged binder keeps s1 used.
        let plain = record(
            "t.json",
            json!({"id": "d", "term_label": "T", "senses": senses}),
        );
        assert_eq!(
            used_of(&build(&[&plain], &open), &statement, &argument),
            vec!["s1", "s2"]
        );
        // Marked neutral for T: s1 is vocabulary, s2 (reached) stays used.
        let marked = record(
            "t.json",
            json!({"id": "d", "term_label": "T", "senses": senses, "neutral_parameters": neutral}),
        );
        assert_eq!(
            used_of(&build(&[&marked], &open), &statement, &argument),
            vec!["s2"]
        );
        // A marker for another term U does not account for the binder for T.
        let other = record(
            "u.json",
            json!({"id": "u", "term_label": "U", "senses": [
                {"id": "u1", "label": "U_1", "definition_id": "E1", "lean_declaration": "N.U1"},
                {"id": "u2", "label": "U_2", "definition_id": "E2", "lean_declaration": "N.U2"}],
                "neutral_parameters": neutral}),
        );
        assert_eq!(
            used_of(&build(&[&plain, &other], &open), &statement, &argument),
            vec!["s1", "s2"]
        );
        // A second unmarked binder still keeps the link used.
        let mut two = open.clone();
        two.binders.insert("Q".into());
        let built = build(&[&marked], &two);
        assert_eq!(used_of(&built, &statement, &argument), vec!["s1", "s2"]);
        assert_eq!(built.open_binders("T", "N.stmt", &two), vec!["Q"]);
        // Stale or missing data: the marker changes nothing, every link is used.
        let mut stale = build(&[&marked], &open);
        stale.record_reach.clear();
        assert_eq!(used_of(&stale, &statement, &argument), vec!["s1", "s2"]);
        // A filling that reaches another sense of T (#2380): the marker does
        // not count and the binder keeps s1 used.
        let mut hostile = build(&[&marked], &open);
        hostile
            .neutral_checks
            .insert(key("T"), Err("fills P with a sense".into()));
        assert_eq!(used_of(&hostile, &statement, &argument), vec!["s1", "s2"]);
        assert_eq!(hostile.open_binders("T", "N.stmt", &open), vec!["P"]);
        // No filling data for the marker: the conservative fallback.
        let mut unchecked = build(&[&marked], &open);
        unchecked.neutral_checks.clear();
        assert_eq!(used_of(&unchecked, &statement, &argument), vec!["s1", "s2"]);
        // A check result without the authored marker accounts for nothing.
        assert_eq!(
            used_of(&build(&[&plain], &open), &statement, &argument),
            vec!["s1", "s2"]
        );
    }

    #[test]
    fn ratchet_lists_new_bindings_of_marked_declarations_with_their_fillings() {
        let result = record(
            "corpus/results/r.json",
            json!({"id": "r", "argument_id": "a",
                   "challenge_module": "TruthCore.Results.X.Challenge"}),
        );
        let argument = record(
            "corpus/arguments/a.json",
            json!({"id": "a", "conclusion_statement_id": "S", "premise_statement_ids": []}),
        );
        let statement = json!({"id": "S", "lean_declaration": "N.JointTrue"});
        let statements: HashMap<&str, &Record> = [("S", statement.as_object().unwrap())].into();
        let arguments: HashMap<&str, &Entry> = [("a", &argument)].into();
        let marker = crate::parameter_tags::NeutralParameter {
            term: "T".into(),
            disambiguation_id: "d".into(),
            path: "t.json".into(),
            declaration: "N.JointTrue".into(),
            parameter: "S".into(),
            reason: "data".into(),
        };
        let source = |path: &str| {
            (path == "TruthCore/Results/X/Challenge.lean").then(|| {
                "theorem t : JointTrue A {x | NecessaryAt m w x} w := sorry\n-- JointTrueish\n"
                    .to_owned()
            })
        };
        let changed: BTreeSet<String> = ["TruthCore/Results/X/Challenge.lean".to_owned()].into();
        let found = marked_bindings_in(
            &changed,
            &[&result],
            &arguments,
            &statements,
            std::slice::from_ref(&marker),
            &source,
        );
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].markers, ["S (T)"]);
        // The hostile filling surfaces; a longer identifier does not match.
        assert_eq!(
            found[0].applications,
            ["theorem t : JointTrue A {x | NecessaryAt m w x} w := sorry"]
        );
        // Unchanged since the base: nothing is listed.
        let none = marked_bindings_in(
            &BTreeSet::new(),
            &[&result],
            &arguments,
            &statements,
            std::slice::from_ref(&marker),
            &source,
        );
        assert!(none.is_empty());
        // No marker on the declaration: nothing is listed.
        let unmarked =
            marked_bindings_in(&changed, &[&result], &arguments, &statements, &[], &source);
        assert!(unmarked.is_empty());
    }

    #[test]
    fn bridges_connect_every_used_sense() {
        let used: BTreeSet<String> = ["a", "b", "c"].map(String::from).into();
        let edge = |from: &str, to: &str| json!({"term": "T", "from": from, "to": to});
        assert!(!bridged("T", &used, &[edge("a", "b")]));
        assert!(bridged("T", &used, &[edge("a", "b"), edge("c", "b")]));
        assert!(!bridged("U", &used, &[edge("a", "b"), edge("c", "b")]));
    }
}
