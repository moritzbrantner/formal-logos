//! `truth type-lints`: advisory metadata lints over the elaborated types that
//! `truth bind-check` caches ([`crate::bind_types`]). Recurring review findings
//! (#2103 curation pass 2) that the records alone cannot decide:
//!
//! 1. **Whole-argument `tests` without a logical premise** (#2141). A `tests`
//!    relation whose object is a whole argument that registers a logical
//!    premise ([`LOGICAL_PREMISES`], for example `ExcludedMiddle`), while the
//!    subject result's certificate type does not reach that premise's
//!    declaration. The model then certifies the nonlogical premises only.
//! 2. **Definition not in the type.** A statement's `definition_ids` link a
//!    definition whose `lean_declaration` the statement's bound Lean type
//!    does not reach. When the type reaches the declaration of another sense
//!    of the same disambiguation, the warning names that sense instead (de
//!    dicto linked for de re, an adopted potency linked where the type
//!    quantifies over a free `InPotency`).
//! 3. **Bridge does not name both senses** (`bridge-names-senses`, #2239). A
//!    `sense_bridges` entry no bound item of whose bridge statement (a binder
//!    headed by its declaration in one of the argument's results, or the
//!    result type for `role: conclusion`) names both senses. An item names a
//!    sense when it *states* the sense's declaration (the exporter's `senses`:
//!    unfolding stops at sense constants, so a sense reached only through
//!    another sense's definition, a definitional inclusion, does not count),
//!    or when a `lean_parameters` tag of the sense sits on the statement's
//!    declaration; a sense without a declaration can be named only by a tag.
//!    Two limits: a tag counts per declaration, also where a route fills the
//!    tagged binder with another sense (lint 4 reports those uses); and occurrence is not relation, so a
//!    type that states both senses in unrelated conjuncts or under a negation
//!    passes. The bridge rule's direction and non-triviality conditions stay
//!    with review.
//! 4. **Tagged binder instantiated with another sense** (#2239, option d). A
//!    `lean_parameters` tag says a binder of a declaration carries sense S;
//!    a theorem may fill it with the predicate of another sense S' of the
//!    same term (777646a5's GOD_2 `God` filled with `σ.IsGod`, GOD_4). The
//!    exporter's `instantiations` give, at every application of a tagged
//!    declaration in a binder or result type, what fills the tagged binder.
//!    A filler constant that is the `lean_declaration` of S' (directly or
//!    as an alias) or a projection of a structure field tagged S', or one
//!    theorem variable filling binders tagged with S
//!    and S', is a passage between the senses: the argument must declare a
//!    `sense_bridges` entry for the pair. Unknown fillers (a compound
//!    predicate, a variable bound inside the type) are skipped. Entries
//!    cached for another set of tagged binders are unchecked, never a pass.
//!    Report-only in this slice; no gate.
//!
//! "Reaches" is computed by Lean (`scripts/BindTypes.lean`, `reaches`): the
//! tracked constants occurring in the elaborated type or in the values of the
//! project definitions it uses, unfolded transitively; a bound variable never
//! counts. A statement's bound type is every binder or result type whose head
//! is the statement's `lean_declaration`, in every fresh cache entry. Only
//! fresh entries are read: a stale or missing entry leaves its result
//! unchecked (reported, never guessed). Every finding is a warning: the
//! command never fails, and none of this is verification evidence.
//!
//! With a base ([`Scope::Since`]), the report is the corpus-wide findings
//! minus those the same lints find on the base records, matched by
//! [`finding_key`]. No base cache exists offline, so the base run reads
//! head's elaborated types and treats the results `bind-check --affected`
//! selects as unknown: a finding that depends on a changed certificate is
//! reported again rather than missed.

use crate::{
    Corpus,
    bind_types::{self, Inputs, Lookup},
    parameter_tags::ParameterTags,
};
use serde_json::{Map, Value, json};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    path::Path,
};

type Obj = Map<String, Value>;

/// Lean declarations of the logical premises a whole-argument test must
/// certify: general logical principles an argument registers as separate
/// premises. Their meaning is fixed by Lean, so a model of an argument's
/// other premises does not certify them by satisfying those.
pub const LOGICAL_PREMISES: &[&str] = &[
    "TruthCore.Logic.ExcludedMiddle",
    "TruthCore.Logic.PredicativeExcludedMiddle",
];

fn text<'a>(record: &'a Obj, key: &str) -> &'a str {
    record.get(key).and_then(Value::as_str).unwrap_or_default()
}

fn list<'a>(record: &'a Obj, key: &str) -> Vec<&'a str> {
    record
        .get(key)
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .collect()
}

/// The constants the exporter reports under `reaches`: every definition's and
/// sense's Lean declaration and the logical premises.
pub fn tracked_constants(corpus: &Corpus) -> BTreeSet<String> {
    let mut tracked: BTreeSet<String> = LOGICAL_PREMISES.iter().map(|d| (*d).to_owned()).collect();
    for definition in corpus.records("definitions") {
        let declaration = text(definition, "lean_declaration");
        if !declaration.is_empty() {
            tracked.insert(declaration.to_owned());
        }
    }
    for disambiguation in corpus.records("disambiguations") {
        for sense in disambiguation
            .get("senses")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            if let Some(declaration) = sense.get("lean_declaration").and_then(Value::as_str)
                && !declaration.is_empty()
            {
                tracked.insert(declaration.to_owned());
            }
        }
    }
    tracked
}

/// One described type: its head constant, the tracked constants it reaches
/// (`None` when the description predates `reaches`) and the sense constants
/// it states, unfolding stopped at each (`None` where the exporter was not
/// asked for them).
#[derive(Clone)]
struct Typed {
    head: String,
    reaches: Option<BTreeSet<String>>,
    senses: Option<BTreeSet<String>>,
}

fn names(value: &Value) -> Option<BTreeSet<String>> {
    value.as_array().map(|names| {
        names
            .iter()
            .filter_map(Value::as_str)
            .map(str::to_owned)
            .collect()
    })
}

fn typed(item: &Value) -> Typed {
    Typed {
        head: item["head"].as_str().unwrap_or_default().to_owned(),
        reaches: names(&item["reaches"]),
        senses: names(&item["senses"]),
    }
}

/// One result's tagged-binder instantiations (#2239): the exporter's
/// `instantiations` of each binder type, then of the result type.
#[derive(Clone)]
struct Instantiated {
    theorem: String,
    /// Binder names by position (the result is the item after the last).
    names: Vec<String>,
    items: Vec<Vec<Value>>,
}

/// The instantiations of a description, when every item carries them.
fn instantiated(theorem: &str, description: &Value) -> Option<Instantiated> {
    let binders = description["binders"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    let names = binders
        .iter()
        .map(|binder| binder["name"].as_str().unwrap_or_default().to_owned())
        .collect();
    let items = binders
        .iter()
        .chain(std::iter::once(&description["result"]))
        .map(|item| item.get("instantiations")?.as_array().cloned())
        .collect::<Option<Vec<_>>>()?;
    Some(Instantiated {
        theorem: theorem.to_owned(),
        names,
        items,
    })
}

/// The digest of the corpus's tagged binders, as the cache records it.
fn current_tagged_digest(corpus: &Corpus) -> Result<String, String> {
    let tags = ParameterTags::from_corpus(corpus)?;
    Ok(bind_types::tagged_digest(tags.binders().into_iter()))
}

/// The described binders and result of every result with a fresh cache
/// entry, and the results left unchecked (stale, missing or without
/// `reaches`), each with its reason.
pub struct Described {
    types: BTreeMap<String, Vec<Typed>>,
    /// Tagged-binder instantiations of fresh entries cached for the current
    /// tags (#2239).
    instantiated: BTreeMap<String, Instantiated>,
    /// Results whose instantiations cannot be read, with the reason.
    pub instantiations_unchecked: BTreeMap<String, String>,
    /// Argument id → terms the legacy allowlist lists for it.
    allowlisted: BTreeMap<String, BTreeSet<String>>,
    pub unchecked: BTreeMap<String, String>,
    /// Fresh entries whose `reaches` were computed for another tracked set
    /// (definitions or senses added or removed since): read for logical
    /// premises, which are always tracked, but not for definitions.
    tracking_outdated: BTreeSet<String>,
    /// Fresh entries whose `senses` were computed for another active sense
    /// set (a sense registered or retired since): their `senses` are dropped,
    /// so the bridge lint leaves them unchecked rather than judging them.
    senses_outdated: BTreeSet<String>,
    /// Tracked constant -> kind (`definition`, `projection`, …).
    kinds: BTreeMap<String, String>,
    /// Why nothing could be read, when the cache is unreadable.
    pub note: Option<String>,
}

impl Described {
    /// Reads the cache of `root` for every result of `corpus`. An unreadable
    /// cache leaves every result unchecked, with a note.
    pub fn load(root: &Path, corpus: &Corpus) -> Self {
        let (cache, note) = match bind_types::load(root) {
            Ok(cache) => (cache, None),
            Err(error) => (
                None,
                Some(format!("the elaborated-type cache is unreadable ({error})")),
            ),
        };
        let tracked = tracked_constants(corpus);
        let current = bind_types::tracked_digest(tracked.iter().map(String::as_str));
        let tagged = current_tagged_digest(corpus);
        let current_senses = bind_types::active_sense_digest(corpus);
        let inputs = Inputs::new(root);
        let mut types = BTreeMap::new();
        let mut unchecked = BTreeMap::new();
        let mut instantiated_map = BTreeMap::new();
        let mut instantiations_unchecked = BTreeMap::new();
        let mut tracking_outdated = BTreeSet::new();
        let mut senses_outdated = BTreeSet::new();
        for (id, record) in corpus.records_by_id("results") {
            let lookup = match &cache {
                Some(cache) => cache.lookup(&inputs, &record.fields),
                None => Lookup::Missing,
            };
            match lookup {
                Lookup::Fresh { description, .. } => {
                    let theorem = text(&record.fields, "theorem");
                    let recorded = cache.as_ref().and_then(|cache| cache.tagged_digest_of(id));
                    match (&tagged, instantiated(theorem, &description)) {
                        (Err(error), _) => {
                            instantiations_unchecked.insert(
                                id.to_owned(),
                                format!("parameter tags unreadable: {error}"),
                            );
                        }
                        (_, None) => {
                            instantiations_unchecked
                                .insert(id.to_owned(), "cached before instantiations".into());
                        }
                        (Ok(current), Some(found)) if recorded == Some(current.as_str()) => {
                            instantiated_map.insert(id.to_owned(), found);
                        }
                        (Ok(_), Some(_)) => {
                            instantiations_unchecked.insert(id.to_owned(), OTHER_TAGS.into());
                        }
                    }
                    let mut items: Vec<Typed> = description["binders"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .chain(std::iter::once(&description["result"]))
                        .map(typed)
                        .collect();
                    if items.iter().all(|item| item.reaches.is_some()) {
                        if cache.as_ref().and_then(|cache| cache.tracked_digest_of(id))
                            != Some(current.as_str())
                        {
                            tracking_outdated.insert(id.to_owned());
                        }
                        if items.iter().any(|item| item.senses.is_some())
                            && cache.as_ref().and_then(|cache| cache.sense_digest_of(id))
                                != Some(current_senses.as_str())
                        {
                            for item in &mut items {
                                item.senses = None;
                            }
                            senses_outdated.insert(id.to_owned());
                        }
                        types.insert(id.to_owned(), items);
                    } else {
                        unchecked.insert(id.to_owned(), "cached before `reaches`".into());
                    }
                }
                Lookup::Stale(reason) => {
                    unchecked.insert(id.to_owned(), format!("stale: {reason}"));
                    instantiations_unchecked.insert(id.to_owned(), format!("stale: {reason}"));
                }
                Lookup::Missing => {
                    let reason = if note.is_some() {
                        "cache unreadable"
                    } else {
                        "not in the cache"
                    };
                    unchecked.insert(id.to_owned(), reason.into());
                    instantiations_unchecked.insert(id.to_owned(), reason.into());
                }
            }
        }
        let kinds = cache
            .map(|cache| {
                cache
                    .tracked_kinds
                    .iter()
                    .filter_map(|(name, kind)| Some((name.clone(), kind.as_str()?.to_owned())))
                    .collect()
            })
            .unwrap_or_default();
        let allowlisted = crate::senses::read_allowlist(root)
            .map(|allowlist| allowlisted_terms(&allowlist))
            .unwrap_or_default();
        Self {
            types,
            instantiated: instantiated_map,
            instantiations_unchecked,
            allowlisted,
            unchecked,
            tracking_outdated,
            senses_outdated,
            kinds,
            note,
        }
    }

    /// Built from exporter descriptions keyed by result id and constant
    /// kinds (tests).
    pub fn from_descriptions(
        descriptions: &BTreeMap<String, Value>,
        kinds: &[(&str, &str)],
    ) -> Self {
        let types = descriptions
            .iter()
            .map(|(id, description)| {
                let items = description["binders"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .chain(std::iter::once(&description["result"]))
                    .map(typed)
                    .collect();
                (id.clone(), items)
            })
            .collect();
        let instantiated = descriptions
            .iter()
            .filter_map(|(id, description)| {
                let theorem = description["theorem"].as_str().unwrap_or_default();
                Some((id.clone(), instantiated(theorem, description)?))
            })
            .collect();
        Self {
            types,
            instantiated,
            instantiations_unchecked: BTreeMap::new(),
            allowlisted: BTreeMap::new(),
            unchecked: BTreeMap::new(),
            tracking_outdated: BTreeSet::new(),
            senses_outdated: BTreeSet::new(),
            kinds: kinds
                .iter()
                .map(|(name, kind)| ((*name).to_owned(), (*kind).to_owned()))
                .collect(),
            note: None,
        }
    }

    /// Records the legacy allowlist's terms per argument (tests).
    #[cfg(test)]
    fn allowlist(mut self, entries: &[(&str, &str)]) -> Self {
        for (argument, term) in entries {
            self.allowlisted
                .entry((*argument).to_owned())
                .or_default()
                .insert((*term).to_owned());
        }
        self
    }

    /// Marks results as described for another tracked set (tests).
    #[cfg(test)]
    fn outdate(mut self, results: &[&str]) -> Self {
        self.tracking_outdated
            .extend(results.iter().map(|id| (*id).to_owned()));
        self
    }

    /// The types read for the base run of [`Scope::Since`]: head's, except
    /// that the results whose certificate may have changed (`None`: every
    /// result) are unknown at base, and, when the base's active sense set
    /// differs from head's (`senses_changed`), so are the `senses` of every
    /// description: the exporter stops unfolding at the active sense
    /// declarations, so head's `senses` need not be base's, and a corpus-only
    /// sense registration or retirement selects no result.
    fn at_base(&self, affected: Option<&BTreeSet<String>>, senses_changed: bool) -> Self {
        let changed = |id: &String| affected.is_none_or(|affected| affected.contains(id));
        let mut unchecked = self.unchecked.clone();
        let mut senses_outdated = self.senses_outdated.clone();
        let types = self
            .types
            .iter()
            .filter(|(id, _)| {
                let keep = !changed(id);
                if !keep {
                    unchecked.insert((*id).clone(), "certificate inputs changed".into());
                }
                keep
            })
            .map(|(id, items)| {
                let mut items = items.clone();
                if senses_changed && items.iter().any(|item| item.senses.is_some()) {
                    for item in &mut items {
                        item.senses = None;
                    }
                    senses_outdated.insert(id.clone());
                }
                (id.clone(), items)
            })
            .collect();
        let mut instantiations_unchecked = self.instantiations_unchecked.clone();
        let instantiated = self
            .instantiated
            .iter()
            .filter(|(id, _)| {
                let keep = !changed(id);
                if !keep {
                    instantiations_unchecked
                        .insert((*id).clone(), "certificate inputs changed".into());
                }
                keep
            })
            .map(|(id, found)| (id.clone(), found.clone()))
            .collect();
        Self {
            types,
            instantiated,
            instantiations_unchecked,
            allowlisted: self.allowlisted.clone(),
            unchecked,
            tracking_outdated: self.tracking_outdated.clone(),
            senses_outdated,
            kinds: self.kinds.clone(),
            note: self.note.clone(),
        }
    }

    /// Everything a result's certificate type reaches (binders and result).
    fn certificate(&self, result: &str) -> Option<BTreeSet<&str>> {
        self.types.get(result).map(|items| {
            items
                .iter()
                .flat_map(|item| item.reaches.iter().flatten().map(String::as_str))
                .collect()
        })
    }
}

/// The scope of a run: everything, or the findings new since a base corpus.
pub enum Scope<'b> {
    All,
    /// The corpus-wide findings at head minus those the same lints find on
    /// the base records (head rules on base data). The base's elaborated
    /// types are not available offline, so the base run reads head's cache,
    /// except for the results whose certificate may have changed (affected,
    /// or with a new or changed record): those are unknown at base, and the
    /// findings that depend on them at head count as new.
    Since {
        base: &'b Corpus,
        /// The results whose certificate may have changed since the base, as
        /// `bind-check --affected` selects them (`scripts/affected_results.py`:
        /// the result record, its Comparator config directory, or a module
        /// its Challenge or Solution imports transitively changed); `None`
        /// when the change selects every result.
        affected_results: Option<BTreeSet<String>>,
    },
}

/// A finding's identity across base and head: lint kind plus the IDs and
/// declarations it is about, never labels.
fn finding_key(kind: &str, finding: &Value) -> String {
    let fields: &[&str] = match kind {
        "tests_missing_logical_premise" => &[
            "relation_id",
            "subject_result_id",
            "premise_statement_id",
            "lean_declaration",
        ],
        "instantiation_sense_passages" => &[
            "kind",
            "result_id",
            "term",
            "binder_sense_id",
            "other_sense_id",
        ],
        "bridge_sense_unnamed" => &[
            "argument_id",
            "term",
            "statement_id",
            "role",
            "from_sense_id",
            "to_sense_id",
            "missing",
        ],
        _ => &["statement_id", "definition_id", "definition_declaration"],
    };
    let mut key = kind.to_owned();
    for field in fields {
        key.push('\0');
        key.push_str(finding[*field].as_str().unwrap_or_default());
    }
    key
}

/// The lints over `corpus` with the types in `described`, within `scope`.
pub fn report(corpus: &Corpus, described: &Described, scope: &Scope) -> Value {
    let mut head = lint(corpus, described);
    let Scope::Since {
        base,
        affected_results,
    } = scope
    else {
        head["scope"] = json!("all");
        return head;
    };
    // A result whose record is new or changed counts as affected even when
    // the caller's selection missed it.
    let affected = affected_results.as_ref().map(|affected| {
        let mut affected = affected.clone();
        affected.extend(
            corpus
                .records_by_id("results")
                .filter(|(id, record)| {
                    base.get("results", id)
                        .is_none_or(|old| old.fields != record.fields)
                })
                .map(|(id, _)| id.to_owned()),
        );
        affected
    });
    let senses_changed =
        bind_types::active_sense_digest(base) != bind_types::active_sense_digest(corpus);
    let at_base = lint(base, &described.at_base(affected.as_ref(), senses_changed));
    for (kind, preexisting) in [
        ("tests_missing_logical_premise", "tests_preexisting"),
        ("definition_not_in_type", "definition_links_preexisting"),
        (
            "instantiation_sense_passages",
            "instantiation_passages_preexisting",
        ),
        ("bridge_sense_unnamed", "bridges_preexisting"),
    ] {
        let known: BTreeSet<String> = at_base[kind]
            .as_array()
            .into_iter()
            .flatten()
            .map(|finding| finding_key(kind, finding))
            .collect();
        let all = head[kind].as_array().cloned().unwrap_or_default();
        let total = all.len();
        let new: Vec<Value> = all
            .into_iter()
            .filter(|finding| !known.contains(&finding_key(kind, finding)))
            .collect();
        head[preexisting] = json!(total - new.len());
        head[kind] = Value::Array(new);
    }
    head["scope"] = json!("since_base");
    head
}

/// The corpus-wide lints over `corpus` with the types in `described`.
fn lint(corpus: &Corpus, described: &Described) -> Value {
    let statements: HashMap<&str, &Obj> = corpus
        .records_by_id("statements")
        .map(|(id, record)| (id, &record.fields))
        .collect();
    let label = |id: &str| -> String {
        statements
            .get(id)
            .map(|record| text(record, "label").to_owned())
            .unwrap_or_default()
    };
    let mut results_of: HashMap<&str, Vec<&str>> = HashMap::new();
    for (id, record) in corpus.records_by_id("results") {
        results_of
            .entry(text(&record.fields, "argument_id"))
            .or_default()
            .push(id);
    }

    // 1. Whole-argument tests that do not certify a registered logical premise.
    let mut tests_warnings = Vec::new();
    let mut tests_unchecked = 0usize;
    let mut tests_judged = 0usize;
    for (id, record) in corpus.records_by_id("relations") {
        let relation = &record.fields;
        if text(relation, "predicate") != "tests" || text(relation, "object_kind") != "argument" {
            continue;
        }
        let object = text(relation, "object_id");
        let Some(argument) = corpus.get("arguments", object) else {
            continue;
        };
        let subjects: Vec<&str> = match text(relation, "subject_kind") {
            "result" => vec![text(relation, "subject_id")],
            "argument" => results_of
                .get(text(relation, "subject_id"))
                .cloned()
                .unwrap_or_default(),
            _ => Vec::new(),
        };
        let logical: Vec<(&str, &str)> = list(&argument.fields, "premise_statement_ids")
            .into_iter()
            .filter_map(|premise| {
                let declaration = statements
                    .get(premise)
                    .map(|s| text(s, "lean_declaration"))?;
                LOGICAL_PREMISES
                    .contains(&declaration)
                    .then_some((premise, declaration))
            })
            .collect();
        if logical.is_empty() {
            continue;
        }
        tests_judged += 1;
        for subject in subjects {
            let Some(reached) = described.certificate(subject) else {
                tests_unchecked += 1;
                continue;
            };
            for (premise, declaration) in &logical {
                if !reached.contains(declaration) {
                    tests_warnings.push(json!({
                        "relation_id": id,
                        "subject_result_id": subject,
                        "argument_id": text(relation, "object_id"),
                        "premise_statement_id": premise,
                        "premise_label": label(premise),
                        "lean_declaration": declaration,
                    }));
                }
            }
        }
    }

    // 2. Linked definitions the statement's bound type does not reach.
    // Only entries described for the current tracked set: an older entry may
    // lack a definition added since.
    let mut bound: HashMap<&str, BTreeSet<&str>> = HashMap::new();
    for (result, items) in &described.types {
        if described.tracking_outdated.contains(result) {
            continue;
        }
        for item in items {
            if let Some(reaches) = &item.reaches {
                bound
                    .entry(item.head.as_str())
                    .or_default()
                    .extend(reaches.iter().map(String::as_str));
            }
        }
    }
    let mut sense_of: HashMap<&str, (&str, &str, &str)> = HashMap::new();
    let mut tagged: HashMap<&str, BTreeSet<&str>> = HashMap::new();
    for (id, record) in corpus.records_by_id("disambiguations") {
        for sense in crate::senses::active_senses(&record.fields).filter_map(Value::as_object) {
            let declaration = text(sense, "lean_declaration");
            if !declaration.is_empty() {
                sense_of.insert(declaration, (id, text(sense, "label"), declaration));
            }
            // A parameter tag (#1784) says that a binder of that declaration
            // expresses the sense: the authored link a free parameter needs.
            for tag in sense
                .get("lean_parameters")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .filter_map(Value::as_object)
            {
                tagged
                    .entry(text(sense, "definition_id"))
                    .or_default()
                    .insert(text(tag, "declaration"));
            }
        }
    }
    let mut definition_warnings = Vec::new();
    let (mut links_judged, mut links_unchecked, mut links_primitive, mut links_tagged) =
        (0usize, 0usize, 0usize, 0usize);
    for (id, record) in corpus.records_by_id("statements") {
        let statement = &record.fields;
        let declaration = text(statement, "lean_declaration");
        let linked = list(statement, "definition_ids");
        if declaration.is_empty() || linked.is_empty() {
            continue;
        }
        for definition_id in linked {
            let Some(definition) = corpus.get("definitions", definition_id) else {
                continue;
            };
            let defined = text(&definition.fields, "lean_declaration");
            if defined.is_empty() {
                continue;
            }
            // Only a definition with a value fixes a meaning a type can fail
            // to carry. A primitive (a structure field, an inductive, an
            // opaque constant) is by convention taken as a free parameter,
            // and an unseen kind is not judged.
            if described.kinds.get(defined).map(String::as_str) != Some("definition") {
                links_primitive += 1;
                continue;
            }
            if tagged
                .get(definition_id)
                .is_some_and(|declarations| declarations.contains(declaration))
            {
                links_tagged += 1;
                continue;
            }
            links_judged += 1;
            let Some(reached) = bound.get(declaration) else {
                links_unchecked += 1;
                continue;
            };
            if reached.contains(defined) {
                continue;
            }
            let other_senses: Vec<&str> = sense_of
                .get(defined)
                .map(|(disambiguation, _, _)| {
                    reached
                        .iter()
                        .copied()
                        .filter(|reached| {
                            sense_of
                                .get(reached)
                                .is_some_and(|(other, _, _)| other == disambiguation)
                        })
                        .collect()
                })
                .unwrap_or_default();
            definition_warnings.push(json!({
                "statement_id": id,
                "statement_label": label(id),
                "definition_id": definition_id,
                "definition_label": text(&definition.fields, "label"),
                "definition_declaration": defined,
                "sense_label": sense_of.get(defined).map(|(_, label, _)| *label),
                "type_uses_other_senses": other_senses.iter().map(|declaration| json!({
                    "lean_declaration": declaration,
                    "sense_label": sense_of.get(declaration).map(|(_, label, _)| *label),
                })).collect::<Vec<_>>(),
            }));
        }
    }
    let bridges = bridge_lint(corpus, described, &results_of, &label);
    let mut out = json!({
        "results_unchecked": described.unchecked.len(),
        "results_tracking_outdated": described.tracking_outdated.len(),
        "results_senses_outdated": described.senses_outdated.len(),
        "cache_note": described.note,
        "tests_judged": tests_judged,
        "tests_unchecked_subjects": tests_unchecked,
        "tests_missing_logical_premise": tests_warnings,
        "definition_links_judged": links_judged,
        "definition_links_primitive_or_unseen": links_primitive,
        "definition_links_parameter_tagged": links_tagged,
        "definition_links_unchecked": links_unchecked,
        "definition_not_in_type": definition_warnings,
        "bridges_judged": bridges.judged,
        "bridge_sides_tagged": bridges.sides_tagged,
        "bridges_unchecked": bridges.unchecked,
        "bridge_sense_unnamed": bridges.warnings,
    });
    if let (Value::Object(out), Value::Object(passages)) =
        (&mut out, instantiation_lint(corpus, described))
    {
        out.extend(passages);
    }
    out
}

/// The legacy allowlist's terms per argument (`arguments: {id: {TERM: […]}}`).
fn allowlisted_terms(allowlist: &Value) -> BTreeMap<String, BTreeSet<String>> {
    allowlist["arguments"]
        .as_object()
        .into_iter()
        .flatten()
        .map(|(argument, terms)| {
            let terms = terms
                .as_object()
                .into_iter()
                .flatten()
                .map(|(term, _)| term.clone())
                .collect();
            (argument.clone(), terms)
        })
        .collect()
}

/// An unordered pair of sense ids of one term.
type Pair = (String, String, String);

fn pair(term: &str, a: &str, b: &str) -> Pair {
    let (low, high) = if a <= b { (a, b) } else { (b, a) };
    (term.to_owned(), low.to_owned(), high.to_owned())
}

/// The `sense_bridges` pairs an argument declares.
fn declared_bridges(argument: &Obj) -> BTreeSet<Pair> {
    argument
        .get("sense_bridges")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(Value::as_object)
        .map(|bridge| {
            pair(
                text(bridge, "term"),
                text(bridge, "from"),
                text(bridge, "to"),
            )
        })
        .collect()
}

/// One site of a passage: where a tagged binder is filled.
fn site(found: &Instantiated, item: usize, instantiation: &Value, sense: &str) -> Value {
    let filler = &instantiation["filler"];
    let shown = match (filler["constant"].as_str(), filler["name"].as_str()) {
        (Some(constant), _) => constant.to_owned(),
        (None, Some(name)) => format!("variable {name}"),
        _ => String::new(),
    };
    json!({
        "item": found.names.get(item).map_or("⊢", String::as_str),
        "position": item,
        "role": if item < found.names.len() { "binder" } else { "result" },
        "declaration": instantiation["declaration"],
        "parameter": instantiation["parameter"],
        "binder_sense_id": sense,
        "filler": shown,
    })
}

/// The tags of one term on one binder.
#[derive(Default)]
struct TermTags<'a> {
    senses: BTreeSet<&'a str>,
    /// Some tag carries an `arguments` pattern.
    patterned: bool,
}

impl<'a> TermTags<'a> {
    /// The one sense of a plain (pattern-free) tag.
    fn single(&self) -> Option<&'a str> {
        match self.senses.iter().collect::<Vec<_>>()[..] {
            [sense] if !self.patterned => Some(sense),
            _ => None,
        }
    }
}

/// Why a fresh entry's instantiations are not read: the tags changed since.
const OTHER_TAGS: &str = "cached for another set of tagged binders";

/// 3. Tagged binders instantiated with another sense of the same term (#2239).
fn instantiation_lint(corpus: &Corpus, described: &Described) -> Value {
    let tags = match ParameterTags::from_corpus(corpus) {
        Ok(tags) => tags,
        Err(error) => {
            return json!({
                "instantiation_note": format!("parameter tags unreadable: {error}"),
                "instantiation_sense_passages": [],
                "instantiation_results_checked": 0,
                "instantiation_results_unchecked": described.instantiations_unchecked.len(),
            });
        }
    };
    // Tagged binder → term → its tags. Several senses of one term on one
    // binder are ambiguous. A tag with an `arguments` pattern gives the sense
    // of the binder applied to those fixed arguments only; the exporter does
    // not compare fixed arguments, so such a binder's fills are unknown.
    let mut binder_senses: HashMap<(&str, &str), BTreeMap<&str, TermTags>> = HashMap::new();
    for tag in tags.all() {
        let entry = binder_senses
            .entry((
                tag.parameter.declaration.as_str(),
                tag.parameter.parameter.as_str(),
            ))
            .or_default()
            .entry(tag.term.as_str())
            .or_default();
        entry.senses.insert(tag.sense_id.as_str());
        entry.patterned |= !tag.parameter.arguments.is_empty();
    }
    // Sense constant → (term, sense id); sense id → label.
    let mut constant_senses: HashMap<&str, BTreeSet<(&str, &str)>> = HashMap::new();
    let mut labels: HashMap<&str, &str> = HashMap::new();
    let disambiguations = corpus.records("disambiguations");
    for record in &disambiguations {
        let term = text(record, "term_label");
        for sense in crate::senses::active_senses(record).filter_map(Value::as_object) {
            labels.insert(text(sense, "id"), text(sense, "label"));
            let declaration = text(sense, "lean_declaration");
            if !declaration.is_empty() && !term.is_empty() {
                constant_senses
                    .entry(declaration)
                    .or_default()
                    .insert((term, text(sense, "id")));
            }
        }
    }
    // Every declared bridge of the corpus, for the pair it connects.
    let mut known: BTreeMap<Pair, BTreeMap<(String, String, String), usize>> = BTreeMap::new();
    for argument in corpus.records("arguments") {
        for bridge in argument
            .get("sense_bridges")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(Value::as_object)
        {
            let (from, to) = (text(bridge, "from"), text(bridge, "to"));
            *known
                .entry(pair(text(bridge, "term"), from, to))
                .or_default()
                .entry((
                    text(bridge, "statement_id").to_owned(),
                    from.to_owned(),
                    to.to_owned(),
                ))
                .or_default() += 1;
        }
    }
    let statement_label = |id: &str| -> String {
        corpus
            .get("statements", id)
            .map(|record| text(&record.fields, "label").to_owned())
            .unwrap_or_default()
    };
    let label = |id: &str| labels.get(id).copied().unwrap_or_default().to_owned();

    let (mut consistent, mut unknown, mut ambiguous) = (0usize, 0usize, 0usize);
    let (mut controls, mut single_sense_variable_sites, mut patterned) = (0usize, 0usize, 0usize);
    let mut passages = Vec::new();
    let mut bridged_passages = Vec::new();
    let mut superseded = 0usize;
    for (result_id, found) in &described.instantiated {
        let argument_id = corpus
            .get("results", result_id)
            .map(|record| text(&record.fields, "argument_id").to_owned())
            .unwrap_or_default();
        let argument = corpus
            .get("arguments", &argument_id)
            .map(|record| record.fields.clone())
            .unwrap_or_default();
        // A superseded argument's results are history (#2342): the sense
        // machinery leaves them out, as the one-sense rule does.
        if crate::supersession::is_superseded(&argument) {
            superseded += 1;
            continue;
        }
        let declared = declared_bridges(&argument);
        let control = argument.get("sense_mixing_control") == Some(&json!(true));
        // (kind, term, binder sense, other sense) → sites.
        let mut found_passages: BTreeMap<(&str, String, String, String), Vec<Value>> =
            BTreeMap::new();
        // Theorem variable → term → sense → sites.
        let mut variables: BTreeMap<u64, BTreeMap<&str, BTreeMap<&str, Vec<Value>>>> =
            BTreeMap::new();
        // A tag on the theorem's own binder gives that variable its sense.
        for (position, name) in found.names.iter().enumerate() {
            if let Some(terms) = binder_senses.get(&(found.theorem.as_str(), name.as_str())) {
                for (term, tags) in terms {
                    if let Some(sense) = tags.single() {
                        variables
                            .entry(position as u64)
                            .or_default()
                            .entry(term)
                            .or_default()
                            .entry(sense)
                            .or_default()
                            .push(json!({"item": name, "position": position,
                                         "declaration": found.theorem, "parameter": name,
                                         "binder_sense_id": sense, "filler": "(theorem binder)"}));
                    }
                }
            }
        }
        for (item, instantiations) in found.items.iter().enumerate() {
            for instantiation in instantiations {
                let key = (
                    instantiation["declaration"].as_str().unwrap_or_default(),
                    instantiation["parameter"].as_str().unwrap_or_default(),
                );
                let Some(terms) = binder_senses.get(&key) else {
                    continue;
                };
                let filler = &instantiation["filler"];
                let mut filler_senses: BTreeSet<(&str, &str)> = ["constant", "alias_of"]
                    .iter()
                    .filter_map(|field| filler[*field].as_str())
                    .filter_map(|constant| constant_senses.get(constant))
                    .flatten()
                    .copied()
                    .collect();
                // A projection of a tagged structure field (a shared frame's
                // `CausesIn`) carries that field's sense, when unambiguous and
                // not applied beyond the structure (`F.R esse` is not `F.R`).
                if let (Some(structure), Some(field), Some(0)) = (
                    filler["projection_of"].as_str(),
                    filler["field"].as_str(),
                    filler["extra_arguments"].as_u64(),
                ) && let Some(field_terms) = binder_senses.get(&(structure, field))
                {
                    for (term, tags) in field_terms {
                        if let Some(sense) = tags.single() {
                            filler_senses.insert((term, sense));
                        }
                    }
                }
                // A variable applied to arguments (`R esse`) is another
                // predicate than the variable: unknown.
                let variable = filler["variable"]
                    .as_u64()
                    .filter(|_| filler["applied"].as_u64() == Some(0));
                for (term, tags) in terms {
                    if tags.patterned {
                        patterned += 1;
                        continue;
                    }
                    let Some(sense) = tags.single() else {
                        ambiguous += 1;
                        continue;
                    };
                    if filler["variable"].is_u64() && variable.is_none() {
                        unknown += 1;
                        continue;
                    }
                    if let Some(variable) = variable {
                        variables
                            .entry(variable)
                            .or_default()
                            .entry(term)
                            .or_default()
                            .entry(sense)
                            .or_default()
                            .push(site(found, item, instantiation, sense));
                        continue;
                    }
                    let others: Vec<&str> = filler_senses
                        .iter()
                        .filter(|(other_term, _)| other_term == term)
                        .map(|(_, other)| *other)
                        .collect();
                    if others.is_empty() {
                        unknown += 1;
                    } else if others.contains(&sense) {
                        consistent += 1;
                    } else {
                        for other in others {
                            found_passages
                                .entry((
                                    "filled_with_other_sense",
                                    (*term).to_owned(),
                                    sense.to_owned(),
                                    other.to_owned(),
                                ))
                                .or_default()
                                .push(site(found, item, instantiation, sense));
                        }
                    }
                }
            }
        }
        for terms in variables.values() {
            for (term, senses) in terms {
                let ids: Vec<&&str> = senses.keys().collect();
                if ids.len() < 2 {
                    single_sense_variable_sites += senses.values().map(Vec::len).sum::<usize>();
                    continue;
                }
                for (index, first) in ids.iter().enumerate() {
                    for second in &ids[index + 1..] {
                        let sites: Vec<Value> = [first, second]
                            .iter()
                            .flat_map(|sense| senses[**sense].iter().cloned())
                            .collect();
                        found_passages
                            .entry((
                                "variable_across_senses",
                                (*term).to_owned(),
                                (**first).to_owned(),
                                (**second).to_owned(),
                            ))
                            .or_default()
                            .extend(sites);
                    }
                }
            }
        }
        for ((kind, term, sense, other), sites) in found_passages {
            let key = pair(&term, &sense, &other);
            if control {
                controls += 1;
                continue;
            }
            if declared.contains(&key) {
                // Coverage is unordered: list the declared direction for review.
                let declarations: Vec<Value> = argument
                    .get("sense_bridges")
                    .and_then(Value::as_array)
                    .into_iter()
                    .flatten()
                    .filter_map(Value::as_object)
                    .filter(|bridge| {
                        pair(
                            text(bridge, "term"),
                            text(bridge, "from"),
                            text(bridge, "to"),
                        ) == key
                    })
                    .map(|bridge| {
                        json!({
                            "statement_id": text(bridge, "statement_id"),
                            "from_sense_label": label(text(bridge, "from")),
                            "to_sense_label": label(text(bridge, "to")),
                            "role": bridge.get("role").and_then(Value::as_str).unwrap_or("premise"),
                        })
                    })
                    .collect();
                bridged_passages.push(json!({
                    "kind": kind,
                    "result_id": result_id,
                    "argument_id": argument_id,
                    "term": term,
                    "binder_sense_id": sense,
                    "binder_sense_label": label(&sense),
                    "other_sense_id": other,
                    "other_sense_label": label(&other),
                    "sites": sites,
                    "declared_bridges": declarations,
                }));
                continue;
            }
            let bridges: Vec<Value> = known
                .get(&key)
                .into_iter()
                .flatten()
                .map(|((statement, from, to), arguments)| {
                    json!({
                        "statement_id": statement,
                        "statement_label": statement_label(statement),
                        "from_sense_label": label(from),
                        "to_sense_label": label(to),
                        "arguments": arguments,
                    })
                })
                .collect();
            passages.push(json!({
                "kind": kind,
                "result_id": result_id,
                "argument_id": argument_id,
                "argument_label": text(&argument, "label"),
                "term": term,
                "binder_sense_id": sense,
                "binder_sense_label": label(&sense),
                "other_sense_id": other,
                "other_sense_label": label(&other),
                "allowlisted": described
                    .allowlisted
                    .get(&argument_id)
                    .is_some_and(|terms| terms.contains(&term)),
                "sites": sites,
                "known_bridges": bridges,
            }));
        }
    }
    json!({
        "instantiation_results_checked": described.instantiated.len() - superseded,
        "instantiation_results_superseded": superseded,
        "instantiation_results_unchecked": described.instantiations_unchecked.len(),
        "instantiations_consistent": consistent,
        "instantiations_unknown_filler": unknown,
        "instantiations_variable_one_sense": single_sense_variable_sites,
        "instantiations_ambiguous_tag": ambiguous,
        "instantiations_pattern_tag": patterned,
        "instantiation_results_cached_for_other_tags": described
            .instantiations_unchecked
            .values()
            .filter(|reason| reason.as_str() == OTHER_TAGS)
            .count(),
        "instantiation_passages_bridged": bridged_passages.len(),
        "instantiation_bridged_passages": bridged_passages,
        "instantiation_passages_controls": controls,
        "instantiation_sense_passages": passages,
    })
}

/// The outcome of the `bridge-names-senses` lint over one corpus.
struct BridgeLint {
    judged: usize,
    /// Sides named by a parameter tag and by no bound item's type.
    sides_tagged: usize,
    /// Entries a side of which only the cache could decide, with no fresh
    /// item bound to the bridge statement: `{argument_id, statement_id,
    /// term, reason}`.
    unchecked: Vec<Value>,
    warnings: Vec<Value>,
}

/// One bridged sense: label, Lean declaration (possibly empty) and the
/// declarations carrying a parameter tag of it.
type BridgedSense<'a> = (&'a str, &'a str, BTreeSet<&'a str>);

/// Lint 3: for each `sense_bridges` entry, whether one bound item of the
/// bridge statement names both senses. The bound items are the binders whose
/// head is the statement's declaration (the result type for `role:
/// conclusion`) in each fresh cache entry of the argument's results; each is
/// judged on its own. An item names a sense when it states the sense's
/// declaration (its `senses`: unfolding stops at sense constants, so a sense
/// reached only through another sense's definition is not stated, #1376 and
/// #2212), or when a `lean_parameters` tag of the sense sits on the
/// statement's declaration. A side a tag names needs no cache; a side only
/// the cache could decide, with no bound item described with `senses`, leaves
/// the entry unchecked. Declaration-level and occurrence-only: see the module
/// doc.
fn bridge_lint(
    corpus: &Corpus,
    described: &Described,
    results_of: &HashMap<&str, Vec<&str>>,
    label: &dyn Fn(&str) -> String,
) -> BridgeLint {
    let mut senses: HashMap<&str, BridgedSense> = HashMap::new();
    for (_, record) in corpus.records_by_id("disambiguations") {
        for sense in crate::senses::active_senses(&record.fields).filter_map(Value::as_object) {
            let tags = sense
                .get("lean_parameters")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .filter_map(Value::as_object)
                .map(|tag| text(tag, "declaration"))
                .collect();
            senses.insert(
                text(sense, "id"),
                (text(sense, "label"), text(sense, "lean_declaration"), tags),
            );
        }
    }
    let mut outcome = BridgeLint {
        judged: 0,
        sides_tagged: 0,
        unchecked: Vec::new(),
        warnings: Vec::new(),
    };
    for (argument_id, record) in corpus.records_by_id("arguments") {
        let argument = &record.fields;
        if crate::supersession::is_superseded(argument) {
            continue;
        }
        for bridge in argument
            .get("sense_bridges")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(Value::as_object)
        {
            let (term, statement_id) = (text(bridge, "term"), text(bridge, "statement_id"));
            let role = bridge
                .get("role")
                .and_then(Value::as_str)
                .unwrap_or("premise");
            let (from_id, to_id) = (text(bridge, "from"), text(bridge, "to"));
            // An unknown or retired sense is `truth check`'s finding.
            let (Some(from), Some(to)) = (senses.get(from_id), senses.get(to_id)) else {
                continue;
            };
            let declaration = corpus
                .get("statements", statement_id)
                .map(|statement| text(&statement.fields, "lean_declaration"))
                .unwrap_or_default();
            // The bound items of every fresh entry described for the current
            // tracked set; `described_without_senses` counts those the
            // exporter was not asked to give `senses` (an older cache).
            let mut bound: Vec<&Typed> = Vec::new();
            let mut described_without_senses = 0usize;
            let mut senses_outdated = 0usize;
            for result in results_of.get(argument_id).into_iter().flatten() {
                if described.tracking_outdated.contains(*result) {
                    continue;
                }
                let Some(items) = described.types.get(*result) else {
                    continue;
                };
                let candidates: Vec<&Typed> = if role == "conclusion" {
                    items.last().into_iter().collect()
                } else {
                    items[..items.len().saturating_sub(1)]
                        .iter()
                        .filter(|item| !declaration.is_empty() && item.head == declaration)
                        .collect()
                };
                for item in candidates {
                    if item.senses.is_some() {
                        bound.push(item);
                    } else if described.senses_outdated.contains(*result) {
                        senses_outdated += 1;
                    } else {
                        described_without_senses += 1;
                    }
                }
            }
            let tagged = |(_, _, tags): &BridgedSense| -> bool {
                !declaration.is_empty() && tags.contains(declaration)
            };
            let states = |item: &Typed, (_, sense_declaration, _): &BridgedSense| -> bool {
                !sense_declaration.is_empty()
                    && item
                        .senses
                        .as_ref()
                        .is_some_and(|stated| stated.contains(*sense_declaration))
            };
            let (from_tagged, to_tagged) = (tagged(from), tagged(to));
            // Per bound item, which sides it names (a tag names its side for
            // every item); the best item names the most sides.
            let best = bound
                .iter()
                .map(|item| {
                    let named = (
                        from_tagged || states(item, from),
                        to_tagged || states(item, to),
                    );
                    (
                        usize::from(named.0) + usize::from(named.1),
                        named,
                        Some(*item),
                    )
                })
                .max_by_key(|(count, _, _)| *count)
                .or_else(|| {
                    // No bound item: only tags can decide, and only when both
                    // sides are tagged.
                    (from_tagged && to_tagged).then_some((2, (true, true), None))
                });
            let Some((_, (from_named, to_named), item)) = best else {
                outcome.unchecked.push(json!({
                    "argument_id": argument_id,
                    "statement_id": statement_id,
                    "term": term,
                    "reason": if declaration.is_empty() && role != "conclusion" {
                        "the bridge statement has no Lean declaration"
                    } else if senses_outdated > 0 {
                        "`senses` cached for another active sense set; rerun `truth bind-check`"
                    } else if described_without_senses > 0 {
                        "cached without `senses`; rerun `truth bind-check`"
                    } else if role == "conclusion" {
                        "no fresh cache entry of the argument's results"
                    } else {
                        "no fresh cache entry binds the bridge statement"
                    },
                }));
                continue;
            };
            outcome.judged += 1;
            let stated = |sense: &BridgedSense| item.is_some_and(|item| states(item, sense));
            outcome.sides_tagged +=
                usize::from(from_tagged && !stated(from)) + usize::from(to_tagged && !stated(to));
            let missing = match (from_named, to_named) {
                (true, true) => continue,
                (false, true) => "from",
                (true, false) => "to",
                (false, false) => "both",
            };
            // Of the best item: the bridged senses it states, and those it
            // reaches only through the definition of another sense
            // (definitional inclusion, which bridges nothing).
            let reached_only_by_inclusion = |sense: &BridgedSense| {
                !stated(sense)
                    && item.is_some_and(|item| {
                        item.reaches
                            .as_ref()
                            .is_some_and(|reached| reached.contains(sense.1))
                    })
            };
            let side = |prefix: &str, id: &str, sense: &BridgedSense, tag: bool| {
                json!({
                    format!("{prefix}_sense_id"): id,
                    format!("{prefix}_label"): sense.0,
                    format!("{prefix}_declaration"): (!sense.1.is_empty()).then_some(sense.1),
                    format!("{prefix}_named_by_tag"): tag,
                    format!("{prefix}_stated"): stated(sense),
                    format!("{prefix}_reached_only_by_inclusion"): reached_only_by_inclusion(sense),
                })
            };
            let mut finding = json!({
                "argument_id": argument_id,
                "argument_label": text(argument, "label"),
                "term": term,
                "statement_id": statement_id,
                "statement_label": label(statement_id),
                "lean_declaration": declaration,
                "role": role,
                "missing": missing,
                "bound_items": bound.len(),
            });
            for part in [
                side("from", from_id, from, from_tagged),
                side("to", to_id, to, to_tagged),
            ] {
                if let (Some(finding), Value::Object(part)) = (finding.as_object_mut(), part) {
                    finding.extend(part);
                }
            }
            outcome.warnings.push(finding);
        }
    }
    outcome
}

/// The text form of [`report`]. IDs are left for the caller's alias
/// humanization.
pub fn format(report: &Value) -> String {
    let warnings = |key: &str| report[key].as_array().cloned().unwrap_or_default();
    let (tests, definitions, bridges) = (
        warnings("tests_missing_logical_premise"),
        warnings("definition_not_in_type"),
        warnings("bridge_sense_unnamed"),
    );
    let mut lines = vec![
        format!(
            "Type metadata lints ({}; advisory warnings, never a failure; elaborated types from \
             the bind-check cache)",
            if report["scope"] == "all" {
                "every record"
            } else {
                "findings new since the base"
            }
        ),
        format!(
            "whole-argument tests with a logical premise: {} judged, {} not certifying it, {} \
             subject result(s) unchecked",
            report["tests_judged"],
            tests.len(),
            report["tests_unchecked_subjects"]
        ),
        format!(
            "statement-definition links to defined constants: {} judged, {} not reached by the \
             type, {} unchecked (statement bound by no fresh cache entry); not judged: {} to a \
             primitive or unseen constant, {} covered by a parameter tag",
            report["definition_links_judged"],
            definitions.len(),
            report["definition_links_unchecked"],
            report["definition_links_primitive_or_unseen"],
            report["definition_links_parameter_tagged"],
        ),
        format!(
            "sense bridges (bridge-names-senses): {} judged, {} not naming both senses, {} \
             unchecked (bridge statement bound by no fresh cache entry); {} side(s) named only \
             by a parameter tag",
            report["bridges_judged"],
            bridges.len(),
            report["bridges_unchecked"]
                .as_array()
                .map(Vec::len)
                .unwrap_or_default(),
            report["bridge_sides_tagged"],
        ),
    ];
    if report["scope"] == "since_base" {
        lines.push(format!(
            "not repeated: {} test finding(s), {} definition-link finding(s) and {} bridge \
             finding(s) the base already had",
            report["tests_preexisting"],
            report["definition_links_preexisting"],
            report["bridges_preexisting"]
        ));
    }
    let passages = warnings("instantiation_sense_passages");
    if let Some(note) = report["instantiation_note"].as_str() {
        lines.push(format!("tagged-binder instantiations: unchecked: {note}"));
    } else {
        lines.push(format!(
            "tagged-binder instantiations: {} result(s) read, {} unchecked (stale, missing or \
             cached for other tags); {} filled with the tagged sense, {} variable fill(s) in one \
             sense, {} filler(s) of unknown sense, {} fill(s) of a pattern tag (unknown), {} \
             ambiguous tag(s); passages between senses: {} without a bridge, {} bridged \
             (direction listed below, not judged), {} in controls",
            report["instantiation_results_checked"],
            report["instantiation_results_unchecked"],
            report["instantiations_consistent"],
            report["instantiations_variable_one_sense"],
            report["instantiations_unknown_filler"],
            report["instantiations_pattern_tag"],
            report["instantiations_ambiguous_tag"],
            passages.len(),
            report["instantiation_passages_bridged"],
            report["instantiation_passages_controls"],
        ));
        let other_tags = report["instantiation_results_cached_for_other_tags"]
            .as_u64()
            .unwrap_or(0);
        if other_tags > 0 {
            lines.push(format!(
                "{other_tags} result(s) were cached for another set of tagged binders (a \
                 `lean_parameters` tag changed since; `bind-check --affected` does not select \
                 results for a tag change): run a full `truth bind-check` to read them{}",
                if report["instantiation_results_checked"] == json!(0) {
                    "; no instantiation is checked until then"
                } else {
                    ""
                }
            ));
        }
    }
    if report["scope"] == "since_base" {
        lines.push(format!(
            "not repeated: {} instantiation passage(s) the base already had",
            report["instantiation_passages_preexisting"]
        ));
    }
    if report["results_unchecked"].as_u64().unwrap_or(0) > 0 {
        lines.push(format!(
            "{} result(s) have no fresh cache entry; run `truth bind-check` (or `--affected \
             --base REV`) after `lake build` to check them",
            report["results_unchecked"]
        ));
    }
    if let Some(note) = report["cache_note"].as_str() {
        lines.push(format!("unchecked: {note}"));
    }
    if report["results_tracking_outdated"].as_u64().unwrap_or(0) > 0 {
        lines.push(format!(
            "{} fresh result(s) were described for an older set of tracked definitions and are \
             not read for definition links; rerun `truth bind-check` to refresh them",
            report["results_tracking_outdated"]
        ));
    }
    if report["results_senses_outdated"].as_u64().unwrap_or(0) > 0 {
        lines.push(format!(
            "{} fresh result(s) stated senses for an older set of active senses and are not \
             read for sense bridges; rerun `truth bind-check` to refresh them",
            report["results_senses_outdated"]
        ));
    }
    if !tests.is_empty() {
        lines.push(String::new());
        lines.push(
            "Warning: these `tests` relations target a whole argument that registers a logical \
             premise, but the subject's certificate type does not reach it. Test the exact \
             premises the model certifies, or include the logical premise in the certificate:"
                .into(),
        );
        for entry in &tests {
            lines.push(format!(
                "  relation {}: result {} tests argument {} without {} ({})",
                entry["relation_id"].as_str().unwrap_or_default(),
                entry["subject_result_id"].as_str().unwrap_or_default(),
                entry["argument_id"].as_str().unwrap_or_default(),
                entry["premise_statement_id"].as_str().unwrap_or_default(),
                entry["lean_declaration"].as_str().unwrap_or_default(),
            ));
        }
    }
    if !definitions.is_empty() {
        lines.push(String::new());
        lines.push(
            "Warning: these statements link a definition whose Lean declaration their bound \
             type does not reach. Link the definition the type actually uses, tag the \
             parameter that expresses the sense (`lean_parameters`), or bind the type to the \
             linked one. By definition:"
                .into(),
        );
        let mut grouped: BTreeMap<&str, Vec<&Value>> = BTreeMap::new();
        for entry in &definitions {
            grouped
                .entry(entry["definition_id"].as_str().unwrap_or_default())
                .or_default()
                .push(entry);
        }
        for (definition, entries) in grouped {
            let first = entries[0];
            lines.push(format!(
                "  {definition} ({}{}): {} statement(s)",
                first["definition_declaration"].as_str().unwrap_or_default(),
                first["sense_label"]
                    .as_str()
                    .map(|label| format!(", sense {label}"))
                    .unwrap_or_default(),
                entries.len(),
            ));
            for entry in entries.iter().take(GROUP_LIMIT) {
                let others: Vec<String> = entry["type_uses_other_senses"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .map(|other| {
                        other["sense_label"]
                            .as_str()
                            .or(other["lean_declaration"].as_str())
                            .unwrap_or_default()
                            .to_owned()
                    })
                    .collect();
                let note = if others.is_empty() {
                    String::new()
                } else {
                    format!(" (the type uses {})", others.join(", "))
                };
                lines.push(format!(
                    "    {}{note}",
                    entry["statement_id"].as_str().unwrap_or_default()
                ));
            }
            if entries.len() > GROUP_LIMIT {
                lines.push(format!(
                    "    … and {} more (--json lists all)",
                    entries.len() - GROUP_LIMIT
                ));
            }
        }
    }
    if !bridges.is_empty() {
        lines.push(String::new());
        lines.push(
            "Warning: these `sense_bridges` entries name a bridge statement no bound item of \
             which names both senses: it neither states a sense's Lean declaration (unfolding \
             stops at sense declarations, so a definitional inclusion does not count) nor \
             carries a `lean_parameters` tag of it. A bridge's type names both senses, or \
             (weaker form) cites a derivation of their relation from it alone \
             (docs/corpus-model.md, \"What a premise bridge must say\"). Per declaration and \
             occurrence only: a passing entry still needs review of direction and \
             non-triviality. By term:"
                .into(),
        );
        // term -> (statement, from, to, missing) -> arguments
        type Key<'a> = (&'a str, &'a str, &'a str, &'a str);
        let mut grouped: BTreeMap<&str, BTreeMap<Key, Vec<&Value>>> = BTreeMap::new();
        for entry in &bridges {
            let get = |key: &str| entry[key].as_str().unwrap_or_default();
            grouped
                .entry(get("term"))
                .or_default()
                .entry((
                    get("statement_id"),
                    get("from_label"),
                    get("to_label"),
                    get("missing"),
                ))
                .or_default()
                .push(entry);
        }
        for (term, entries) in grouped {
            let count: usize = entries.values().map(Vec::len).sum();
            lines.push(format!(
                "  {term}: {count} entr{}",
                if count == 1 { "y" } else { "ies" }
            ));
            for ((statement, from, to, _), arguments) in entries {
                let first = arguments[0];
                // Each side's state, as found for the first argument.
                let side = |prefix: &str, label: &str| -> String {
                    let flag = |key: &str| first[format!("{prefix}_{key}")] == true;
                    let state = if flag("stated") {
                        "stated"
                    } else if flag("named_by_tag") {
                        "named by a tag"
                    } else if flag("reached_only_by_inclusion") {
                        "not named (reached only through another sense's definition)"
                    } else if first[format!("{prefix}_declaration")].is_null() {
                        "not named (no Lean declaration: only a tag can name it)"
                    } else {
                        "not named"
                    };
                    format!("{label} {state}")
                };
                lines.push(format!(
                    "    {from} -> {to} via {statement} ({}, {}): {}; {}; {} argument(s)",
                    first["role"].as_str().unwrap_or_default(),
                    first["lean_declaration"].as_str().unwrap_or_default(),
                    side("from", from),
                    side("to", to),
                    arguments.len(),
                ));
                for entry in arguments.iter().take(GROUP_LIMIT) {
                    lines.push(format!(
                        "      {}",
                        entry["argument_id"].as_str().unwrap_or_default()
                    ));
                }
                if arguments.len() > GROUP_LIMIT {
                    lines.push(format!(
                        "      … and {} more (--json lists all)",
                        arguments.len() - GROUP_LIMIT
                    ));
                }
            }
        }
    }
    format_passages(&passages, &mut lines);
    format_bridged(&warnings("instantiation_bridged_passages"), &mut lines);
    lines.join("\n")
}

/// The passage warnings of [`format`], grouped by term and sense pair.
fn format_passages(passages: &[Value], lines: &mut Vec<String>) {
    if passages.is_empty() {
        return;
    }
    lines.push(String::new());
    lines.push(
        "Warning: a tagged binder (`lean_parameters`) is instantiated with another sense of the \
         same term, or one variable fills binders of two senses: the argument passes between \
         the senses and should declare a bridge (`sense_bridges`). Where one variable fills both, \
         the two tags may instead be wrong or the two senses coincide; check the tags first. \
         Direction is not judged. By sense pair:"
            .into(),
    );
    let field = |entry: &Value, key: &str| entry[key].as_str().unwrap_or_default().to_owned();
    let mut grouped: BTreeMap<(String, String, String, String), Vec<&Value>> = BTreeMap::new();
    for entry in passages {
        grouped
            .entry((
                field(entry, "kind"),
                field(entry, "term"),
                field(entry, "binder_sense_label"),
                field(entry, "other_sense_label"),
            ))
            .or_default()
            .push(entry);
    }
    for ((kind, _, binder, other), entries) in grouped {
        let first = entries[0];
        let how = if kind == "variable_across_senses" {
            format!("one variable fills {binder} and {other} binders")
        } else {
            format!("{binder} binder filled with {other}")
        };
        let allowlisted = entries
            .iter()
            .filter(|entry| entry["allowlisted"] == json!(true))
            .count();
        lines.push(format!(
            "  {how}: {} result(s), {allowlisted} of their arguments allowlisted for {}",
            entries.len(),
            field(first, "term"),
        ));
        let mut sites: BTreeSet<String> = BTreeSet::new();
        for entry in &entries {
            for site in entry["sites"].as_array().into_iter().flatten() {
                sites.insert(format!(
                    "{} in {} by {}",
                    field(site, "parameter"),
                    field(site, "declaration"),
                    field(site, "filler"),
                ));
            }
        }
        for site in &sites {
            lines.push(format!("    at {site}"));
        }
        let bridges: Vec<String> = first["known_bridges"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|bridge| {
                format!(
                    "{} ({} -> {}, declared by {} argument(s))",
                    field(bridge, "statement_id"),
                    field(bridge, "from_sense_label"),
                    field(bridge, "to_sense_label"),
                    bridge["arguments"],
                )
            })
            .collect();
        lines.push(if bridges.is_empty() {
            "    known bridges for the pair: none".into()
        } else {
            format!("    known bridges for the pair: {}", bridges.join("; "))
        });
        for entry in entries.iter().take(GROUP_LIMIT * 4) {
            lines.push(format!(
                "    result {} (argument {}{})",
                field(entry, "result_id"),
                field(entry, "argument_id"),
                if entry["allowlisted"] == json!(true) {
                    ", allowlisted"
                } else {
                    ""
                },
            ));
        }
        if entries.len() > GROUP_LIMIT * 4 {
            lines.push(format!(
                "    … and {} more (--json lists all)",
                entries.len() - GROUP_LIMIT * 4
            ));
        }
    }
}

/// The bridged passages of [`format`], each with the direction its argument
/// declares. Coverage is unordered in this report-only slice; a gate would
/// need the polarity of the tagged binder in its declaration and a matching
/// direction.
fn format_bridged(bridged: &[Value], lines: &mut Vec<String>) {
    if bridged.is_empty() {
        return;
    }
    lines.push(String::new());
    lines.push(
        "Bridged passages (covered by a declared bridge in either direction; check that the \
         declared direction is the one the passage needs):"
            .into(),
    );
    let field = |entry: &Value, key: &str| entry[key].as_str().unwrap_or_default().to_owned();
    for entry in bridged {
        let sites: BTreeSet<String> = entry["sites"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|site| {
                format!(
                    "{} {} in {} by {}",
                    field(site, "role"),
                    field(site, "parameter"),
                    field(site, "declaration"),
                    field(site, "filler"),
                )
            })
            .collect();
        let declared: Vec<String> = entry["declared_bridges"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|bridge| {
                format!(
                    "{} {} -> {} ({})",
                    field(bridge, "statement_id"),
                    field(bridge, "from_sense_label"),
                    field(bridge, "to_sense_label"),
                    field(bridge, "role"),
                )
            })
            .collect();
        lines.push(format!(
            "  result {} (argument {}): {} / {} at {}; declared {}",
            field(entry, "result_id"),
            field(entry, "argument_id"),
            field(entry, "binder_sense_label"),
            field(entry, "other_sense_label"),
            sites.into_iter().collect::<Vec<_>>().join("; "),
            declared.join("; "),
        ));
    }
}

/// Statements listed per definition in the text report.
const GROUP_LIMIT: usize = 5;

#[cfg(test)]
mod tests {
    use super::*;
    use std::{fs, path::PathBuf};

    struct Checkout(PathBuf);

    impl Checkout {
        fn new(name: &str) -> Self {
            use std::sync::atomic::{AtomicU32, Ordering};
            static NEXT: AtomicU32 = AtomicU32::new(0);
            let path = std::env::temp_dir().join(format!(
                "truth-type-lints-{name}-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            let _ = fs::remove_dir_all(&path);
            fs::create_dir_all(path.join("corpus")).unwrap();
            Self(path)
        }

        fn write(&self, kind: &str, mut record: Value) {
            // The structural loader's required fields, where a test omits them.
            let required: &[(&str, Value)] = match kind {
                "statements" => &[("paraphrase", json!("p"))],
                "arguments" => &[("meaning", json!("m")), ("inference_ids", json!(["I"]))],
                "results" => &[
                    ("challenge_module", json!("c")),
                    ("comparator_config", json!("f")),
                    ("status", json!("solution-present")),
                ],
                "definitions" => &[
                    ("term", json!("t")),
                    ("definition", json!("d")),
                    ("basis", json!("stipulative")),
                ],
                "disambiguations" => &[("term", json!("t")), ("resolution", json!("r"))],
                _ => &[],
            };
            for (key, value) in required {
                if record.get(*key).is_none() {
                    record[*key] = value.clone();
                }
            }
            let directory = self.0.join("corpus").join(kind);
            fs::create_dir_all(&directory).unwrap();
            let id = record["id"].as_str().unwrap().to_owned();
            fs::write(directory.join(format!("{id}.json")), record.to_string()).unwrap();
        }
    }

    impl Drop for Checkout {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn item(head: &str, reaches: &[&str]) -> Value {
        json!({"head": head, "prop": true, "type": head, "reaches": reaches})
    }

    /// EM is the logical premise of ARG (with P). CTRL-OK's certificate
    /// reaches EM, CTRL-BAD's does not. Statement S (declaration `T.S`)
    /// links DEF-DE-RE (`T.deRe`, sense DE_RE of DISAMB) and DEF-POT (`T.pot`);
    /// its bound type reaches `T.deDicto`, the other sense, and not `T.pot`.
    fn fixture() -> Checkout {
        let checkout = Checkout::new("fixture");
        checkout.write(
            "statements",
            json!({"id": "EM", "label": "Excluded middle",
                   "lean_declaration": "TruthCore.Logic.ExcludedMiddle"}),
        );
        checkout.write("statements", json!({"id": "P", "lean_declaration": "T.P"}));
        checkout.write("statements", json!({"id": "C", "lean_declaration": "T.C"}));
        checkout.write(
            "statements",
            json!({"id": "S", "label": "S holds", "lean_declaration": "T.S",
                   "definition_ids": ["DEF-DE-RE", "DEF-POT", "DEF-USED", "DEF-FIELD",
                                      "DEF-TAGGED"]}),
        );
        checkout.write(
            "arguments",
            json!({"id": "ARG", "premise_statement_ids": ["EM", "P"],
                   "conclusion_statement_id": "C"}),
        );
        for id in ["CTRL-OK", "CTRL-BAD", "USE-S"] {
            checkout.write(
                "results",
                json!({"id": id, "argument_id": format!("{id}-ARG"), "theorem": id,
                       "solution_module": "M"}),
            );
        }
        for (id, subject) in [("REL-OK", "CTRL-OK"), ("REL-BAD", "CTRL-BAD")] {
            checkout.write(
                "relations",
                json!({"id": id, "subject_kind": "result", "subject_id": subject,
                       "predicate": "tests", "object_kind": "argument", "object_id": "ARG"}),
            );
        }
        for (id, declaration) in [
            ("DEF-DE-RE", "T.deRe"),
            ("DEF-DE-DICTO", "T.deDicto"),
            ("DEF-POT", "T.pot"),
            ("DEF-USED", "T.used"),
            ("DEF-FIELD", "T.Frame.field"),
            ("DEF-TAGGED", "T.tagged"),
        ] {
            checkout.write(
                "definitions",
                json!({"id": id, "label": id, "lean_declaration": declaration}),
            );
        }
        checkout.write(
            "disambiguations",
            json!({"id": "DISAMB", "senses": [
                {"id": "s1", "label": "DE_RE_1", "lean_declaration": "T.deRe"},
                {"id": "s2", "label": "DE_DICTO_1", "lean_declaration": "T.deDicto"}]}),
        );
        // A parameter of T.S is tagged as expressing the sense of DEF-TAGGED.
        checkout.write(
            "disambiguations",
            json!({"id": "DISAMB-TAG", "senses": [
                {"id": "t1", "label": "TAGGED_1", "definition_id": "DEF-TAGGED",
                 "lean_parameters": [{"declaration": "T.S", "parameter": "Tagged"}]}]}),
        );
        checkout
    }

    const KINDS: &[(&str, &str)] = &[
        ("T.deRe", "definition"),
        ("T.deDicto", "definition"),
        ("T.pot", "definition"),
        ("T.used", "definition"),
        ("T.tagged", "definition"),
        ("T.Frame.field", "projection"),
    ];

    fn described() -> Described {
        Described::from_descriptions(
            &BTreeMap::from([
                (
                    "CTRL-OK".to_owned(),
                    json!({"binders": [], "result": item("T.Cert", &["TruthCore.Logic.ExcludedMiddle"])}),
                ),
                (
                    "CTRL-BAD".to_owned(),
                    json!({"binders": [item("T.P", &[])], "result": item("T.Model", &[])}),
                ),
                (
                    "USE-S".to_owned(),
                    json!({"binders": [item("T.S", &["T.deDicto", "T.used"])],
                       "result": item("T.C", &[])}),
                ),
            ]),
            KINDS,
        )
    }

    #[test]
    fn flags_uncertified_logical_premises_and_unreached_definitions() {
        let checkout = fixture();
        let corpus = Corpus::load(&checkout.0).unwrap();
        let report = report(&corpus, &described(), &Scope::All);
        let tests = report["tests_missing_logical_premise"].as_array().unwrap();
        assert_eq!(tests.len(), 1, "{report}");
        assert_eq!(tests[0]["relation_id"], "REL-BAD");
        assert_eq!(tests[0]["premise_statement_id"], "EM");
        assert_eq!(report["tests_judged"], 2);

        let definitions = report["definition_not_in_type"].as_array().unwrap();
        let flagged: Vec<&str> = definitions
            .iter()
            .map(|entry| entry["definition_id"].as_str().unwrap())
            .collect();
        assert_eq!(flagged, ["DEF-DE-RE", "DEF-POT"]);
        assert_eq!(
            definitions[0]["type_uses_other_senses"],
            json!([{"lean_declaration": "T.deDicto", "sense_label": "DE_DICTO_1"}])
        );
        assert_eq!(definitions[1]["type_uses_other_senses"], json!([]));
        assert_eq!(report["definition_links_judged"], 3);
        // The structure field is a primitive; the tagged parameter carries its sense.
        assert_eq!(report["definition_links_primitive_or_unseen"], 1);
        assert_eq!(report["definition_links_parameter_tagged"], 1);
        let text = format(&report);
        assert!(text.contains("relation REL-BAD: result CTRL-BAD tests argument ARG without EM"));
        assert!(
            text.contains(
                "  DEF-DE-RE (T.deRe, sense DE_RE_1): 1 statement(s)\n    S (the type uses DE_DICTO_1)"
            ),
            "{text}"
        );
        assert!(
            text.ends_with("  DEF-POT (T.pot): 1 statement(s)\n    S"),
            "{text}"
        );
    }

    #[test]
    fn unchecked_and_since_base_scopes() {
        let checkout = fixture();
        let corpus = Corpus::load(&checkout.0).unwrap();
        // No description at all: nothing is guessed.
        let empty = Described::from_descriptions(&BTreeMap::new(), KINDS);
        let report = report(&corpus, &empty, &Scope::All);
        assert_eq!(report["tests_missing_logical_premise"], json!([]));
        assert_eq!(report["tests_unchecked_subjects"], 2);
        assert_eq!(report["definition_not_in_type"], json!([]));
        assert_eq!(report["definition_links_unchecked"], 3);
        // A tested argument that gained its logical premise since the base:
        // the finding is new, although the relations did not change.
        let base = fixture();
        base.write(
            "arguments",
            json!({"id": "ARG", "premise_statement_ids": ["P"], "conclusion_statement_id": "C"}),
        );
        let base_corpus = Corpus::load(&base.0).unwrap();
        let gained = report_since(&corpus, &base_corpus);
        assert_eq!(gained["tests_judged"], 2);
        assert_eq!(flagged_tests(&gained), ["REL-BAD"]);
        assert_eq!(gained["tests_preexisting"], 0);
        // Its definition-link findings already existed at base.
        assert_eq!(gained["definition_not_in_type"], json!([]));
        assert_eq!(gained["definition_links_preexisting"], 2);
        // Entries described for an older tracked set are not read for
        // definition links (S is bound only by USE-S).
        let outdated = super::report(&corpus, &described().outdate(&["USE-S"]), &Scope::All);
        assert_eq!(outdated["definition_not_in_type"], json!([]));
        assert_eq!(outdated["definition_links_unchecked"], 3);
        assert_eq!(
            outdated["tests_missing_logical_premise"]
                .as_array()
                .unwrap()
                .len(),
            1
        );
    }

    #[test]
    fn an_unreadable_cache_leaves_everything_unchecked() {
        let checkout = fixture();
        fs::create_dir_all(checkout.0.join(".cache")).unwrap();
        fs::write(checkout.0.join(bind_types::CACHE), "not json").unwrap();
        let corpus = Corpus::load(&checkout.0).unwrap();
        let described = Described::load(&checkout.0, &corpus);
        assert!(described.note.is_some());
        let report = report(&corpus, &described, &Scope::All);
        assert_eq!(report["results_unchecked"], 3);
        assert_eq!(report["tests_missing_logical_premise"], json!([]));
        assert!(format(&report).contains("unchecked: the elaborated-type cache is unreadable"));
    }

    fn report_since(corpus: &Corpus, base: &Corpus) -> Value {
        since(corpus, &described(), base, Some(&[]))
    }

    fn since(
        corpus: &Corpus,
        described: &Described,
        base: &Corpus,
        affected: Option<&[&str]>,
    ) -> Value {
        report(
            corpus,
            described,
            &Scope::Since {
                base,
                affected_results: affected
                    .map(|ids| ids.iter().map(|id| (*id).to_owned()).collect()),
            },
        )
    }

    fn flagged_tests(report: &Value) -> Vec<String> {
        report["tests_missing_logical_premise"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| entry["relation_id"].as_str().unwrap().to_owned())
            .collect()
    }

    fn flagged_links(report: &Value) -> Vec<String> {
        report["definition_not_in_type"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| entry["definition_id"].as_str().unwrap().to_owned())
            .collect()
    }

    /// Findings the base already had are not repeated; the text says how many.
    #[test]
    fn a_preexisting_finding_is_not_reported() {
        let checkout = fixture();
        let corpus = Corpus::load(&checkout.0).unwrap();
        let same = report_since(&corpus, &corpus);
        assert_eq!(same["tests_missing_logical_premise"], json!([]));
        assert_eq!(same["definition_not_in_type"], json!([]));
        assert_eq!(same["tests_preexisting"], 1);
        assert_eq!(same["definition_links_preexisting"], 2);
        // The counts stay corpus-wide.
        assert_eq!(same["tests_judged"], 2);
        let text = format(&same);
        assert!(text.contains("findings new since the base"), "{text}");
        assert!(
            text.contains(
                "not repeated: 1 test finding(s), 2 definition-link finding(s) and 0 bridge"
            ),
            "{text}"
        );
        // A label change alone does not make a finding new.
        let base = fixture();
        base.write(
            "statements",
            json!({"id": "S", "label": "S was called this",
                   "lean_declaration": "T.S",
                   "definition_ids": ["DEF-DE-RE", "DEF-POT", "DEF-USED", "DEF-FIELD",
                                      "DEF-TAGGED"]}),
        );
        let relabeled = report_since(&corpus, &Corpus::load(&base.0).unwrap());
        assert_eq!(relabeled["definition_not_in_type"], json!([]));
    }

    /// #2167 review: a relation newly designated `tests` (same endpoints),
    /// and a premise of the tested argument rebound to a logical premise,
    /// yield new findings although nothing else changed.
    #[test]
    fn a_new_tests_designation_or_rebound_premise_is_reported() {
        let checkout = fixture();
        let corpus = Corpus::load(&checkout.0).unwrap();
        let relation = fixture();
        relation.write(
            "relations",
            json!({"id": "REL-BAD", "subject_kind": "result", "subject_id": "CTRL-BAD",
                   "predicate": "supports", "object_kind": "argument", "object_id": "ARG"}),
        );
        let redesignated = report_since(&corpus, &Corpus::load(&relation.0).unwrap());
        assert_eq!(flagged_tests(&redesignated), ["REL-BAD"], "{redesignated}");
        let statement = fixture();
        statement.write(
            "statements",
            json!({"id": "EM", "lean_declaration": "T.EM"}),
        );
        let rebound = report_since(&corpus, &Corpus::load(&statement.0).unwrap());
        assert_eq!(flagged_tests(&rebound), ["REL-BAD"], "{rebound}");
    }

    /// #2167 review: a test whose subject's certificate changed yields a new
    /// finding although the relation and the tested argument did not change.
    #[test]
    fn a_changed_subject_certificate_is_reported() {
        let checkout = fixture();
        let corpus = Corpus::load(&checkout.0).unwrap();
        // CTRL-OK's refreshed certificate no longer reaches EM.
        let refreshed = Described::from_descriptions(
            &BTreeMap::from([
                (
                    "CTRL-OK".to_owned(),
                    json!({"binders": [item("T.P", &[])], "result": item("T.Cert", &[])}),
                ),
                (
                    "CTRL-BAD".to_owned(),
                    json!({"binders": [item("T.P", &[])], "result": item("T.Model", &[])}),
                ),
            ]),
            KINDS,
        );
        // Unaffected and unchanged: head's cache stands for the base too.
        let unchanged = since(&corpus, &refreshed, &corpus, Some(&[]));
        assert_eq!(flagged_tests(&unchanged), Vec::<String>::new());
        // Its Lean inputs changed (bind-check's affected selection): the new
        // defect is reported, the pre-existing one is not.
        let affected = since(&corpus, &refreshed, &corpus, Some(&["CTRL-OK"]));
        assert_eq!(flagged_tests(&affected), ["REL-OK"], "{affected}");
        assert_eq!(affected["tests_preexisting"], 1);
        // A change that selects every result reports every finding.
        let full = since(&corpus, &refreshed, &corpus, None);
        assert_eq!(flagged_tests(&full), ["REL-BAD", "REL-OK"]);
        // Its result record changed (here its theorem), even if the
        // selection missed it: reported as well.
        let base = fixture();
        base.write(
            "results",
            json!({"id": "CTRL-OK", "argument_id": "CTRL-OK-ARG", "theorem": "old",
                   "solution_module": "M"}),
        );
        let record = since(
            &corpus,
            &refreshed,
            &Corpus::load(&base.0).unwrap(),
            Some(&[]),
        );
        assert_eq!(flagged_tests(&record), ["REL-OK"]);
    }

    /// #2167 review: a definition-link finding is new when the linked
    /// definition's declaration changed, or when the statement's Lean
    /// definition stopped using the linked constant (its binding results'
    /// certificates changed), although the statement record did not change.
    #[test]
    fn a_changed_definition_link_input_is_reported() {
        let checkout = fixture();
        let corpus = Corpus::load(&checkout.0).unwrap();
        // DEF-USED pointed at T.deDicto, which S's type reaches; now at T.used.
        // Head's T.S reaches T.deDicto only, so the link is now unreached.
        let head_types = Described::from_descriptions(
            &BTreeMap::from([(
                "USE-S".to_owned(),
                json!({"binders": [item("T.S", &["T.deDicto"])], "result": item("T.C", &[])}),
            )]),
            KINDS,
        );
        let base = fixture();
        base.write(
            "definitions",
            json!({"id": "DEF-USED", "label": "DEF-USED", "lean_declaration": "T.deDicto"}),
        );
        let redefined = since(
            &corpus,
            &head_types,
            &Corpus::load(&base.0).unwrap(),
            Some(&[]),
        );
        assert_eq!(flagged_links(&redefined), ["DEF-USED"], "{redefined}");
        // T.S stopped using T.used: USE-S (which imports T.S's module) is
        // affected, so its old findings are unknown at base and its new one
        // is reported; the pre-existing ones on S are reported again rather
        // than missed.
        let stopped = since(&corpus, &head_types, &corpus, Some(&["USE-S"]));
        assert_eq!(
            flagged_links(&stopped),
            ["DEF-DE-RE", "DEF-POT", "DEF-USED"],
            "{stopped}"
        );
        // Without that change, the same types at base and head add nothing.
        let unchanged = since(&corpus, &head_types, &corpus, Some(&[]));
        assert_eq!(flagged_links(&unchanged), Vec::<String>::new());
    }

    const READING: &str = "TruthCore.Q.Reading";
    const MAXIMAL: &str = "TruthCore.Q.Maximal";
    const IS_GOD: &str = "TruthCore.Sig.IsGod";
    const PATTERNED: &str = "TruthCore.Q.Patterned";

    /// The fixture plus a term GOD: GOD_2 (`g2`) tags `God` in READING,
    /// GOD_4 (`g4`, declaration IS_GOD) tags `IsGod` in MAXIMAL. One
    /// argument per result; BRIDGED declares the GOD_4 -> GOD_2 bridge B.
    fn god_fixture() -> Checkout {
        let checkout = fixture();
        // The base fixture's tag names no TruthCore declaration, which the
        // tag reader rejects; these tests need readable tags.
        checkout.write(
            "disambiguations",
            json!({"id": "DISAMB-TAG", "senses": [
                {"id": "t1", "label": "TAGGED_1", "definition_id": "DEF-TAGGED"}]}),
        );
        checkout.write(
            "disambiguations",
            json!({"id": "DISAMB-GOD", "term_label": "GOD", "senses": [
                {"id": "g2", "label": "GOD_2", "lean_declaration": "TruthCore.Q.GodNames",
                 "lean_parameters": [{"declaration": READING, "parameter": "God"},
                                     {"declaration": PATTERNED, "parameter": "God",
                                      "arguments": ["_", "esse"]}]},
                {"id": "g4", "label": "GOD_4", "lean_declaration": IS_GOD,
                 "lean_parameters": [{"declaration": MAXIMAL, "parameter": "IsGod"},
                                     {"declaration": "TruthCore.Q.Frame", "parameter": "god"}]}]}),
        );
        checkout.write(
            "statements",
            json!({"id": "B", "label": "Classical God is Summa God",
                   "lean_declaration": "TruthCore.Q.Bridge"}),
        );
        for id in [
            "SAME", "OTHER", "UNTAGGED", "VAR", "BRIDGED", "UNKNOWN", "FIELD", "APPLIED", "PATTERN",
        ] {
            let mut argument = json!({"id": format!("ARG-{id}"), "label": format!("arg {id}"),
                                      "premise_statement_ids": ["P", "B"],
                                      "conclusion_statement_id": "C"});
            if id == "BRIDGED" {
                argument["sense_bridges"] =
                    json!([{"term": "GOD", "from": "g4", "to": "g2", "statement_id": "B"}]);
            }
            checkout.write("arguments", argument);
            checkout.write(
                "results",
                json!({"id": format!("R-{id}"), "argument_id": format!("ARG-{id}"),
                       "theorem": format!("thm{id}"), "solution_module": "M"}),
            );
        }
        checkout
    }

    fn filled(declaration: &str, parameter: &str, filler: Value) -> Value {
        json!({"declaration": declaration, "parameter": parameter, "filler": filler})
    }

    /// A description whose one hypothesis `h` (after a parameter `God`) has
    /// the instantiations `hypothesis` and whose result has `result`.
    fn instantiating(theorem: &str, hypothesis: Vec<Value>, result: Vec<Value>) -> Value {
        json!({"theorem": theorem,
               "binders": [
                   {"name": "God", "prop": false, "head": null, "type": "B → Prop",
                    "reaches": [], "instantiations": []},
                   {"name": "h", "prop": true, "head": "T.P", "type": "T.P",
                    "reaches": [], "instantiations": hypothesis}],
               "result": {"head": "T.C", "prop": true, "type": "T.C", "reaches": [],
                          "instantiations": result}})
    }

    fn god_described() -> Described {
        let constant = |name: &str| json!({"constant": name});
        let variable = json!({"variable": 0, "name": "God", "applied": 0});
        Described::from_descriptions(
            &BTreeMap::from([
                // GOD_4 binder filled with the GOD_4 constant (through an alias).
                (
                    "R-SAME".to_owned(),
                    instantiating(
                        "thmSAME",
                        vec![filled(
                            MAXIMAL,
                            "IsGod",
                            json!({"constant": "TruthCore.Sig.IsGodAlias", "alias_of": IS_GOD}),
                        )],
                        vec![],
                    ),
                ),
                // GOD_2 binder filled with the GOD_4 constant.
                (
                    "R-OTHER".to_owned(),
                    instantiating(
                        "thmOTHER",
                        vec![filled(READING, "God", constant(IS_GOD))],
                        vec![],
                    ),
                ),
                // An untagged binder: skipped whatever fills it.
                (
                    "R-UNTAGGED".to_owned(),
                    instantiating(
                        "thmUNTAGGED",
                        vec![filled(READING, "Other", constant(IS_GOD))],
                        vec![],
                    ),
                ),
                // One variable fills the GOD_2 and the GOD_4 binder.
                (
                    "R-VAR".to_owned(),
                    instantiating(
                        "thmVAR",
                        vec![filled(READING, "God", variable.clone())],
                        vec![filled(MAXIMAL, "IsGod", variable)],
                    ),
                ),
                // The R-OTHER passage, bridged.
                (
                    "R-BRIDGED".to_owned(),
                    instantiating(
                        "thmBRIDGED",
                        vec![filled(READING, "God", constant(IS_GOD))],
                        vec![],
                    ),
                ),
                // A projection of a structure field tagged GOD_4 fills the GOD_2 binder.
                (
                    "R-FIELD".to_owned(),
                    instantiating(
                        "thmFIELD",
                        vec![filled(
                            READING,
                            "God",
                            json!({"constant": "TruthCore.Q.Frame.god",
                                   "projection_of": "TruthCore.Q.Frame", "field": "god",
                                   "extra_arguments": 0}),
                        )],
                        // The same field applied beyond the structure: unknown.
                        vec![filled(
                            READING,
                            "God",
                            json!({"constant": "TruthCore.Q.Frame.god",
                                   "projection_of": "TruthCore.Q.Frame", "field": "god",
                                   "extra_arguments": 1}),
                        )],
                    ),
                ),
                // The variable applied (`God esse`) is another predicate: the
                // GOD_2 fill is unknown, so no passage with the GOD_4 fill.
                (
                    "R-APPLIED".to_owned(),
                    instantiating(
                        "thmAPPLIED",
                        vec![filled(
                            READING,
                            "God",
                            json!({"variable": 0, "name": "God", "applied": 1}),
                        )],
                        vec![filled(
                            MAXIMAL,
                            "IsGod",
                            json!({"variable": 0, "name": "God", "applied": 0}),
                        )],
                    ),
                ),
                // A binder whose GOD tag has an `arguments` pattern: unknown.
                (
                    "R-PATTERN".to_owned(),
                    instantiating(
                        "thmPATTERN",
                        vec![filled(PATTERNED, "God", constant(IS_GOD))],
                        vec![],
                    ),
                ),
                // A compound filler: unknown, no finding.
                (
                    "R-UNKNOWN".to_owned(),
                    instantiating(
                        "thmUNKNOWN",
                        vec![filled(READING, "God", json!({"other": true}))],
                        vec![],
                    ),
                ),
            ]),
            KINDS,
        )
        .allowlist(&[("ARG-OTHER", "GOD")])
    }

    fn passages(report: &Value) -> Vec<(String, String)> {
        report["instantiation_sense_passages"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| {
                (
                    entry["result_id"].as_str().unwrap().to_owned(),
                    entry["kind"].as_str().unwrap().to_owned(),
                )
            })
            .collect()
    }

    /// #2239 (d): a tagged binder filled with its own sense passes; with
    /// another sense's constant, or through a variable shared with a binder
    /// of another sense, it is a passage needing a bridge; an untagged
    /// binder and an unknown filler are skipped; a declared bridge covers it.
    #[test]
    fn tagged_binder_instantiations() {
        let checkout = god_fixture();
        let corpus = Corpus::load(&checkout.0).unwrap();
        let report = report(&corpus, &god_described(), &Scope::All);
        assert_eq!(
            passages(&report),
            [
                ("R-FIELD".to_owned(), "filled_with_other_sense".to_owned()),
                ("R-OTHER".to_owned(), "filled_with_other_sense".to_owned()),
                ("R-VAR".to_owned(), "variable_across_senses".to_owned()),
            ],
            "{report}"
        );
        assert_eq!(report["instantiations_consistent"], 1);
        // R-UNKNOWN's compound filler, R-FIELD's applied projection, R-APPLIED's applied variable.
        assert_eq!(report["instantiations_unknown_filler"], 3);
        assert_eq!(report["instantiations_pattern_tag"], 1);
        // R-APPLIED's unapplied GOD_4 fill stands alone.
        assert_eq!(report["instantiations_variable_one_sense"], 1);
        assert_eq!(report["instantiation_passages_bridged"], 1);
        assert_eq!(report["instantiation_results_checked"], 9);
        // The bridged passage is listed with the direction its argument declares.
        assert_eq!(
            report["instantiation_bridged_passages"][0]["declared_bridges"],
            json!([{"statement_id": "B", "from_sense_label": "GOD_4",
                    "to_sense_label": "GOD_2", "role": "premise"}])
        );
        assert_eq!(
            report["instantiation_bridged_passages"][0]["sites"][0]["role"],
            "binder"
        );
        let other = &report["instantiation_sense_passages"][1];
        assert_eq!(other["binder_sense_label"], "GOD_2");
        assert_eq!(other["other_sense_label"], "GOD_4");
        assert_eq!(other["allowlisted"], true);
        assert_eq!(
            other["known_bridges"],
            json!([{"statement_id": "B", "statement_label": "Classical God is Summa God",
                    "from_sense_label": "GOD_4", "to_sense_label": "GOD_2", "arguments": 1}])
        );
        let variable = &report["instantiation_sense_passages"][2];
        assert_eq!(variable["allowlisted"], false);
        assert_eq!(variable["sites"].as_array().unwrap().len(), 2);
        let text = format(&report);
        assert!(
            text.contains("  GOD_2 binder filled with GOD_4: 2 result(s), 1 of their arguments allowlisted for GOD\n    at God in TruthCore.Q.Reading by TruthCore.Q.Frame.god\n    at God in TruthCore.Q.Reading by TruthCore.Sig.IsGod\n    known bridges for the pair: B (GOD_4 -> GOD_2, declared by 1 argument(s))\n    result R-FIELD (argument ARG-FIELD)\n    result R-OTHER (argument ARG-OTHER, allowlisted)"),
            "{text}"
        );
        assert!(
            text.contains("one variable fills GOD_2 and GOD_4 binders: 1 result(s)"),
            "{text}"
        );
        assert!(text.contains("the two senses coincide"), "{text}");
        assert!(
            text.contains(
                "  result R-BRIDGED (argument ARG-BRIDGED): GOD_2 / GOD_4 at binder God in \
                 TruthCore.Q.Reading by TruthCore.Sig.IsGod; declared B GOD_4 -> GOD_2 (premise)"
            ),
            "{text}"
        );
        // A superseded argument's results are history (#2342): left out.
        checkout.write(
            "arguments",
            json!({"id": "ARG-OTHER", "label": "arg OTHER",
                   "premise_statement_ids": ["P", "B"], "conclusion_statement_id": "C",
                   "superseded": {"by": "ARG-SAME", "reason": "r", "reference": "#2350"}}),
        );
        let superseded = super::report(
            &Corpus::load(&checkout.0).unwrap(),
            &god_described(),
            &Scope::All,
        );
        assert_eq!(
            passages(&superseded),
            [
                ("R-FIELD".to_owned(), "filled_with_other_sense".to_owned()),
                ("R-VAR".to_owned(), "variable_across_senses".to_owned()),
            ]
        );
        assert_eq!(superseded["instantiation_results_checked"], 8);
        assert_eq!(superseded["instantiation_results_superseded"], 1);
        // Unchanged since the base: not repeated.
        let same = since(&corpus, &god_described(), &corpus, Some(&[]));
        assert_eq!(same["instantiation_sense_passages"], json!([]));
        assert_eq!(same["instantiation_passages_preexisting"], 3);
        // The bridge removed from BRIDGED since the base: a new passage.
        let base = god_fixture();
        let mut bridged = corpus
            .get("arguments", "ARG-BRIDGED")
            .unwrap()
            .fields
            .clone();
        bridged.remove("sense_bridges");
        let head = god_fixture();
        head.write("arguments", Value::Object(bridged));
        let removed = since(
            &Corpus::load(&head.0).unwrap(),
            &god_described(),
            &Corpus::load(&base.0).unwrap(),
            Some(&[]),
        );
        assert_eq!(
            passages(&removed),
            [("R-BRIDGED".to_owned(), "filled_with_other_sense".to_owned())]
        );
    }

    /// #2239 (d): instantiations are read only from a fresh cache entry
    /// written for the current tags; anything else is unchecked, never a pass.
    #[test]
    fn stale_instantiations_are_unchecked() {
        let checkout = god_fixture();
        let corpus = Corpus::load(&checkout.0).unwrap();
        let tags = ParameterTags::from_corpus(&corpus).unwrap();
        let echo = json!({"tagged_parameters": tags
            .binders()
            .into_iter()
            .map(|(declaration, parameter)| json!([declaration, parameter]))
            .collect::<Vec<_>>()});
        let description = instantiating(
            "thmOTHER",
            vec![filled(READING, "God", json!({"constant": IS_GOD}))],
            vec![],
        );
        bind_types::write(&checkout.0, &corpus, &[description.clone(), echo]).unwrap();
        let fresh = Described::load(&checkout.0, &corpus);
        let found = report(&corpus, &fresh, &Scope::All);
        assert_eq!(
            passages(&found),
            [("R-OTHER".to_owned(), "filled_with_other_sense".to_owned())]
        );
        assert!(!fresh.instantiations_unchecked.contains_key("R-OTHER"));

        // A tag added since: the entry may miss its instantiations.
        let retagged = god_fixture();
        retagged.write(
            "disambiguations",
            json!({"id": "DISAMB-GOD", "term_label": "GOD", "senses": [
                {"id": "g2", "label": "GOD_2", "lean_declaration": "TruthCore.Q.GodNames",
                 "lean_parameters": [{"declaration": READING, "parameter": "God"},
                                     {"declaration": "TruthCore.Q.New", "parameter": "God"}]},
                {"id": "g4", "label": "GOD_4", "lean_declaration": IS_GOD}]}),
        );
        fs::create_dir_all(retagged.0.join(".cache")).unwrap();
        fs::copy(
            checkout.0.join(bind_types::CACHE),
            retagged.0.join(bind_types::CACHE),
        )
        .unwrap();
        let corpus_retagged = Corpus::load(&retagged.0).unwrap();
        let outdated = Described::load(&retagged.0, &corpus_retagged);
        assert_eq!(
            outdated.instantiations_unchecked["R-OTHER"],
            "cached for another set of tagged binders"
        );
        let unchecked = report(&corpus_retagged, &outdated, &Scope::All);
        assert_eq!(unchecked["instantiation_sense_passages"], json!([]));
        assert_eq!(unchecked["instantiation_results_checked"], 0);
        assert!(
            format(&unchecked).contains(
                "were cached for another set of tagged binders (a `lean_parameters` tag changed \
                 since; `bind-check --affected` does not select results for a tag change): run a \
                 full `truth bind-check` to read them; no instantiation is checked until then"
            ),
            "{}",
            format(&unchecked)
        );

        // An edited Lean input: the entry is stale.
        fs::write(checkout.0.join("M.lean"), "def x := 1\n").unwrap();
        let stale = Described::load(&checkout.0, &corpus);
        assert!(
            stale.instantiations_unchecked["R-OTHER"].starts_with("stale: "),
            "{:?}",
            stale.instantiations_unchecked
        );
        assert_eq!(
            report(&corpus, &stale, &Scope::All)["instantiation_sense_passages"],
            json!([])
        );

        // A cache written by an exporter that echoed no tags.
        fs::remove_file(checkout.0.join("M.lean")).unwrap();
        fs::remove_file(checkout.0.join(bind_types::CACHE)).unwrap();
        bind_types::write(&checkout.0, &corpus, &[description]).unwrap();
        let unechoed = Described::load(&checkout.0, &corpus);
        assert_eq!(
            unechoed.instantiations_unchecked["R-OTHER"],
            "cached for another set of tagged binders"
        );
    }

    /// Term G has senses G_1 (`T.g1`), G_2 (`T.g2`, tagged on a binder of
    /// `T.Tag`) and G_3 (no Lean declaration). Each argument bridges through
    /// one statement, G_1 -> G_2 except A-NODECL (G_3 -> G_2).
    fn bridge_fixture() -> Checkout {
        let checkout = Checkout::new("bridges");
        checkout.write(
            "disambiguations",
            json!({"id": "DISAMB-G", "term": "G", "senses": [
                {"id": "g1", "label": "G_1", "lean_declaration": "T.g1"},
                {"id": "g2", "label": "G_2", "lean_declaration": "T.g2",
                 "lean_parameters": [{"declaration": "T.Tag", "parameter": "God"}]},
                {"id": "g3", "label": "G_3"}]}),
        );
        for (name, declaration, role) in [
            ("BOTH", "T.Both", "premise"),
            ("ONE", "T.One", "premise"),
            ("TAG", "T.Tag", "premise"),
            ("UNBOUND", "T.Unbound", "premise"),
            ("MISS", "T.One", "premise"),
            ("CONC", "T.Conc", "conclusion"),
            ("INCL", "T.Incl", "premise"),
            ("POOL", "T.Pool", "premise"),
            ("OLD", "T.Old", "premise"),
            ("NODECL", "T.NoDecl", "premise"),
        ] {
            let statement = format!("S-{name}");
            if name != "MISS" {
                checkout.write(
                    "statements",
                    json!({"id": statement, "label": statement, "lean_declaration": declaration}),
                );
            }
            let statement = if name == "MISS" {
                "S-ONE".into()
            } else {
                statement
            };
            let from = if name == "NODECL" { "g3" } else { "g1" };
            checkout.write(
                "arguments",
                json!({"id": format!("A-{name}"), "label": format!("A-{name}"),
                       "premise_statement_ids": [statement], "conclusion_statement_id": "C",
                       "sense_bridges": [{"term": "G", "from": from, "to": "g2",
                                          "statement_id": statement, "role": role}]}),
            );
            checkout.write(
                "results",
                json!({"id": format!("R-{name}"), "argument_id": format!("A-{name}"),
                       "theorem": name, "solution_module": "M"}),
            );
        }
        checkout
    }

    /// An item stating `senses` (unfolding stopped at sense constants) and
    /// reaching `reaches` (unfolded through them).
    fn stating(head: &str, senses: &[&str], reaches: &[&str]) -> Value {
        json!({"head": head, "prop": true, "type": head, "reaches": reaches, "senses": senses})
    }

    /// R-MISS has no cache entry; R-UNBOUND has one, but no binder headed by
    /// the bridge statement's declaration; R-OLD's was described without
    /// `senses`. R-INCL states G_2 only, whose definition unfolds to G_1;
    /// R-POOL applies its bridge twice, each application stating one sense.
    fn bridge_types() -> Described {
        let entry =
            |binders: Vec<Value>, result: Value| json!({"binders": binders, "result": result});
        let both = &["T.g1", "T.g2"];
        Described::from_descriptions(
            &BTreeMap::from([
                (
                    "R-BOTH".to_owned(),
                    entry(vec![stating("T.Both", both, both)], item("T.C", &[])),
                ),
                (
                    "R-ONE".to_owned(),
                    entry(
                        vec![stating("T.One", &["T.g2"], &["T.g2"])],
                        item("T.C", &[]),
                    ),
                ),
                (
                    "R-TAG".to_owned(),
                    entry(
                        vec![stating("T.Tag", &["T.g1"], &["T.g1"])],
                        item("T.C", &[]),
                    ),
                ),
                (
                    "R-UNBOUND".to_owned(),
                    entry(vec![stating("T.Other", both, both)], item("T.C", &[])),
                ),
                (
                    "R-CONC".to_owned(),
                    entry(vec![], stating("T.Conc", both, both)),
                ),
                (
                    "R-INCL".to_owned(),
                    entry(vec![stating("T.Incl", &["T.g2"], both)], item("T.C", &[])),
                ),
                (
                    "R-POOL".to_owned(),
                    entry(
                        vec![
                            stating("T.Pool", &["T.g1"], &["T.g1"]),
                            stating("T.Pool", &["T.g2"], &["T.g2"]),
                        ],
                        item("T.C", &[]),
                    ),
                ),
                (
                    "R-OLD".to_owned(),
                    entry(vec![item("T.Old", both)], item("T.C", &[])),
                ),
                (
                    "R-NODECL".to_owned(),
                    entry(
                        vec![stating("T.NoDecl", &["T.g2"], &["T.g2"])],
                        item("T.C", &[]),
                    ),
                ),
            ]),
            &[("T.g1", "definition"), ("T.g2", "definition")],
        )
    }

    fn flagged_bridges(report: &Value) -> Vec<(String, String)> {
        report["bridge_sense_unnamed"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| {
                (
                    entry["argument_id"].as_str().unwrap().to_owned(),
                    entry["missing"].as_str().unwrap().to_owned(),
                )
            })
            .collect()
    }

    #[test]
    fn bridges_must_name_both_senses() {
        let checkout = bridge_fixture();
        let corpus = Corpus::load(&checkout.0).unwrap();
        let report = report(&corpus, &bridge_types(), &Scope::All);
        // Pass: both senses stated (premise and conclusion role), and a tag
        // supplying G_2. Findings: only G_2 stated (A-ONE); G_1 reached only
        // through G_2's definition (A-INCL); each sense stated by a different
        // application, never both by one (A-POOL); G_3 without a declaration
        // and untagged (A-NODECL).
        assert_eq!(
            flagged_bridges(&report),
            [
                ("A-INCL".to_owned(), "from".to_owned()),
                ("A-NODECL".to_owned(), "from".to_owned()),
                ("A-ONE".to_owned(), "from".to_owned()),
                ("A-POOL".to_owned(), "from".to_owned()),
            ],
            "{report}"
        );
        let findings = report["bridge_sense_unnamed"].as_array().unwrap();
        let one = &findings[2];
        assert_eq!(one["from_label"], "G_1");
        assert_eq!(one["to_stated"], true);
        assert_eq!(one["to_named_by_tag"], false);
        assert_eq!(findings[0]["from_reached_only_by_inclusion"], true);
        assert_eq!(findings[1]["from_declaration"], Value::Null);
        assert_eq!(findings[3]["bound_items"], 2);
        assert_eq!(report["bridges_judged"], 7);
        assert_eq!(report["bridge_sides_tagged"], 1);
        // No cache entry (R-MISS), no item bound to the statement
        // (R-UNBOUND), or an entry described without `senses` (R-OLD):
        // unchecked, with the reason, never a finding.
        let unchecked: Vec<(&str, &str)> = report["bridges_unchecked"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| {
                (
                    entry["argument_id"].as_str().unwrap(),
                    entry["reason"].as_str().unwrap(),
                )
            })
            .collect();
        assert_eq!(
            unchecked,
            [
                ("A-MISS", "no fresh cache entry binds the bridge statement"),
                ("A-OLD", "cached without `senses`; rerun `truth bind-check`"),
                (
                    "A-UNBOUND",
                    "no fresh cache entry binds the bridge statement"
                ),
            ]
        );
        let text = format(&report);
        assert!(
            text.contains(
                "sense bridges (bridge-names-senses): 7 judged, 4 not naming both senses, 3 \
                 unchecked"
            ),
            "{text}"
        );
        for line in [
            "  G: 4 entries\n",
            "    G_1 -> G_2 via S-ONE (premise, T.One): G_1 not named; G_2 stated; 1 \
             argument(s)\n      A-ONE",
            "    G_1 -> G_2 via S-INCL (premise, T.Incl): G_1 not named (reached only through \
             another sense's definition); G_2 stated;",
            "    G_3 -> G_2 via S-NODECL (premise, T.NoDecl): G_3 not named (no Lean \
             declaration: only a tag can name it); G_2 stated;",
        ] {
            assert!(text.contains(line), "{line}\n{text}");
        }
        // A tag decides its side without the cache; the other side still
        // needs it.
        let empty = Described::from_descriptions(&BTreeMap::new(), &[]);
        let uncached = super::report(&corpus, &empty, &Scope::All);
        assert_eq!(uncached["bridges_judged"], 0);
        assert_eq!(uncached["bridges_unchecked"].as_array().unwrap().len(), 10);
    }

    /// A tag names its side in the text, where no item states it.
    #[test]
    fn a_tag_named_side_reads_as_tagged() {
        let checkout = bridge_fixture();
        // A-ONE's statement now carries the G_2 tag, and its type states
        // neither sense.
        checkout.write(
            "disambiguations",
            json!({"id": "DISAMB-G", "term": "G", "senses": [
                {"id": "g1", "label": "G_1", "lean_declaration": "T.g1"},
                {"id": "g2", "label": "G_2", "lean_declaration": "T.g2",
                 "lean_parameters": [{"declaration": "T.One", "parameter": "God"}]},
                {"id": "g3", "label": "G_3"}]}),
        );
        let corpus = Corpus::load(&checkout.0).unwrap();
        let types = Described::from_descriptions(
            &BTreeMap::from([(
                "R-ONE".to_owned(),
                json!({"binders": [stating("T.One", &[], &[])], "result": item("T.C", &[])}),
            )]),
            &[],
        );
        let report = report(&corpus, &types, &Scope::All);
        assert_eq!(
            flagged_bridges(&report),
            [("A-ONE".to_owned(), "from".to_owned())]
        );
        assert_eq!(report["bridge_sense_unnamed"][0]["to_named_by_tag"], true);
        assert!(
            format(&report).contains("G_1 not named; G_2 named by a tag;"),
            "{}",
            format(&report)
        );
    }

    /// Registering an active sense on a declaration a definition already
    /// tracks leaves the tracked set (and its digest) unchanged, but the
    /// exporter now stops unfolding at that declaration: `senses` cached
    /// before the registration are stale, so the entry is unchecked, never
    /// judged (and never a finding). Retiring a sense likewise.
    #[test]
    fn senses_cached_for_another_active_sense_set_are_unchecked() {
        let checkout = bridge_fixture();
        checkout.write(
            "definitions",
            json!({"id": "DEF-X", "label": "X", "lean_declaration": "T.x"}),
        );
        let senses = |extra: Value| {
            json!({"id": "DISAMB-G", "term": "G", "senses": [
                {"id": "g1", "label": "G_1", "lean_declaration": "T.g1"},
                {"id": "g2", "label": "G_2", "lean_declaration": "T.g2",
                 "lean_parameters": [{"declaration": "T.Tag", "parameter": "God"}]},
                {"id": "g3", "label": "G_3"}, extra]})
        };
        let corpus = Corpus::load(&checkout.0).unwrap();
        let tracked = tracked_constants(&corpus);
        let kinds: Obj = tracked
            .iter()
            .map(|name| (name.clone(), json!("definition")))
            .collect();
        // Described while `T.x` was only a definition: A-BOTH's binder states
        // both bridged senses.
        let both = &["T.g1", "T.g2"];
        let exported = json!({"theorem": "BOTH",
            "binders": [stating("T.Both", both, &["T.g1", "T.g2", "T.x"])],
            "result": item("T.C", &[]), "tracked_kinds": kinds});
        bind_types::write(&checkout.0, &corpus, &[exported]).unwrap();
        let bridge_status = |corpus: &Corpus| {
            let described = Described::load(&checkout.0, corpus);
            let report = report(corpus, &described, &Scope::All);
            let unchecked = report["bridges_unchecked"]
                .as_array()
                .unwrap()
                .iter()
                .find(|entry| entry["argument_id"] == "A-BOTH")
                .map(|entry| entry["reason"].as_str().unwrap().to_owned());
            (
                described.tracking_outdated.contains("R-BOTH"),
                report["results_senses_outdated"].clone(),
                unchecked,
                flagged_bridges(&report),
            )
        };
        let (outdated, senses_outdated, unchecked, flagged) = bridge_status(&corpus);
        assert!(!outdated);
        assert_eq!(senses_outdated, 0);
        assert_eq!(unchecked, None);
        assert!(!flagged.iter().any(|(argument, _)| argument == "A-BOTH"));
        // A new active sense G_4 on `T.x`: the tracked set is the same, so
        // only the active-sense digest tells the cached `senses` are stale.
        checkout.write(
            "disambiguations",
            senses(json!({"id": "g4", "label": "G_4", "lean_declaration": "T.x"})),
        );
        let registered = Corpus::load(&checkout.0).unwrap();
        assert_eq!(tracked_constants(&registered), tracked);
        let stale = Some(
            "`senses` cached for another active sense set; rerun `truth bind-check`".to_owned(),
        );
        let (outdated, senses_outdated, unchecked, flagged) = bridge_status(&registered);
        assert!(!outdated);
        assert_eq!(senses_outdated, 1);
        assert_eq!(unchecked, stale);
        assert!(!flagged.iter().any(|(argument, _)| argument == "A-BOTH"));
        let text = format(&report(
            &registered,
            &Described::load(&checkout.0, &registered),
            &Scope::All,
        ));
        assert!(
            text.contains("1 fresh result(s) stated senses for an older set of active senses"),
            "{text}"
        );
        // Retiring it again: tracked set unchanged, active set changed back
        // to the one described, so the entry is read again.
        checkout.write(
            "disambiguations",
            senses(
                json!({"id": "g4", "label": "G_4", "lean_declaration": "T.x",
                          "retired": {"category": "not_a_meaning", "reference": "#1376"}}),
            ),
        );
        let retired = Corpus::load(&checkout.0).unwrap();
        assert_eq!(tracked_constants(&retired), tracked);
        assert_eq!(bridge_status(&retired).2, None);
        // A cache written for the registered set, then the sense retired:
        // stale in the other direction.
        let exported = json!({"theorem": "BOTH",
            "binders": [stating("T.Both", &["T.g1", "T.g2", "T.x"], &["T.g1", "T.g2", "T.x"])],
            "result": item("T.C", &[]), "tracked_kinds": kinds});
        bind_types::write(&checkout.0, &registered, &[exported]).unwrap();
        assert_eq!(bridge_status(&registered).2, None);
        assert_eq!(bridge_status(&retired).2, stale);
    }

    /// A corpus-only change of the active sense set selects no result, but
    /// head's `senses` need not be base's: the base run must not read them,
    /// so head's bridge findings are reported again, never suppressed as
    /// preexisting (Codex on #2264).
    #[test]
    fn a_changed_active_sense_set_leaves_base_senses_unknown() {
        let checkout = bridge_fixture();
        let base = Corpus::load(&checkout.0).unwrap();
        // Head registers G_4 on a wrapper declaration; the cache was
        // refreshed for head, so head's descriptions are bridge_types().
        checkout.write(
            "disambiguations",
            json!({"id": "DISAMB-G", "term": "G", "senses": [
                {"id": "g1", "label": "G_1", "lean_declaration": "T.g1"},
                {"id": "g2", "label": "G_2", "lean_declaration": "T.g2",
                 "lean_parameters": [{"declaration": "T.Tag", "parameter": "God"}]},
                {"id": "g3", "label": "G_3"},
                {"id": "g4", "label": "G_4", "lean_declaration": "T.wrapper"}]}),
        );
        let head = Corpus::load(&checkout.0).unwrap();
        let all = flagged_bridges(&report(&head, &bridge_types(), &Scope::All));
        assert_eq!(all.len(), 4);
        let gained = since(&head, &bridge_types(), &base, Some(&[]));
        assert_eq!(flagged_bridges(&gained), all, "{gained}");
        assert_eq!(gained["bridges_preexisting"], 0);
        // The same active set at base: the findings are preexisting.
        let same = since(&head, &bridge_types(), &head, Some(&[]));
        assert_eq!(same["bridge_sense_unnamed"], json!([]));
        assert_eq!(same["bridges_preexisting"], 4);
    }

    #[test]
    fn bridge_findings_since_base() {
        let checkout = bridge_fixture();
        let corpus = Corpus::load(&checkout.0).unwrap();
        let same = since(&corpus, &bridge_types(), &corpus, Some(&[]));
        assert_eq!(same["bridge_sense_unnamed"], json!([]));
        assert_eq!(same["bridges_preexisting"], 4);
        // R-ONE's certificate may have changed: its finding is reported again.
        let changed = since(&corpus, &bridge_types(), &corpus, Some(&["R-ONE"]));
        assert_eq!(
            flagged_bridges(&changed),
            [("A-ONE".to_owned(), "from".to_owned())],
            "{changed}"
        );
        // A tag removed since the base: the A-TAG entry is a new finding.
        let base = bridge_fixture();
        base.write(
            "disambiguations",
            json!({"id": "DISAMB-G", "term": "G", "senses": [
                {"id": "g1", "label": "G_1", "lean_declaration": "T.g1"},
                {"id": "g2", "label": "G_2", "lean_declaration": "T.g2"},
                {"id": "g3", "label": "G_3"}]}),
        );
        let base_corpus = Corpus::load(&base.0).unwrap();
        let gained = since(&base_corpus, &bridge_types(), &corpus, Some(&[]));
        assert_eq!(
            flagged_bridges(&gained),
            [("A-TAG".to_owned(), "to".to_owned())],
            "{gained}"
        );
    }

    #[test]
    fn tracked_constants_cover_definitions_senses_and_logical_premises() {
        let checkout = fixture();
        let corpus = Corpus::load(&checkout.0).unwrap();
        let tracked = tracked_constants(&corpus);
        for name in [
            "T.deRe",
            "T.deDicto",
            "T.pot",
            "TruthCore.Logic.ExcludedMiddle",
            "TruthCore.Logic.PredicativeExcludedMiddle",
        ] {
            assert!(tracked.contains(name), "{name}");
        }
        assert!(!tracked.contains("T.S"));
    }
}
