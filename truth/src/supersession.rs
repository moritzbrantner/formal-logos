//! Superseded arguments (#2342, owner decision 2026-12-03).
//!
//! A verified argument may be superseded by a newer verified argument that
//! concludes the same statement: its record adds
//! `"superseded": {"by": <argument uuid>, "reason": …, "reference": …}`.
//! The superseded argument, its result records and its frozen Challenge stay
//! in the repository as history; `bind-check`, Comparator and NanoDa keep
//! verifying its theorem. Only the superseding argument counts:
//!
//! - the route computations ([`crate::thickness::Records`], hence `frontier`,
//!   `frontier-diff`, `thickness`, `tree` and `orphans`) and the typed
//!   connectivity graph leave the superseded argument and its results out;
//! - `orphans` lists the superseded results separately, as history: neither
//!   orphans nor support;
//! - the one-sense-per-argument rule skips the superseded argument, which no
//!   longer counts on any route.
//!
//! The marker is governed like a retired sense (#1376): `truth check`
//! validates it ([`validate`]) and `truth senses ratchet --base` lists every
//! supersession new since the base ([`since`]), with the premise changes,
//! for review; a listed supersession is never progress.
use crate::Corpus;
use serde::Serialize;
use serde_json::{Map, Value};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    path::Path,
};

type Record = Map<String, Value>;

/// The argument field carrying the marker.
pub const FIELD: &str = "superseded";

fn text<'a>(record: &'a Record, field: &str) -> &'a str {
    record
        .get(field)
        .and_then(Value::as_str)
        .unwrap_or_default()
}

fn ids<'a>(record: &'a Record, field: &str) -> Vec<&'a str> {
    record
        .get(field)
        .and_then(Value::as_array)
        .map(|items| items.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default()
}

/// Whether an argument record carries a supersession marker.
pub fn is_superseded(argument: &Record) -> bool {
    argument.get(FIELD).is_some()
}

/// The argument a superseded argument is superseded by.
pub fn superseded_by(argument: &Record) -> Option<&str> {
    argument
        .get(FIELD)
        .and_then(|marker| marker.get("by"))
        .and_then(Value::as_str)
}

/// The arguments that still count, and the results of those arguments: what
/// route and closure computations read.
pub fn live<'a>(arguments: Vec<&'a Record>, results: Vec<&'a Record>) -> LiveSplit<'a> {
    let superseded: HashSet<&str> = arguments
        .iter()
        .filter(|argument| is_superseded(argument))
        .map(|argument| text(argument, "id"))
        .collect();
    if superseded.is_empty() {
        return LiveSplit { arguments, results };
    }
    LiveSplit {
        arguments: arguments
            .into_iter()
            .filter(|argument| !is_superseded(argument))
            .collect(),
        results: results
            .into_iter()
            .filter(|result| !superseded.contains(text(result, "argument_id")))
            .collect(),
    }
}

/// The output of [`live`].
pub struct LiveSplit<'a> {
    pub arguments: Vec<&'a Record>,
    pub results: Vec<&'a Record>,
}

/// The problem with a marker's shape, if any: exactly `{by, reason,
/// reference}`, every value a non-empty string, `reference` an issue
/// (`#NNNN`) or a decision entry (`docs/decisions/<file>.md`).
pub fn marker_problem(marker: &Value) -> Option<String> {
    let Some(object) = marker.as_object() else {
        return Some("superseded must be an object {by, reason, reference}".into());
    };
    if let Some(key) = object
        .keys()
        .find(|key| !matches!(key.as_str(), "by" | "reason" | "reference"))
    {
        return Some(format!(
            "superseded has unknown field {key}; allowed: by, reason, reference"
        ));
    }
    let field = |key: &str| object.get(key).and_then(Value::as_str).map(str::trim);
    if field("by").is_none_or(str::is_empty) {
        return Some("superseded.by must name the superseding argument's id".into());
    }
    if field("reason").is_none_or(str::is_empty) {
        return Some("superseded.reason must be a non-empty string".into());
    }
    if !field("reference").is_some_and(crate::senses::retirement_reference) {
        return Some(
            "superseded.reference must cite an issue (#NNNN) or a decision entry (docs/decisions/<file>.md)"
                .into(),
        );
    }
    None
}

/// `truth check`: every supersession marker is well formed, cites an
/// existing decision entry when it cites one, names another existing
/// argument with the same conclusion, belongs to a verified argument and
/// names a verified one, and the `by` links form no cycle.
///
/// `arguments` are `(path, record)` pairs; `results` every result record.
pub fn validate(
    root: &Path,
    arguments: &[(&str, &Record)],
    results: &[&Record],
    relations: &[(&str, &Record)],
) -> Result<(), String> {
    // A relation that still cites a superseded argument or one of its
    // results would silently lose that dependency once they leave every
    // route (a strength order backed by the result, say): relink it first.
    let mut retired: HashMap<&str, &str> = HashMap::new();
    for (_, argument) in arguments {
        if is_superseded(argument) {
            retired.insert(text(argument, "id"), text(argument, "id"));
        }
    }
    for result in results {
        let argument = text(result, "argument_id");
        if retired.contains_key(argument) && !text(result, "id").is_empty() {
            retired.insert(text(result, "id"), argument);
        }
    }
    if !retired.is_empty() {
        for (path, relation) in relations {
            let mut cited = Vec::new();
            cited_ids(&Value::Object((*relation).clone()), true, &mut cited);
            if let Some(id) = cited
                .into_iter()
                .find(|id| retired.contains_key(id.as_str()))
            {
                return Err(format!(
                    "{path}: cites {id} of argument {}, which is superseded; relink the relation to the superseding argument or its result first (#2342)",
                    retired[id.as_str()]
                ));
            }
        }
    }
    let by_id: HashMap<&str, &Record> = arguments
        .iter()
        .map(|(_, argument)| (text(argument, "id"), *argument))
        .collect();
    let verified: HashSet<&str> = results
        .iter()
        .map(|result| text(result, "argument_id"))
        .collect();
    for (path, argument) in arguments {
        let Some(marker) = argument.get(FIELD) else {
            continue;
        };
        if let Some(problem) = marker_problem(marker) {
            return Err(format!("{path}: {problem}"));
        }
        let reference = marker["reference"].as_str().unwrap_or_default().trim();
        if reference.starts_with("docs/") && !root.join(reference).is_file() {
            return Err(format!(
                "{path}: superseded.reference {reference} does not exist"
            ));
        }
        let id = text(argument, "id");
        let by = marker["by"].as_str().unwrap_or_default().trim();
        if by == id {
            return Err(format!("{path}: an argument cannot supersede itself"));
        }
        let Some(target) = by_id.get(by) else {
            return Err(format!(
                "{path}: superseded.by {by} is not an argument id (use the uuid)"
            ));
        };
        if !verified.contains(id) {
            return Err(format!(
                "{path}: only a verified argument (one with a result record) is superseded; an unverified argument is edited or removed"
            ));
        }
        if !verified.contains(by) {
            return Err(format!(
                "{path}: superseded.by {by} has no result record; the superseding argument must be verified"
            ));
        }
        if text(target, "conclusion_statement_id") != text(argument, "conclusion_statement_id") {
            return Err(format!(
                "{path}: superseded.by {by} concludes {}, not {}; a supersession replaces a derivation of the same statement (relate different statements with a strength or alternative record instead)",
                text(target, "conclusion_statement_id"),
                text(argument, "conclusion_statement_id")
            ));
        }
        // Follow the chain: it must end at an argument that is not superseded.
        let mut seen = BTreeSet::from([id]);
        let mut current = by;
        while let Some(next) = by_id.get(current).and_then(|record| superseded_by(record)) {
            if !seen.insert(current) || seen.contains(next) {
                return Err(format!(
                    "{path}: superseded.by links form a cycle through {current}"
                ));
            }
            current = next;
        }
    }
    Ok(())
}

/// Every string value of `value`, recursively, except a top-level `id`.
fn cited_ids(value: &Value, top: bool, out: &mut Vec<String>) {
    match value {
        Value::String(text) => out.push(text.clone()),
        Value::Array(items) => items.iter().for_each(|item| cited_ids(item, false, out)),
        Value::Object(map) => {
            for (key, item) in map {
                if !(top && key == "id") {
                    cited_ids(item, false, out);
                }
            }
        }
        _ => {}
    }
}

/// One supersession, with what changed between the two arguments.
#[derive(Debug, Serialize, PartialEq)]
pub struct Supersession {
    pub argument_id: String,
    pub label: String,
    pub by: String,
    pub by_label: String,
    pub conclusion_statement_id: String,
    pub reason: String,
    pub reference: String,
    /// The superseded argument's result records: history, still verified.
    pub result_ids: Vec<String>,
    /// Premises of the superseding argument the superseded one lacked.
    pub premises_added: Vec<String>,
    /// Premises of the superseded argument the superseding one lacks.
    pub premises_removed: Vec<String>,
    /// Added premises that no live verified argument derives from premises
    /// of the superseded argument alone: possible strengthening, flagged
    /// for review (the `reason` must say why it is acceptable).
    pub premises_added_underived: Vec<String>,
    /// A problem that makes the supersession unacceptable (set by [`since`]).
    pub problem: Option<String>,
}

impl Supersession {
    /// The ratchet / report line (`superseded argument: …`).
    pub fn line(&self) -> String {
        let ids = |ids: &[String]| {
            if ids.is_empty() {
                "none".to_owned()
            } else {
                ids.join(", ")
            }
        };
        format!(
            "superseded argument: {} [{}] by {} [{}] ({}): {}; conclusion {}; premises added: {}; premises removed: {}; premise added (not derived from the superseded premises): {}; results kept as history: {}\n",
            self.label,
            self.argument_id,
            self.by_label,
            self.by,
            self.reference,
            self.reason.trim_end_matches('.'),
            self.conclusion_statement_id,
            ids(&self.premises_added),
            ids(&self.premises_removed),
            ids(&self.premises_added_underived),
            ids(&self.result_ids),
        )
    }
}

/// Every supersession of the corpus, in argument id order.
pub fn list(corpus: &Corpus) -> Vec<Supersession> {
    let arguments: BTreeMap<&str, &Record> = corpus
        .records("arguments")
        .into_iter()
        .map(|argument| (text(argument, "id"), argument))
        .collect();
    let mut results: HashMap<&str, Vec<String>> = HashMap::new();
    // Conclusion -> premise sets of live verified arguments.
    let mut derivations: HashMap<&str, Vec<BTreeSet<&str>>> = HashMap::new();
    let verified: HashSet<&str> = corpus
        .records("results")
        .into_iter()
        .map(|result| text(result, "argument_id"))
        .collect();
    for argument in arguments.values() {
        if verified.contains(text(argument, "id")) && !is_superseded(argument) {
            derivations
                .entry(text(argument, "conclusion_statement_id"))
                .or_default()
                .push(ids(argument, "premise_statement_ids").into_iter().collect());
        }
    }
    for result in corpus.records("results") {
        results
            .entry(text(result, "argument_id"))
            .or_default()
            .push(text(result, "id").to_owned());
    }
    arguments
        .values()
        .filter_map(|argument| {
            let marker = argument.get(FIELD)?;
            let by = marker.get("by").and_then(Value::as_str).unwrap_or_default();
            let target = arguments.get(by);
            let premises: BTreeSet<&str> =
                ids(argument, "premise_statement_ids").into_iter().collect();
            let target_premises: BTreeSet<&str> = target
                .map(|target| ids(target, "premise_statement_ids").into_iter().collect())
                .unwrap_or_default();
            let mut result_ids = results
                .get(text(argument, "id"))
                .cloned()
                .unwrap_or_default();
            result_ids.sort();
            let field = |key: &str| {
                marker
                    .get(key)
                    .and_then(Value::as_str)
                    .unwrap_or_default()
                    .to_owned()
            };
            Some(Supersession {
                argument_id: text(argument, "id").to_owned(),
                label: text(argument, "label").to_owned(),
                by: by.to_owned(),
                by_label: target
                    .map(|target| text(target, "label").to_owned())
                    .unwrap_or_default(),
                conclusion_statement_id: text(argument, "conclusion_statement_id").to_owned(),
                reason: field("reason"),
                reference: field("reference"),
                result_ids,
                premises_added_underived: target_premises
                    .difference(&premises)
                    .filter(|added| {
                        !derivations
                            .get(**added)
                            .is_some_and(|sets| sets.iter().any(|set| set.is_subset(&premises)))
                    })
                    .map(|id| (*id).to_owned())
                    .collect(),
                premises_added: target_premises
                    .difference(&premises)
                    .map(|id| (*id).to_owned())
                    .collect(),
                premises_removed: premises
                    .difference(&target_premises)
                    .map(|id| (*id).to_owned())
                    .collect(),
                problem: None,
            })
        })
        .collect()
}

/// The argument ids superseded at `base` (empty when the revision has none
/// or cannot be read).
fn superseded_at(root: &Path, base: &str) -> BTreeSet<String> {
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
    let pattern = format!("\"{FIELD}\"");
    let Some(listed) = git(&["grep", "-l", &pattern, base, "--", "corpus/arguments"]) else {
        return ids;
    };
    for line in String::from_utf8_lossy(&listed).lines() {
        let Some(shown) = git(&["show", line]) else {
            continue;
        };
        let Ok(Value::Object(record)) = serde_json::from_slice::<Value>(&shown) else {
            continue;
        };
        if is_superseded(&record) {
            ids.insert(text(&record, "id").to_owned());
        }
    }
    ids
}

/// The supersessions at the head that are not at `base`, each with its
/// problem: a reference citing no issue or decision entry, or a missing
/// decision entry. `truth senses ratchet --base` lists them all and fails on
/// a problem.
pub fn since(root: &Path, corpus: &Corpus, base: &str) -> Vec<Supersession> {
    let before = superseded_at(root, base);
    list(corpus)
        .into_iter()
        .filter(|supersession| !before.contains(&supersession.argument_id))
        .map(|mut supersession| {
            let reference = supersession.reference.trim();
            supersession.problem = if !crate::senses::retirement_reference(reference) {
                Some("the reference cites no issue (#NNNN) or decision entry".to_owned())
            } else if reference.starts_with("docs/") && !root.join(reference).is_file() {
                Some(format!("decision entry {reference} does not exist"))
            } else {
                None
            };
            supersession
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn obj(value: Value) -> Record {
        value.as_object().cloned().unwrap()
    }

    #[test]
    fn marker_shape_is_checked() {
        let ok = json!({"by": "b", "reason": "r", "reference": "#2342"});
        assert_eq!(marker_problem(&ok), None);
        for bad in [
            json!("b"),
            json!({"by": "b", "reason": "r"}),
            json!({"by": "", "reason": "r", "reference": "#1"}),
            json!({"by": "b", "reason": " ", "reference": "#1"}),
            json!({"by": "b", "reason": "r", "reference": "issue 1"}),
            json!({"by": "b", "reason": "r", "reference": "#1", "note": "x"}),
        ] {
            assert!(marker_problem(&bad).is_some(), "{bad}");
        }
    }

    #[test]
    fn validation_requires_verified_same_conclusion_and_no_cycle() {
        let root = Path::new(".");
        let argument = |id: &str, conclusion: &str, by: Option<&str>| {
            let mut record = json!({"id": id, "conclusion_statement_id": conclusion,
                                    "premise_statement_ids": []});
            if let Some(by) = by {
                record[FIELD] = json!({"by": by, "reason": "r", "reference": "#2342"});
            }
            obj(record)
        };
        let result =
            |argument: &str| obj(json!({"id": format!("R-{argument}"), "argument_id": argument}));
        let run = |arguments: &[Record], results: &[Record]| {
            let pairs: Vec<(&str, &Record)> = arguments.iter().map(|a| ("a.json", a)).collect();
            let results: Vec<&Record> = results.iter().collect();
            validate(root, &pairs, &results, &[])
        };
        let old = argument("A", "C", Some("B"));
        let new = argument("B", "C", None);
        assert!(run(&[old.clone(), new.clone()], &[result("A"), result("B")]).is_ok());
        // The superseding argument must be verified, and so must the old one.
        assert!(run(&[old.clone(), new.clone()], &[result("A")]).is_err());
        assert!(run(&[old.clone(), new.clone()], &[result("B")]).is_err());
        // Same conclusion.
        let other = argument("B", "D", None);
        assert!(run(&[old.clone(), other], &[result("A"), result("B")]).is_err());
        // Unknown target and self-supersession.
        assert!(run(&[argument("A", "C", Some("Z"))], &[result("A")]).is_err());
        assert!(run(&[argument("A", "C", Some("A"))], &[result("A")]).is_err());
        // A cycle.
        let cyclic = [argument("A", "C", Some("B")), argument("B", "C", Some("A"))];
        assert!(run(&cyclic, &[result("A"), result("B")]).is_err());
        // A chain ending at a live argument is fine.
        let chain = [
            argument("A", "C", Some("B")),
            argument("B", "C", Some("D")),
            argument("D", "C", None),
        ];
        assert!(run(&chain, &[result("A"), result("B"), result("D")]).is_ok());
    }

    #[test]
    fn live_drops_superseded_arguments_and_their_results() {
        let old = obj(json!({"id": "A", "superseded": {"by": "B"}}));
        let new = obj(json!({"id": "B"}));
        let results = [
            obj(json!({"id": "RA", "argument_id": "A"})),
            obj(json!({"id": "RB", "argument_id": "B"})),
        ];
        let split = live(vec![&old, &new], results.iter().collect());
        assert_eq!(split.arguments.len(), 1);
        assert_eq!(text(split.arguments[0], "id"), "B");
        assert_eq!(split.results.len(), 1);
        assert_eq!(text(split.results[0], "id"), "RB");
    }
}
