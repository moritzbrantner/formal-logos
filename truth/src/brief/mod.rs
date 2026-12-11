//! `truth brief` and `truth novelty` (#1643, #954 slice B9): an
//! evidence-linked, read-only research brief and an advisory novelty check.
//!
//! Both views **retrieve**; neither decides. Formal status comes only from
//! the frontier report (`dossier::FrontierView`); arguments, rivals, strength
//! orders, attempts and senses from the corpus records the dossier reads;
//! note passages from `docs/notes` (through the `truth index` projection and
//! explicit mentions, `truth::notes`); issue history only from an offline
//! snapshot, whose absence or age is reported. Every entry cites its record,
//! note section or issue. Notes and issues are research text and workflow
//! history: a note never becomes a certified entailment, an issue's state is
//! not philosophical warrant, a verified result with an open premise stays a
//! conditional consequence, and no hit (or no snapshot) is evidence that no
//! prior work exists.

pub mod assessment_search;
pub mod issue;
pub mod novelty;
mod proof_search;
pub mod retrieval;
#[cfg(test)]
mod tests;

use crate::{
    Corpus, Record,
    dossier::{DossierIndex, FrontierView},
    identity::Aliases,
    notes,
};
use retrieval::{Issues, Query, Revision};
use serde_json::{Map, Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

/// A record by kind and id.
pub type RecordKey = (String, String);

/// Default number of entries per section in the text view.
pub const DEFAULT_LIMIT: usize = 6;
/// SQLite negative LIMIT returns every candidate; presentation is separate.
const CANDIDATES: i64 = -1;

/// What every brief says about itself.
pub const BOUNDARY: &str = "retrieval only: formal status is the frontier's; notes are uncertified research text; \
     issue state is workflow history, not warrant; a verified result with an open premise is a conditional \
     consequence; an absent hit or snapshot is not evidence that no prior work exists";

/// Canonical lexicon mappings are discovery evidence, never synonym equivalence.
fn semantic_discovery(inputs: &Inputs, text: &str) -> Result<Value, String> {
    use crate::lexicon::{Lexicon, Senses, Trace};
    let senses = Senses::new(inputs.corpus);
    let Some(lexicon) = Lexicon::load(inputs.root, inputs.corpus, &senses)? else {
        return Ok(json!({"available": false, "mappings": [], "seeds": []}));
    };
    let mut seeds = BTreeSet::new();
    let mappings: Vec<Value> = crate::lexicon::trace_text(&lexicon, &senses, text).into_iter().filter_map(|(token, trace)| {
        match trace {
            Trace::Entries(indices) => {
                let alternatives: Vec<Value> = indices.into_iter().map(|index| {
                    let entry = &lexicon.entries[index];
                    for id in &entry.definition_ids { seeds.insert(format!("definitions:{id}")); }
                    for id in &entry.disambiguation_ids { seeds.insert(format!("disambiguations:{id}")); }
                    json!({"id": entry.id, "lemma": entry.lemma, "class": entry.class,
                        "definition_ids": entry.definition_ids, "disambiguation_ids": entry.disambiguation_ids,
                        "multiple_senses": entry.multi_sense()})
                }).collect();
                Some(json!({"token": token, "alternatives": alternatives, "comparison": "unknown"}))
            },
            Trace::Tag(ids) => {
                for id in &ids { seeds.insert(format!("disambiguations:{id}")); }
                Some(json!({"token": token, "disambiguation_ids": ids, "comparison": "unknown"}))
            },
            Trace::DefinitionTag(id) => {
                seeds.insert(format!("definitions:{id}"));
                Some(json!({"token": token, "definition_ids": [id], "comparison": "unknown"}))
            },
            Trace::Untraced => None,
        }
    }).collect();
    Ok(
        json!({"available": true, "mappings": mappings, "seeds": seeds,
        "boundary": "lexicon alternatives are discovery candidates; ambiguity and sense bridges require comparison"}),
    )
}

fn graph_discovery(
    inputs: &Inputs,
    text: &str,
    explicit: Option<&str>,
    semantic: &Value,
) -> Result<Value, String> {
    let snapshot = inputs
        .issues
        .snapshot()
        .map(|snapshot| json!(snapshot.issues));
    let graph =
        crate::evidence_graph::EvidenceGraph::build(inputs.root, inputs.corpus, snapshot.as_ref())?;
    let mut seeds: BTreeSet<String> = explicit
        .into_iter()
        .flat_map(|id| graph.resolve(id))
        .collect();
    seeds.extend(graph.query_references(text));
    let explicit_seeds: Vec<String> = seeds.into_iter().collect();
    let semantic_seeds: Vec<String> = semantic["seeds"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .map(str::to_owned)
        .collect();
    let combined: Vec<String> = explicit_seeds
        .iter()
        .chain(&semantic_seeds)
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let expansion = graph.expand(&combined);
    let evidence = if inputs.full_evidence {
        json!(expansion)
    } else {
        expansion.navigation()
    };
    Ok(json!({"expansion": evidence, "lanes": {
        "explicit": {"seeds": explicit_seeds}, "semantic_candidates": {"seeds": semantic_seeds}},
        "boundary": "one shared expansion; lane seeds retain discovery provenance; graph paths are not equivalence"}))
}

/// The shared inputs of one brief or novelty run.
pub struct Inputs<'a> {
    pub full_evidence: bool,
    pub root: &'a Path,
    pub corpus: &'a Corpus,
    pub aliases: &'a Aliases,
    pub view: &'a FrontierView,
    pub issues: &'a Issues,
    pub revision: Revision,
}

fn text<'a>(record: &'a Map<String, Value>, field: &str) -> &'a str {
    record
        .get(field)
        .and_then(Value::as_str)
        .unwrap_or_default()
}

fn list<'a>(record: &'a Map<String, Value>, field: &str) -> Vec<&'a str> {
    record
        .get(field)
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .collect()
}

impl Inputs<'_> {
    /// `{kind, id, label}` of a record reference.
    pub fn reference(&self, kind: &str, id: &str) -> Value {
        json!({"kind": kind, "id": id, "label": self.aliases.label(id)})
    }

    /// The frontier's verdict on a statement, and nothing more.
    pub fn formal_state(&self, sid: &str) -> Value {
        let item = self.view.item(sid);
        let state = match (self.view.closed_statements.get(sid), item) {
            (Some(_), _) => "closed",
            (None, Some(_)) => "open",
            (None, None) => "not on the frontier",
        };
        json!({
            "state": state,
            "closure": self.view.closed_statements.get(sid),
            "established": self.view.established_statements.contains(sid),
            "reaches_root": self.view.reaching_root_statements.contains(sid),
            "frontier_status": item.and_then(|item| item.get("status")).cloned(),
        })
    }

    /// The revision identity every view reports.
    pub fn identity(&self) -> Value {
        json!({
            "revision": self.revision,
            "input_identity": self.corpus.input_identity(),
            "frontier_root": self.view.root,
        })
    }

    fn statement(&self, sid: &str) -> Option<&Map<String, Value>> {
        self.corpus
            .get("statements", sid)
            .map(|record| &record.fields)
    }
}

/// A brief's target: a statement, or an argument or result read through its
/// conclusion.
pub fn target_statement(corpus: &Corpus, kind: &str, id: &str) -> Option<String> {
    match kind {
        "statements" => Some(id.to_owned()),
        "arguments" => corpus
            .get("arguments", id)
            .map(|record| text(&record.fields, "conclusion_statement_id").to_owned()),
        "results" => corpus
            .get("results", id)
            .and_then(|result| corpus.get("arguments", text(&result.fields, "argument_id")))
            .map(|record| text(&record.fields, "conclusion_statement_id").to_owned()),
        _ => None,
    }
}

fn argument_entry(inputs: &Inputs, argument: &Record, results: &[&Record]) -> Value {
    let fields = &argument.fields;
    let premises = list(fields, "premise_statement_ids");
    let open: Vec<&str> = premises
        .iter()
        .copied()
        .filter(|premise| !inputs.view.established_statements.contains(*premise))
        .collect();
    let result_entries: Vec<Value> = results
        .iter()
        .map(|result| {
            let id = text(&result.fields, "id");
            json!({
                "id": id,
                "label": inputs.aliases.label(id),
                "theorem": result.fields.get("theorem"),
                "status": result.fields.get("status"),
                "transcription": inputs.view.transcription_results.get(id).map(|kind| kind.kind.clone()),
                "path": result.path,
            })
        })
        .collect();
    let reading = if crate::supersession::is_superseded(fields) {
        "superseded (#2342): history, still verified, but no support; only its successor (superseded_by) counts"
    } else if results.is_empty() {
        "argument record without a verification result: no checked consequence"
    } else if open.is_empty() {
        "verified result whose premises are all established in the frontier"
    } else {
        "verified conditional consequence: it supports the conclusion only together with its unestablished premises"
    };
    json!({
        "id": text(fields, "id"),
        "label": text(fields, "label"),
        "path": argument.path,
        "premises": premises.iter().map(|premise| json!({
            "id": premise,
            "label": inputs.aliases.label(premise),
            "state": inputs.formal_state(premise)["state"],
            "established": inputs.view.established_statements.contains(*premise),
        })).collect::<Vec<_>>(),
        "unestablished_premises": open,
        "results": result_entries,
        "reading": reading,
        "superseded_by": crate::supersession::superseded_by(fields),
    })
}

/// The frontier's verdict on one `refutes` relation: whether it is
/// verified and counted, and its unestablished premises. A refutation with
/// unestablished premises is conditional: it does not defeat the rival.
fn refutation_status(inputs: &Inputs, relation: &str) -> Value {
    match inputs
        .view
        .refutations
        .iter()
        .find(|entry| entry["relation_id"] == relation)
    {
        Some(entry) => {
            let unestablished = entry["unestablished_premise_statement_ids"].clone();
            let conditional = unestablished
                .as_array()
                .is_some_and(|items| !items.is_empty());
            json!({
                "verified": entry["verified"],
                "counted": entry["counted"],
                "unestablished_premises": unestablished,
                "reading": if entry["counted"] == true && !conditional {
                    "counted by the frontier: verified with established premises"
                } else if entry["verified"] == true {
                    "conditional refutation: verified, but not counted; the rival is not defeated unless its unestablished premises are established"
                } else {
                    "unverified refutation record: the rival is not defeated"
                },
            })
        }
        None => json!({
            "counted": false,
            "reading": "not in the frontier report: the rival is not defeated",
        }),
    }
}

/// The note sections explicitly mentioning `ids`, grouped by section, with
/// the note's latest written date, superseded markers and the recorded
/// assessments and rival analysis of each mentioning note.
fn note_evidence(
    inputs: &Inputs,
    ids: &BTreeSet<&str>,
    theorems: &[String],
) -> Result<(Vec<Value>, Vec<Value>), String> {
    let lookup = notes::Lookup::of_corpus(inputs.corpus);
    let mut found = notes::mentioning(inputs.root, &lookup, ids)?;
    found.extend(theorem_mentions(inputs.root, theorems)?);
    let mut sections: BTreeMap<String, (String, String, usize, BTreeSet<String>)> = BTreeMap::new();
    let mut order: Vec<String> = Vec::new();
    for entry in &found {
        let key = entry["section"].as_str().unwrap_or_default().to_owned();
        if !sections.contains_key(&key) {
            order.push(key.clone());
        }
        let section = sections.entry(key).or_insert_with(|| {
            (
                entry["path"].as_str().unwrap_or_default().to_owned(),
                entry["heading"].as_str().unwrap_or_default().to_owned(),
                entry["line"].as_u64().unwrap_or_default() as usize,
                BTreeSet::new(),
            )
        });
        section.3.insert(format!(
            "{} ({})",
            entry["mention"].as_str().unwrap_or_default(),
            entry["kind"].as_str().unwrap_or_default()
        ));
    }
    let paths: BTreeSet<String> = sections.values().map(|(path, ..)| path.clone()).collect();
    let mut notes_read: BTreeMap<String, notes::Note> = BTreeMap::new();
    let mut texts: BTreeMap<String, String> = BTreeMap::new();
    for path in &paths {
        let raw = std::fs::read_to_string(inputs.root.join(path))
            .map_err(|error| format!("{path}: {error}"))?;
        notes_read.insert(path.clone(), notes::parse(path, &raw));
        texts.insert(path.clone(), raw);
    }
    let mut out: Vec<Value> = order
        .iter()
        .map(|key| {
            let (path, heading, line, mentions) = &sections[key];
            json!({
                "section": key,
                "path": path,
                "heading": heading,
                "line": line,
                "mentions": mentions,
                "note_date": retrieval::latest_date(&texts[path]),
                "superseded_markers": superseded(&texts[path], path),
            })
        })
        .collect();
    // Newest written note first; within a note, file order.
    out.sort_by(|a, b| {
        b["note_date"]
            .as_str()
            .cmp(&a["note_date"].as_str())
            .then_with(|| a["path"].as_str().cmp(&b["path"].as_str()))
            .then_with(|| a["line"].as_u64().cmp(&b["line"].as_u64()))
    });
    let mut assessments = Vec::new();
    for (path, note) in &notes_read {
        assessments.extend(assessment_sections(note, &texts[path]));
    }
    sort_assessments(&mut assessments);
    Ok((out, assessments))
}

/// Compact note assessments for a batch of statements. Reads each note once;
/// uses the same explicit mentions and section extraction as a full brief.
/// A note mentioning a statement's argument is context, not an endorsement.
pub fn assessment_batch(
    root: &Path,
    corpus: &Corpus,
    ids: &BTreeSet<String>,
) -> Result<Value, String> {
    let lookup = notes::Lookup::of_corpus(corpus);
    let mut owners: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut out: BTreeMap<String, Vec<Value>> =
        ids.iter().map(|id| (id.clone(), Vec::new())).collect();
    for id in ids {
        if corpus.get("statements", id).is_none() {
            return Err(format!("unknown statement: {id}"));
        }
        owners.entry(id.clone()).or_default().insert(id.clone());
    }
    for argument in corpus.entries("arguments") {
        let conclusion = text(&argument.fields, "conclusion_statement_id");
        if ids.contains(conclusion) {
            owners
                .entry(text(&argument.fields, "id").to_owned())
                .or_default()
                .insert(conclusion.to_owned());
        }
    }
    let mut theorem_records = Vec::new();
    for result in corpus.entries("results") {
        if let Some(targets) = owners.get(text(&result.fields, "argument_id")).cloned() {
            if let Some(needle) = theorem_needle(text(&result.fields, "theorem")) {
                theorem_records.push((needle, text(&result.fields, "id").to_owned()));
            }
            owners
                .entry(text(&result.fields, "id").to_owned())
                .or_default()
                .extend(targets);
        }
    }
    for (path, bytes) in notes::read_all(root)? {
        let raw = String::from_utf8(bytes).map_err(|error| format!("{path}: {error}"))?;
        let note = notes::parse(&path, &raw);
        let mut matched: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for section in &note.sections {
            for link in lookup.links(section).0 {
                if let Some(targets) = owners.get(&link.id) {
                    for target in targets {
                        matched
                            .entry(target.clone())
                            .or_default()
                            .insert(link.id.clone());
                    }
                }
            }
        }
        for (needle, result_id) in &theorem_records {
            if note
                .sections
                .iter()
                .any(|section| names_lean(&section.body, needle))
            {
                for target in &owners[result_id] {
                    matched
                        .entry(target.clone())
                        .or_default()
                        .insert(result_id.clone());
                }
            }
        }
        if matched.is_empty() {
            continue;
        }
        let sections = assessment_sections(&note, &raw);
        for (target, mentions) in matched {
            for section in &sections {
                let mut entry = section.clone();
                entry["path"] = json!(path);
                entry["matched_record_ids"] = json!(mentions);
                if let Some(entries) = out.get_mut(&target) {
                    entries.push(entry);
                }
            }
        }
    }
    // Location order deliberately makes no claim about philosophical priority.
    for entries in out.values_mut() {
        entries.sort_by(|a, b| a["section"].as_str().cmp(&b["section"].as_str()));
    }
    Ok(
        json!({"boundary": BOUNDARY, "statements": out, "current_assessments": crate::lifecycle::current(corpus, ids), "revision_impacts": crate::lifecycle::impacts(root, corpus, ids)?}),
    )
}

/// The shortest name a note uses for a result theorem: its last two
/// components (`OriginExerciseBridge.noSelfOriginFromNoSelfProduction`);
/// `None` for a name with fewer.
fn theorem_needle(theorem: &str) -> Option<String> {
    let parts: Vec<&str> = theorem.split('.').collect();
    (parts.len() >= 2).then(|| parts[parts.len() - 2..].join("."))
}

/// Whether `text` contains `needle` as a whole dotted Lean name (a longer
/// qualified prefix is allowed; a longer identifier is not).
fn names_lean(text: &str, needle: &str) -> bool {
    let ident = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    text.match_indices(needle).any(|(start, _)| {
        let before = text[..start].chars().next_back();
        let after = text[start + needle.len()..].chars().next();
        !before.is_some_and(ident) && !after.is_some_and(|c| ident(c) || c == '.')
    })
}

/// Note sections naming one of the target's result theorems by its Lean
/// name (#1644): notes cite results by theorem at least as often as by
/// record ID. Like an ID mention, a name is not an entailment or a status.
fn theorem_mentions(root: &Path, theorems: &[String]) -> Result<Vec<Value>, String> {
    let needles: Vec<String> = theorems.iter().filter_map(|t| theorem_needle(t)).collect();
    if needles.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for (path, bytes) in notes::read_all(root)? {
        let note = notes::parse(&path, &String::from_utf8_lossy(&bytes));
        for section in &note.sections {
            for (offset, line) in section.body.lines().enumerate() {
                for needle in &needles {
                    if names_lean(line, needle) {
                        out.push(json!({
                            "path": note.path,
                            "section": note.key(section),
                            "heading": section.heading,
                            "line": retrieval::body_line(section) + offset,
                            "kind": "results",
                            "mention": needle,
                            "how": "lean_theorem",
                        }));
                    }
                }
            }
        }
    }
    Ok(out)
}

fn superseded(raw: &str, path: &str) -> Vec<Value> {
    retrieval::superseded_lines(raw)
        .into_iter()
        .map(|(offset, line)| json!({"location": format!("{path} line {}", offset + 1), "text": line}))
        .collect()
}

/// The judgment-headed and rival-headed sections of a note (at most `limit`
/// of each), each with the paragraph that states what is or is not settled.
pub fn assessment_sections(note: &notes::Note, _raw: &str) -> Vec<Value> {
    let mut out = Vec::new();
    for section in &note.sections {
        if section.level == 0 {
            continue;
        }
        // A judgment heading takes precedence over a rival heading.
        let kind = if retrieval::ASSESSMENT_HEADING
            .is_match(&section.heading)
            .unwrap_or(false)
        {
            "assessment"
        } else if retrieval::RIVAL_HEADING
            .is_match(&section.heading)
            .unwrap_or(false)
        {
            "rival_analysis"
        } else {
            continue;
        };
        let paragraphs = retrieval::paragraphs(&section.body, retrieval::body_line(section));
        let Some((line, paragraph)) = retrieval::status_paragraph(&paragraphs) else {
            continue;
        };
        let heading_date = retrieval::latest_date(&section.heading);
        out.push(json!({
            "kind": kind,
            "section": note.key(section),
            "heading": section.heading,
            "line": line,
            "date": heading_date,
            "dated_by": "heading only; undated historical text has no inferred currentness",
            "excerpt": retrieval::excerpt(paragraph, 360),
        }));
    }
    sort_assessments(&mut out);
    out
}

/// Newest first by heading date, then file order: several notes' judgments
/// are listed side by side, never reconciled.
pub fn sort_assessments(assessments: &mut [Value]) {
    // Location breaks ties deterministically; it never implies supersession.
    let path = |value: &Value| {
        let section = value["section"].as_str().unwrap_or_default();
        section.split('#').next().unwrap_or(section).to_owned()
    };
    assessments.sort_by(|a, b| {
        b["date"]
            .as_str()
            .cmp(&a["date"].as_str())
            .then_with(|| path(a).cmp(&path(b)))
            .then_with(|| a["line"].as_u64().cmp(&b["line"].as_u64()))
    });
}

/// The snapshot issues that explicitly mention one of `ids` (exact uuid,
/// legacy id, label code span or record path), are acceptance-targeted at
/// `sid`, or are referenced by number from `referenced`.
fn issue_evidence(
    inputs: &Inputs,
    sid: Option<&str>,
    ids: &BTreeSet<&str>,
    referenced: &BTreeMap<u64, Vec<String>>,
) -> Result<Vec<Value>, String> {
    let Some(snapshot) = inputs.issues.snapshot() else {
        return Ok(Vec::new());
    };
    let lookup = notes::Lookup::of_corpus(inputs.corpus);
    let targeted: BTreeSet<u64> = match sid {
        Some(sid) => crate::issues::analyze(
            &snapshot.issues,
            inputs.corpus,
            &inputs.view.closed_statements,
            Some(inputs.root),
        )
        .map(|report| report.issues_for_id(sid).into_iter().collect())
        .unwrap_or_default(),
        None => BTreeSet::new(),
    };
    let mut out = Vec::new();
    for issue in &snapshot.issues {
        let number = issue
            .get("number")
            .and_then(Value::as_u64)
            .unwrap_or_default();
        let mut reasons: Vec<Value> = Vec::new();
        if targeted.contains(&number) {
            reasons.push(json!({"why": "acceptance block names the target", "where": "truth-core-acceptance"}));
        }
        let mut mentioned = BTreeSet::new();
        for (place, unit) in retrieval::issue_units(issue) {
            let section = notes::Section {
                anchor: String::new(),
                heading: String::new(),
                level: 0,
                line: 1,
                body: unit,
            };
            for link in lookup.links(&section).0 {
                if ids.contains(link.id.as_str()) && mentioned.insert(link.id.clone()) {
                    reasons.push(json!({
                        "why": "explicit mention",
                        "where": place,
                        "mention": link.mention,
                        "record": inputs.reference(&link.kind, &link.id),
                    }));
                }
            }
        }
        if let Some(places) = referenced.get(&number) {
            reasons.push(json!({"why": "referenced by number from a note", "where": places}));
        }
        if !reasons.is_empty() {
            let mut header = retrieval::issue_header(issue);
            header["reasons"] = json!(reasons);
            retrieval::attach_successors(&mut header, issue, snapshot);
            out.push(header);
        }
    }
    out.sort_by(|a, b| {
        let count = |value: &Value| value["reasons"].as_array().map_or(0, Vec::len);
        count(b)
            .cmp(&count(a))
            .then_with(|| b["number"].as_u64().cmp(&a["number"].as_u64()))
    });
    Ok(out)
}

/// Issue numbers referenced from note sections, with their locations.
fn note_references(root: &Path, sections: &[Value]) -> BTreeMap<u64, Vec<String>> {
    let mut out: BTreeMap<u64, Vec<String>> = BTreeMap::new();
    let mut cache: BTreeMap<String, notes::Note> = BTreeMap::new();
    for entry in sections {
        let path = entry["path"].as_str().unwrap_or_default();
        let key = entry["section"].as_str().unwrap_or_default();
        if !cache.contains_key(path)
            && let Ok(raw) = std::fs::read_to_string(root.join(path))
        {
            cache.insert(path.to_owned(), notes::parse(path, &raw));
        }
        let Some(note) = cache.get(path) else {
            continue;
        };
        for section in note
            .sections
            .iter()
            .filter(|section| note.key(section) == key)
        {
            for number in
                retrieval::issue_references(&format!("{}\n{}", section.heading, section.body))
            {
                let places = out.entry(number).or_default();
                if !places.iter().any(|place| place == key) {
                    places.push(key.to_owned());
                }
            }
        }
    }
    out
}

/// The research brief of statement `sid`. `requested` records an argument
/// or result target read through its conclusion.
pub fn statement_brief(
    inputs: &Inputs,
    sid: &str,
    requested: Option<Value>,
) -> Result<Value, String> {
    let graph = graph_discovery(inputs, "", Some(sid), &Value::Null)?;
    let corpus = inputs.corpus;
    let index = DossierIndex::new(corpus);
    let dossier = index
        .dossier(sid, inputs.view)
        .ok_or_else(|| format!("unknown statement: {sid}"))?;
    let statement = inputs.statement(sid).cloned().unwrap_or_default();
    let results_of = |argument: &str| -> Vec<&Record> {
        let mut found: Vec<&Record> = corpus
            .entries("results")
            .into_iter()
            .filter(|result| text(&result.fields, "argument_id") == argument)
            .collect();
        found.sort_by_key(|result| text(&result.fields, "id").to_owned());
        found
    };
    let mut concluding = Vec::new();
    let mut premise_of = Vec::new();
    for argument in corpus.entries("arguments") {
        let fields = &argument.fields;
        if text(fields, "conclusion_statement_id") == sid {
            concluding.push(argument_entry(
                inputs,
                argument,
                &results_of(text(fields, "id")),
            ));
        } else if list(fields, "premise_statement_ids").contains(&sid) {
            premise_of.push(json!({
                "id": text(fields, "id"),
                "label": text(fields, "label"),
                "conclusion": inputs.reference("statements", text(fields, "conclusion_statement_id")),
                "verified": !results_of(text(fields, "id")).is_empty(),
                "superseded_by": crate::supersession::superseded_by(fields),
            }));
        }
    }
    // Rivals, objections, refutations, strength orders and equivalences.
    let relations: Vec<&Record> = corpus
        .entries("relations")
        .into_iter()
        .filter(|relation| {
            text(&relation.fields, "subject_id") == sid
                || text(&relation.fields, "object_id") == sid
        })
        .collect();
    let refuters = |target: &str| -> Vec<Value> {
        corpus
            .entries("relations")
            .into_iter()
            .filter(|relation| {
                text(&relation.fields, "predicate") == "refutes"
                    && text(&relation.fields, "object_id") == target
            })
            .map(|relation| {
                let id = text(&relation.fields, "id");
                let mut entry = refutation_status(inputs, id);
                entry["relation"] = json!(id);
                entry["by"] = inputs.reference(
                    text(&relation.fields, "subject_kind"),
                    text(&relation.fields, "subject_id"),
                );
                entry
            })
            .collect()
    };
    let mut rivals = Vec::new();
    let mut strength = Vec::new();
    for relation in &relations {
        let fields = &relation.fields;
        let predicate = text(fields, "predicate");
        let outgoing = text(fields, "subject_id") == sid;
        let (other_kind, other) = if outgoing {
            (text(fields, "object_kind"), text(fields, "object_id"))
        } else {
            (text(fields, "subject_kind"), text(fields, "subject_id"))
        };
        let entry = json!({
            "relation": text(fields, "id"),
            "predicate": predicate,
            "direction": if outgoing { "target is subject" } else { "target is object" },
            "other": inputs.reference(other_kind, other),
            "other_state": (other_kind == "statement").then(|| inputs.formal_state(other)["state"].clone()),
            "note": fields.get("note").and_then(Value::as_str).map(|note| retrieval::excerpt(note, 300)),
        });
        match predicate {
            "alternative_to" | "attacks" => {
                let mut entry = entry;
                if other_kind == "statement" {
                    entry["rival_refuted_by"] = json!(refuters(other));
                }
                rivals.push(entry);
            }
            "refutes" if !outgoing => {
                let mut entry = entry;
                entry["refutation"] = refutation_status(inputs, text(fields, "id"));
                rivals.push(entry)
            }
            "strengthens"
            | "strength_comparison"
            | "logically_equivalent_to"
            | "instance_of_schema" => strength.push(entry),
            _ => {}
        }
    }
    let mut attempts: Vec<Value> = dossier
        .attempts
        .iter()
        .map(|attempt| {
            let id = text(attempt, "id");
            let mut entry = json!({
                "id": id,
                "label": text(attempt, "label"),
                "date": attempt.get("date"),
                "kind": attempt.get("kind"),
                "outcome": attempt.get("outcome"),
                "summary": attempt.get("summary"),
                "blocker": attempt.get("blocker"),
                "path": corpus.get("attempts", id).map(|record| record.path.clone()),
            });
            if let Some(workers) = attempt.get("workers") {
                entry["workers"] = workers.clone();
            }
            entry
        })
        .collect();
    attempts.reverse(); // historical attempt order; explicit current assessments are separate
    let mut mention_ids: BTreeSet<&str> = BTreeSet::from([sid]);
    for argument in &concluding {
        if let Some(id) = argument["id"].as_str() {
            mention_ids.insert(id);
        }
        for result in argument["results"].as_array().into_iter().flatten() {
            if let Some(id) = result["id"].as_str() {
                mention_ids.insert(id);
            }
        }
    }
    let theorems: Vec<String> = concluding
        .iter()
        .flat_map(|argument| argument["results"].as_array().cloned().unwrap_or_default())
        .filter_map(|result| result["theorem"].as_str().map(str::to_owned))
        .collect();
    let (note_sections, assessments) = note_evidence(inputs, &mention_ids, &theorems)?;
    let referenced = note_references(inputs.root, &note_sections);
    let issues = issue_evidence(inputs, Some(sid), &mention_ids, &referenced)?;
    let related = crate::related::related(corpus, sid, i64::MAX)
        .map(|report| {
            report
                .matches
                .iter()
                .map(|found| {
                    json!({
                        "id": found.statement_id,
                        "label": inputs.aliases.label(&found.statement_id),
                        "tier": found.tier,
                        "reasons": found.reasons.iter().map(|reason| reason.kind()).collect::<Vec<_>>(),
                    })
                })
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    let senses: Vec<Value> = corpus
        .get("statements", sid)
        .map(|record| index.sense_labels(&record.fields))
        .unwrap_or_default()
        .into_iter()
        .map(|(term, labels)| json!({"term": term, "senses": labels}))
        .collect();
    let definitions: Vec<Value> = dossier
        .definition_ids
        .iter()
        .map(|id| inputs.reference("definitions", id))
        .collect();
    let disambiguations: Vec<Value> = dossier
        .disambiguation_ids
        .iter()
        .map(|id| inputs.reference("disambiguations", id))
        .collect();
    let routes = dossier.route_contributions.len();
    let open_leaf = dossier
        .route_contributions
        .iter()
        .filter(|route| route.open_leaf)
        .count();
    let mut formal = inputs.formal_state(sid);
    formal["authority"] = json!(
        "frontier report (truth frontier); a closure such as `proved` is not establishment unless \
         `established` is true; nothing in this brief changes either"
    );
    formal["floor"] = json!(dossier.floor);
    formal["routes"] = json!({
        "root_routes": routes,
        "open_leaf_on": open_leaf,
        "open_leaf_argument_ids": dossier
            .route_contributions
            .iter()
            .filter(|route| route.open_leaf)
            .map(|route| route.argument_id.clone())
            .collect::<Vec<_>>(),
    });
    formal["closure_open_leaf_ids"] = json!(dossier.closure_open_leaf_ids);
    formal["reading"] = json!(crate::dossier::status_reading(
        &dossier,
        Some(crate::dossier::DEFAULT_LIMIT as usize)
    ));
    let linked = |kind: &str, ids: &[String]| -> Vec<Value> {
        ids.iter().map(|id| inputs.reference(kind, id)).collect()
    };
    let linked_definitions = linked("definitions", &dossier.linked_definition_ids);
    let linked_disambiguations = linked("disambiguations", &dossier.linked_disambiguation_ids);
    let claims = json!({
        "stating": dossier.claim_ids,
        "supporting": dossier.supporting_claim_ids,
        "bibliographic": dossier.bibliographic_claim_ids,
    });
    let mut absent = Vec::new();
    for (name, empty) in [
        ("arguments concluding the target", concluding.is_empty()),
        (
            "recorded rivals, objections or refutations",
            rivals.is_empty(),
        ),
        ("strength orders or equivalences", strength.is_empty()),
        ("attempts", attempts.is_empty()),
        ("note sections naming the target", note_sections.is_empty()),
        (
            "assessments in notes naming the target",
            assessments.is_empty(),
        ),
        (
            "source claims",
            dossier.claim_ids.is_empty() && dossier.supporting_claim_ids.is_empty(),
        ),
    ] {
        if empty {
            absent.push(format!("{name}: not recorded"));
        }
    }
    match inputs.issues {
        Issues::Missing { .. } => {
            absent.push(format!("issues: unknown ({})", retrieval::MISSING_ISSUES))
        }
        Issues::Snapshot(_) if issues.is_empty() => {
            absent.push("issues: none in the snapshot mention or target the target".into())
        }
        Issues::Snapshot(_) => {}
    }
    Ok(json!({
        "evidence_graph": graph,
        "mode": "statement",
        "current_assessments": crate::lifecycle::current(corpus, &BTreeSet::from([sid.to_owned()])),
        "revision_impacts": crate::lifecycle::impacts(inputs.root, corpus, &BTreeSet::from([sid.to_owned()]))?,
        "boundary": BOUNDARY,
        "requested": requested,
        "identity": inputs.identity(),
        "statement": {
            "id": sid,
            "legacy_id": statement.get("legacy_id"),
            "label": statement.get("label"),
            "paraphrase": statement.get("paraphrase"),
            "lean_declaration": statement.get("lean_declaration"),
            "path": corpus.get("statements", sid).map(|record| record.path.clone()),
        },
        "senses": senses,
        "definitions": definitions,
        "disambiguations": disambiguations,
        "linked_definitions": linked_definitions,
        "linked_disambiguations": linked_disambiguations,
        "formal_status": formal,
        "claims": claims,
        "arguments": {"concluding": concluding, "premise_of": premise_of},
        "rivals": rivals,
        "strength_and_equivalence": strength,
        "attempts": attempts,
        "notes": {"boundary": notes::BOUNDARY, "sections": note_sections},
        "assessments": {
            "boundary": "every judgment- and rival-headed section of the notes naming the target, newest first; \
                         quoted, not reconciled, and not formal status",
            "sections": assessments,
        },
        "issues": {"source": inputs.issues, "matches": issues},
        "related": related,
        "absent": absent,
    }))
}

/// One note paragraph scored against a query.
#[derive(Clone, Debug)]
pub struct ParagraphHit {
    pub path: String,
    pub section: String,
    pub heading: String,
    pub line: usize,
    pub matched: Vec<bool>,
    pub excerpt: String,
    pub aliases: Vec<(String, String)>,
}

impl ParagraphHit {
    pub fn covered(&self) -> usize {
        retrieval::coverage(&self.matched).0
    }
}

/// A note evaluated against a query: every paragraph's coverage.
pub struct NoteScore {
    pub note: notes::Note,
    pub raw: String,
    pub paragraphs: Vec<ParagraphHit>,
}

/// Scores every heading and paragraph of the notes at `paths` against `query`, with
/// each note's own notation (`D(x,y)` for `DependsForBeing x y`).
pub fn score_notes(root: &Path, query: &Query, paths: &[String]) -> Vec<NoteScore> {
    let mut out = Vec::new();
    for path in paths {
        let Ok(raw) = std::fs::read_to_string(root.join(path)) else {
            continue;
        };
        let note = notes::parse(path, &raw);
        let aliases = retrieval::note_aliases(&raw);
        let mut paragraphs = Vec::new();
        for section in &note.sections {
            // A heading is a unit of its own: a note titled for the
            // question ("What weak explanatory coverage actually adds")
            // need not repeat it in one body paragraph (#1644).
            let heading =
                (!section.heading.is_empty()).then(|| (section.line, section.heading.clone()));
            for (line, paragraph) in heading.into_iter().chain(retrieval::paragraphs(
                &section.body,
                retrieval::body_line(section),
            )) {
                let matched = query.matched(&paragraph, &aliases);
                if retrieval::coverage(&matched).0 == 0 {
                    continue;
                }
                let used: Vec<(String, String)> = query
                    .items
                    .iter()
                    .zip(&matched)
                    .filter(|(item, hit)| **hit && item.kind == "identifier")
                    .filter_map(|(item, _)| {
                        let key = item.text.to_lowercase();
                        aliases
                            .get(&key)
                            .filter(|alias| {
                                !paragraph
                                    .to_lowercase()
                                    .split(|c: char| !c.is_alphanumeric())
                                    .any(|w| w == key)
                                    && paragraph.contains(&format!("{alias}("))
                            })
                            .map(|alias| (alias.clone(), item.text.clone()))
                    })
                    .collect();
                paragraphs.push(ParagraphHit {
                    path: path.clone(),
                    section: note.key(section),
                    heading: section.heading.clone(),
                    line,
                    excerpt: best_line_excerpt(query, &paragraph, &aliases),
                    matched,
                    aliases: used,
                });
            }
        }
        out.push(NoteScore {
            note,
            raw,
            paragraphs,
        });
    }
    out
}

/// The paragraph, or for a long one its best-matching line, clipped.
fn best_line_excerpt(query: &Query, paragraph: &str, aliases: &BTreeMap<String, String>) -> String {
    if paragraph.chars().count() <= 360 {
        return retrieval::excerpt(paragraph, 360);
    }
    let best = paragraph
        .lines()
        .enumerate()
        .max_by_key(|(index, line)| {
            (
                retrieval::coverage(&query.matched(line, aliases)).0,
                std::cmp::Reverse(*index),
            )
        })
        .map(|(_, line)| line)
        .unwrap_or(paragraph);
    retrieval::excerpt(best, 360)
}

fn paragraph_json(query: &Query, hit: &ParagraphHit) -> Value {
    let (covered, total) = retrieval::coverage(&hit.matched);
    json!({
        "section": hit.section,
        "heading": hit.heading,
        "line": hit.line,
        "coverage": [covered, total],
        "matched": retrieval::matched_items(query, &hit.matched),
        "notation": hit.aliases.iter().map(|(alias, identifier)| format!("{alias} = {identifier}")).collect::<Vec<_>>(),
        "excerpt": hit.excerpt,
    })
}

/// The candidate notes for `query`: the distinct notes of the index's
/// ranked sections, then every `extra` note.
pub fn candidate_notes(
    db: &rusqlite::Connection,
    query: &Query,
    extra: &[String],
) -> Result<(Vec<String>, Vec<RecordKey>), String> {
    let (sections, records) = match query.fts_expression() {
        Some(expression) => retrieval::index_candidates(db, &expression, CANDIDATES)?,
        None => (Vec::new(), Vec::new()),
    };
    let mut paths: Vec<String> = Vec::new();
    for path in sections
        .into_iter()
        .map(|hit| hit.path)
        .chain(extra.iter().cloned())
    {
        if !paths.contains(&path) {
            paths.push(path);
        }
    }
    Ok((paths, records))
}

/// A research brief for a question: the notes, records and issues the
/// question's words and identifiers retrieve, with each note's recorded
/// assessments and rival analysis and the issues it references.
pub fn question_brief(
    inputs: &Inputs,
    db: &rusqlite::Connection,
    index_state: Value,
    question: &str,
    limit: usize,
) -> Result<Value, String> {
    let semantic = semantic_discovery(inputs, question)?;
    let graph = graph_discovery(inputs, question, None, &semantic)?;
    let query = Query::parse(question);
    let (paths, record_candidates) = candidate_notes(db, &query, &[])?;
    let scores = score_notes(inputs.root, &query, &paths);
    let total = query.items.len();
    let half = total.div_ceil(2).max(1);
    // A note whose own title covers at least half of the question (and two
    // items) is the investigation dedicated to it (#1644): it ranks before
    // long notes that touch the question in more paragraphs.
    let none = BTreeMap::new();
    let dedicated = |score: &NoteScore| {
        let covered = retrieval::coverage(&query.matched(&score.note.title, &none)).0;
        covered >= 2 && covered >= half
    };
    let mut ranked: Vec<(usize, usize, &NoteScore)> = scores
        .iter()
        .map(|score| {
            let best = score
                .paragraphs
                .iter()
                .map(ParagraphHit::covered)
                .max()
                .unwrap_or(0);
            let strong = score
                .paragraphs
                .iter()
                .filter(|hit| hit.covered() >= half)
                .count();
            (best, strong, score)
        })
        .filter(|(best, ..)| *best > 0)
        .collect();
    ranked.sort_by(|a, b| {
        dedicated(b.2)
            .cmp(&dedicated(a.2))
            .then(b.0.cmp(&a.0))
            .then(b.1.cmp(&a.1))
            .then_with(|| a.2.note.path.cmp(&b.2.note.path))
    });
    let mut note_out = Vec::new();
    let mut referenced: BTreeMap<u64, Vec<String>> = BTreeMap::new();
    let mut anchors: BTreeMap<String, (String, usize)> = BTreeMap::new();
    let mut changed_by: BTreeMap<u64, Vec<String>> = BTreeMap::new();
    let lookup = notes::Lookup::of_corpus(inputs.corpus);
    let mut titled_for: BTreeMap<u64, Vec<String>> = BTreeMap::new();
    for (best, strong, score) in &ranked {
        // The issue a matched note is titled for (`… (#1584)`).
        for number in retrieval::issue_references(&score.note.title) {
            let paths = titled_for.entry(number).or_default();
            if !paths.contains(&score.note.path) {
                paths.push(score.note.path.clone());
            }
        }
        let mut hits: Vec<&ParagraphHit> = score.paragraphs.iter().collect();
        hits.sort_by(|a, b| b.covered().cmp(&a.covered()).then(a.line.cmp(&b.line)));
        let strong_sections: BTreeSet<&str> = hits
            .iter()
            .filter(|hit| hit.covered() >= half)
            .map(|hit| hit.section.as_str())
            .collect();
        for section in &score.note.sections {
            let key = score.note.key(section);
            if !strong_sections.contains(key.as_str()) {
                continue;
            }
            for number in
                retrieval::issue_references(&format!("{}\n{}", section.heading, section.body))
            {
                let places = referenced.entry(number).or_default();
                if !places.contains(&key) {
                    places.push(key.clone());
                }
            }
            for link in lookup.links(section).0 {
                if link.kind == "statements" {
                    let entry = anchors.entry(link.id.clone()).or_insert((key.clone(), 0));
                    entry.1 += 1;
                }
            }
        }
        let mut history = retrieval::history(inputs.root, &score.note.path, 5);
        for change in &mut history {
            if let Some(number) = change["pull_request"].as_u64() {
                if let Some(issue) = inputs.issues.snapshot().and_then(|snapshot| {
                    snapshot
                        .issues
                        .iter()
                        .find(|issue| issue.get("number").and_then(Value::as_u64) == Some(number))
                }) {
                    change["title"] = issue.get("title").cloned().unwrap_or(Value::Null);
                    change["state"] = issue.get("state").cloned().unwrap_or(Value::Null);
                }
                let paths = changed_by.entry(number).or_default();
                if !paths.contains(&score.note.path) {
                    paths.push(score.note.path.clone());
                }
            }
        }
        note_out.push(json!({
            "path": score.note.path,
            "title": score.note.title,
            "note_date": retrieval::latest_date(&score.raw),
            "history": history,
            "best_coverage": [best, total],
            "paragraphs_with_half_or_more": strong,
            "best_paragraphs": hits.iter().map(|hit| paragraph_json(&query, hit)).collect::<Vec<_>>(),
            "assessments": assessment_sections(&score.note, &score.raw),
            "superseded_markers": superseded(&score.raw, &score.note.path),
        }));
    }
    let mut assessments: Vec<Value> = note_out
        .iter()
        .flat_map(|note| note["assessments"].as_array().cloned().unwrap_or_default())
        .collect();
    sort_assessments(&mut assessments);
    let records = record_hits(inputs, &query, &record_candidates, limit * 2);
    // Statements the best note sections name most often.
    let mut anchor_list: Vec<(String, String, usize)> = anchors
        .into_iter()
        .map(|(id, (section, count))| (id, section, count))
        .collect();
    anchor_list.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| a.0.cmp(&b.0)));
    let anchor_json: Vec<Value> = anchor_list
        .iter()
        .map(|(id, section, count)| {
            let mut reference = inputs.reference("statements", id);
            reference["named_by"] = json!(section);
            reference["mentions"] = json!(count);
            reference["formal_state"] = inputs.formal_state(id)["state"].clone();
            reference
        })
        .collect();
    let anchor_ids: BTreeSet<&str> = anchor_list.iter().map(|(id, ..)| id.as_str()).collect();
    let note_paths: Vec<String> = note_out
        .iter()
        .filter_map(|note| note["path"].as_str().map(str::to_owned))
        .collect();
    let (issues, issue_total) = question_issues(
        inputs,
        &query,
        &anchor_ids,
        &NoteLinks {
            referenced: &referenced,
            titled_for: &titled_for,
            changed_by: &changed_by,
        },
        &note_paths,
        limit,
    );
    let mut absent = Vec::new();
    if note_out.is_empty() {
        absent.push("notes: no note paragraph contains a query word".to_owned());
    }
    if assessments.is_empty() {
        absent.push("assessments: no judgment-headed section in the matched notes".to_owned());
    }
    match inputs.issues {
        Issues::Missing { .. } => {
            absent.push(format!("issues: unknown ({})", retrieval::MISSING_ISSUES))
        }
        Issues::Snapshot(_) if issues.is_empty() => {
            absent.push("issues: no snapshot item matched".into())
        }
        Issues::Snapshot(_) => {}
    }
    Ok(json!({
        "semantic_discovery": semantic,
        "evidence_graph": graph,
        "mode": "question",
        "matching_assessments": assessment_search::matches(inputs.corpus, question).map_err(|err| err.to_string())?,
        "current_assessments": crate::lifecycle::current(inputs.corpus, &anchor_list.iter().map(|(id,_,_)| id.clone()).collect()),
        "revision_impacts": crate::lifecycle::impacts(inputs.root, inputs.corpus, &anchor_list.iter().map(|(id,_,_)| id.clone()).collect())?,
        "boundary": BOUNDARY,
        "question": query,
        "identity": inputs.identity(),
        "index": index_state,
        "notes": {"boundary": notes::BOUNDARY, "ranked": note_out},
        "assessments": {
            "boundary": "judgment- and rival-headed sections of the matched notes, newest first; quoted, \
                         not reconciled, and not formal status",
            "sections": assessments,
        },
        "named_statements": anchor_json,
        "records": records,
        "referenced_issue_numbers": referenced_ranked(&referenced),
        "note_changed_by_pull_requests": changed_by,
        "issues": {"source": inputs.issues, "matches": issues, "matched_total": issue_total},
        "absent": absent,
    }))
}

/// Records among the index candidates whose prose covers query items, with
/// a statement's frontier state; best coverage first, then kind and id.
pub fn record_hits(
    inputs: &Inputs,
    query: &Query,
    candidates: &[(String, String)],
    _limit: usize,
) -> Vec<Value> {
    let none = BTreeMap::new();
    let mut scored: Vec<(usize, &str, &str, Vec<bool>)> = candidates
        .iter()
        .filter_map(|(kind, id)| {
            let record = inputs.corpus.get(kind, id)?;
            let matched = query.matched(&retrieval::record_prose(&record.fields), &none);
            let covered = retrieval::coverage(&matched).0;
            (query.content_coverage(&matched).0 > 0).then_some((
                covered,
                kind.as_str(),
                id.as_str(),
                matched,
            ))
        })
        .collect();
    scored.sort_by(|a, b| {
        b.0.cmp(&a.0)
            .then_with(|| a.1.cmp(b.1))
            .then_with(|| a.2.cmp(b.2))
    });
    scored
        .into_iter()
        .map(|(covered, kind, id, matched)| {
            let record = &inputs.corpus.get(kind, id).expect("scored record").fields;
            json!({
                "kind": kind,
                "id": id,
                "label": record.get("label"),
                "path": inputs.corpus.get(kind, id).map(|record| record.path.clone()),
                "coverage": [covered, query.items.len()],
                "matched": retrieval::matched_items(query, &matched),
                "substantial": query.substantial(&matched),
                "formal_state": (kind == "statements").then(|| inputs.formal_state(id)["state"].clone()),
                "outcome": record.get("outcome"),
                "date": record.get("date"),
            })
        })
        .collect()
}

/// Issue numbers referenced from matched note sections, most-referenced
/// first: `{number, sections}`.
fn referenced_ranked(referenced: &BTreeMap<u64, Vec<String>>) -> Vec<Value> {
    let mut ranked: Vec<(&u64, &Vec<String>)> = referenced.iter().collect();
    ranked.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then(a.0.cmp(b.0)));
    ranked
        .into_iter()
        .map(|(number, sections)| json!({"number": number, "sections": sections}))
        .collect()
}

/// How the matched notes point at snapshot items: issue numbers their
/// strong sections reference, numbers in their titles, and the PRs that
/// changed them.
struct NoteLinks<'a> {
    referenced: &'a BTreeMap<u64, Vec<String>>,
    titled_for: &'a BTreeMap<u64, Vec<String>>,
    changed_by: &'a BTreeMap<u64, Vec<String>>,
}

/// Snapshot items for a question, by evidence weight: referenced by number
/// from a matched note section, named in a matched note's title, or a PR
/// that changed a matched note (3 each), naming a matched note (2), naming a statement those notes name
/// (1), and lexical coverage of at least half the query (1). At most
/// All matches are returned, with the total.
fn question_issues(
    inputs: &Inputs,
    query: &Query,
    anchors: &BTreeSet<&str>,
    links: &NoteLinks,
    note_paths: &[String],
    _limit: usize,
) -> (Vec<Value>, usize) {
    let NoteLinks {
        referenced,
        titled_for,
        changed_by,
    } = links;
    let Some(snapshot) = inputs.issues.snapshot() else {
        return (Vec::new(), 0);
    };
    let lookup = notes::Lookup::of_corpus(inputs.corpus);
    let none = BTreeMap::new();
    let total = query.items.len();
    let mut out: Vec<(usize, usize, u64, Value)> = Vec::new();
    for issue in &snapshot.issues {
        let number = issue
            .get("number")
            .and_then(Value::as_u64)
            .unwrap_or_default();
        let mut reasons = Vec::new();
        let mut weight = 0;
        if let Some(places) = referenced.get(&number) {
            weight += 3;
            reasons.push(
                json!({"why": "referenced by number from a matched note section", "where": places}),
            );
        }
        if let Some(paths) = titled_for.get(&number) {
            weight += 3;
            reasons.push(json!({"why": "the issue a matched note is titled for", "notes": paths}));
        }
        if let Some(paths) = changed_by.get(&number) {
            weight += 3;
            reasons.push(
                json!({"why": "merged change to a matched note (git history)", "notes": paths}),
            );
        }
        let mut best: (usize, String, String, bool) = (0, String::new(), String::new(), false);
        let mut named = BTreeSet::new();
        let mut paths = BTreeSet::new();
        for (place, unit) in retrieval::issue_units(issue) {
            let matched = query.matched(&unit, &none);
            let covered = retrieval::coverage(&matched).0;
            if (query.substantial(&matched), covered) > (best.3, best.0) {
                best = (
                    covered,
                    place.clone(),
                    retrieval::excerpt(&unit, 240),
                    query.substantial(&matched),
                );
            }
            for path in note_paths {
                if unit.contains(path.as_str())
                    || unit.contains(path.rsplit('/').next().unwrap_or(path))
                {
                    paths.insert(path.clone());
                }
            }
            let section = notes::Section {
                anchor: String::new(),
                heading: String::new(),
                level: 0,
                line: 1,
                body: unit,
            };
            for link in lookup.links(&section).0 {
                if anchors.contains(link.id.as_str()) {
                    named.insert((link.id.clone(), place.clone()));
                }
            }
        }
        if !paths.is_empty() {
            weight += 2;
            reasons.push(json!({"why": "names a matched note", "notes": paths}));
        }
        let mut seen = BTreeSet::new();
        let named: Vec<Value> = named
            .into_iter()
            .filter(|(id, _)| seen.insert(id.clone()))
            .map(|(id, place)| {
                let mut reference = inputs.reference("statements", &id);
                reference["where"] = json!(place);
                reference
            })
            .collect();
        if !named.is_empty() {
            weight += 1;
            reasons
                .push(json!({"why": "names a statement the matched notes name", "records": named}));
        }
        if best.3 {
            weight += 1;
            reasons.push(json!({"why": "lexical", "where": best.1, "coverage": [best.0, total], "excerpt": best.2}));
        }
        if !reasons.is_empty() {
            let mut header = retrieval::issue_header(issue);
            header["reasons"] = json!(reasons);
            header["weight"] = json!(weight);
            header["best_coverage"] = json!([best.0, total]);
            retrieval::attach_successors(&mut header, issue, snapshot);
            out.push((weight, best.0, number, header));
        }
    }
    out.sort_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)).then(b.2.cmp(&a.2)));
    let matched = out.len();
    (out.into_iter().map(|(.., value)| value).collect(), matched)
}

fn clip(value: &Value, max: usize) -> String {
    retrieval::excerpt(&crate::pyfmt::text(value), max)
}

fn show(aliases: &Aliases, value: &Value) -> String {
    let id = value["id"].as_str().unwrap_or_default();
    match value["label"].as_str() {
        Some(label) if id.len() >= 8 => format!("{} [{}]", retrieval::excerpt(label, 90), &id[..8]),
        _ => aliases.show(id),
    }
}

fn more(lines: &mut Vec<String>, len: usize, limit: usize) {
    if len > limit {
        lines.push(format!("  … {} more (--json lists all)", len - limit));
    }
}

fn issue_source_line(source: &Value) -> String {
    match source["availability"].as_str() {
        Some("snapshot") => format!(
            "Issue snapshot: {} ({} items, {} PRs; captured {} by {}; closed items: {}; comments: {}{})",
            source["path"].as_str().unwrap_or_default(),
            source["items"],
            source["pull_requests"],
            source["captured_at"].as_str().unwrap_or("unknown"),
            source["captured_from"].as_str().unwrap_or_default(),
            if source["includes_closed"] == true {
                "included"
            } else {
                "NOT included"
            },
            if source["includes_comments"] == true {
                "included"
            } else {
                "not included"
            },
            if source["older_than_checkout"] == true {
                "; OLDER than the checkout's HEAD commit: later issue activity unknown"
            } else {
                ""
            }
        ),
        _ => format!("Issue snapshot: missing — {}", retrieval::MISSING_ISSUES),
    }
}

fn issue_lines(lines: &mut Vec<String>, issues: &Value, limit: usize) {
    lines.push(issue_source_line(&issues["source"]));
    let matches = issues["matches"].as_array().cloned().unwrap_or_default();
    for issue in matches.iter().take(limit) {
        let reasons: Vec<String> = issue["reasons"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|reason| {
                let mut why = reason["why"].as_str().unwrap_or_default().to_owned();
                if let Some(record) = reason.get("record") {
                    why.push_str(&format!(
                        " {}",
                        record["label"]
                            .as_str()
                            .map_or_else(|| clip(&record["id"], 40), |l| retrieval::excerpt(l, 50))
                    ));
                }
                if let Some(records) = reason["records"].as_array() {
                    let shown: Vec<String> =
                        records.iter().take(2).map(|r| clip(&r["id"], 8)).collect();
                    why.push_str(&format!(" ({})", shown.join(", ")));
                }
                if let Some(notes) = reason["notes"].as_array() {
                    why.push_str(&format!(" ({} notes)", notes.len()));
                }
                if let Some(coverage) = reason.get("coverage") {
                    why.push_str(&format!(" {}/{}", coverage[0], coverage[1]));
                }
                why
            })
            .collect();
        lines.push(format!(
            "  #{} [{} {}] {} — {}{}",
            issue["number"],
            issue["kind"].as_str().unwrap_or_default(),
            issue["state"].as_str().unwrap_or("unknown"),
            clip(&issue["title"], 80),
            reasons.join("; "),
            retrieval::successor_text(issue)
        ));
    }
    let total = issues["matched_total"]
        .as_u64()
        .map_or(matches.len(), |total| total as usize);
    more(lines, total, limit);
}

fn assessment_lines(lines: &mut Vec<String>, assessments: &Value, limit: usize) {
    let sections = assessments["sections"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    lines.push(format!(
        "Recorded assessments and rival analysis in notes ({}; quoted, not formal status):",
        sections.len()
    ));
    for entry in sections.iter().take(limit) {
        lines.push(format!(
            "  [{}] {} {} line {}: \"{}\"",
            entry["kind"].as_str().unwrap_or_default(),
            entry["date"].as_str().unwrap_or("undated"),
            entry["section"].as_str().unwrap_or_default(),
            entry["line"],
            clip(&entry["excerpt"], 220)
        ));
    }
    more(lines, sections.len(), limit);
}

fn identity_line(identity: &Value) -> String {
    format!(
        "Revision: {} ({}); corpus {}",
        identity["revision"]["commit"].as_str().unwrap_or("unknown"),
        identity["revision"]["committed_at"]
            .as_str()
            .unwrap_or("time unknown"),
        identity["input_identity"].as_str().unwrap_or_default()
    )
}

fn graph_lines(lines: &mut Vec<String>, graph: &Value, limit: usize) {
    let nodes = graph["expansion"]["nodes"].as_array();
    let edges = graph["expansion"]["edges"].as_array().map_or(0, Vec::len);
    lines.push(format!("Evidence graph: {} records, {edges} relationships (comparison unknown; explicit {} seeds, semantic {} seeds)",
        nodes.map_or(0, Vec::len), graph["lanes"]["explicit"]["seeds"].as_array().map_or(0, Vec::len),
        graph["lanes"]["semantic_candidates"]["seeds"].as_array().map_or(0, Vec::len)));
    for node in nodes.into_iter().flatten().take(limit) {
        lines.push(format!(
            "  {} — {}",
            node["key"].as_str().unwrap_or_default(),
            clip(&node["label"], 100)
        ));
    }
    more(lines, nodes.map_or(0, Vec::len), limit);
}

/// The text view of a brief: every entry with its record, note or issue
/// reference, at most `limit` per section.
pub fn format_brief(brief: &Value, aliases: &Aliases, limit: usize) -> String {
    format_brief_with(brief, aliases, limit, false)
}

/// [`format_brief`]; `downstream` lists every downstream-reassessment
/// consumer of a statement brief instead of the first few per revision.
pub fn format_brief_with(
    brief: &Value,
    aliases: &Aliases,
    limit: usize,
    downstream: bool,
) -> String {
    let focus: BTreeSet<String> = brief["statement"]["id"]
        .as_str()
        .map(str::to_owned)
        .into_iter()
        .collect();
    let mut lines = Vec::new();
    if brief["mode"] == "question" {
        let matches = brief["matching_assessments"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default();
        lines.push(assessment_search::render(
            brief["question"]["text"].as_str().unwrap_or_default(),
            matches,
            limit,
        ));
        if !brief["revision_impacts"]
            .as_array()
            .is_none_or(Vec::is_empty)
        {
            lines.push("The full brief includes revision impacts for statements referenced by the retrieved notes (--json).".to_owned());
        }
        graph_lines(&mut lines, &brief["evidence_graph"], limit);
    }
    let absent = brief["absent"].as_array().cloned().unwrap_or_default();
    if brief["mode"] == "question" {
        lines.push(format!(
            "Research brief (question): {}",
            brief["question"]["text"].as_str().unwrap_or_default()
        ));
        lines.push(identity_line(&brief["identity"]));
        lines.push(format!(
            "Index: {} {} ({})",
            brief["index"]["path"].as_str().unwrap_or_default(),
            if brief["index"]["rebuilt"] == true {
                "rebuilt for this query"
            } else {
                "reused (current)"
            },
            brief["index"]["digest"].as_str().unwrap_or_default()
        ));
        lines.push(format!("Boundary: {BOUNDARY}."));
        let ranked = brief["notes"]["ranked"]
            .as_array()
            .cloned()
            .unwrap_or_default();
        lines.push(format!(
            "Notes ({} matched; coverage = query items found in one paragraph):",
            ranked.len()
        ));
        for note in ranked.iter().take(limit) {
            lines.push(format!(
                "  {} — {} (latest date {}; best {}/{}, {} paragraphs ≥ half)",
                note["path"].as_str().unwrap_or_default(),
                clip(&note["title"], 80),
                note["note_date"].as_str().unwrap_or("none"),
                note["best_coverage"][0],
                note["best_coverage"][1],
                note["paragraphs_with_half_or_more"]
            ));
            for hit in note["best_paragraphs"]
                .as_array()
                .into_iter()
                .flatten()
                .take(2)
            {
                lines.push(format!(
                    "    {} line {} [{}/{}]: \"{}\"",
                    hit["section"].as_str().unwrap_or_default(),
                    hit["line"],
                    hit["coverage"][0],
                    hit["coverage"][1],
                    clip(&hit["excerpt"], 200)
                ));
            }
            for entry in note["assessments"]
                .as_array()
                .into_iter()
                .flatten()
                .filter(|a| a["kind"] == "assessment")
                .take(2)
            {
                lines.push(format!(
                    "    assessment {} line {}: \"{}\"",
                    entry["section"].as_str().unwrap_or_default(),
                    entry["line"],
                    clip(&entry["excerpt"], 240)
                ));
            }
            let changes: Vec<String> = note["history"]
                .as_array()
                .into_iter()
                .flatten()
                .take(3)
                .map(|change| match change["pull_request"].as_u64() {
                    Some(number) => format!(
                        "{} #{number}{}",
                        change["date"].as_str().unwrap_or_default(),
                        change["title"]
                            .as_str()
                            .map(|title| format!(" \"{}\"", retrieval::excerpt(title, 70)))
                            .unwrap_or_default()
                    ),
                    None => format!(
                        "{} {}",
                        change["date"].as_str().unwrap_or_default(),
                        change["commit"].as_str().unwrap_or_default()
                    ),
                })
                .collect();
            if !changes.is_empty() {
                lines.push(format!(
                    "    last changed (git first-parent merges, newest first): {}",
                    changes.join(", ")
                ));
            }
            for marker in note["superseded_markers"]
                .as_array()
                .into_iter()
                .flatten()
                .take(2)
            {
                lines.push(format!(
                    "    superseded/retired marker {}: \"{}\"",
                    marker["location"].as_str().unwrap_or_default(),
                    clip(&marker["text"], 160)
                ));
            }
        }
        more(&mut lines, ranked.len(), limit);
        let named = brief["named_statements"]
            .as_array()
            .cloned()
            .unwrap_or_default();
        lines.push(format!(
            "Statements the best note sections name ({}):",
            named.len()
        ));
        for entry in named.iter().take(limit) {
            lines.push(format!(
                "  {} — frontier: {}; named {}× in {}",
                show(aliases, entry),
                entry["formal_state"].as_str().unwrap_or_default(),
                entry["mentions"],
                entry["named_by"].as_str().unwrap_or_default()
            ));
        }
        more(&mut lines, named.len(), limit);
        let records = brief["records"].as_array().cloned().unwrap_or_default();
        lines.push(format!("Records by prose coverage ({}):", records.len()));
        for record in records.iter().take(limit) {
            lines.push(format!(
                "  {} {} [{}/{}]{}",
                record["kind"].as_str().unwrap_or_default(),
                show(aliases, record),
                record["coverage"][0],
                record["coverage"][1],
                record["formal_state"]
                    .as_str()
                    .map(|state| format!(" frontier: {state}"))
                    .unwrap_or_default()
            ));
        }
        more(&mut lines, records.len(), limit);
        let referenced: Vec<String> = brief["referenced_issue_numbers"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|entry| {
                format!(
                    "#{} ({})",
                    entry["number"],
                    entry["sections"].as_array().map_or(0, Vec::len)
                )
            })
            .collect();
        lines.push(format!(
            "Issue numbers referenced by the matched note sections (sections): {}{}",
            if referenced.is_empty() {
                "none".to_owned()
            } else {
                referenced
                    .iter()
                    .take(limit * 3)
                    .cloned()
                    .collect::<Vec<_>>()
                    .join(", ")
            },
            if referenced.len() > limit * 3 {
                format!(" … {} more", referenced.len() - limit * 3)
            } else {
                String::new()
            }
        ));
        issue_lines(&mut lines, &brief["issues"], limit);
    } else {
        let statement = &brief["statement"];
        lines.push(format!(
            "Research brief: {} [{}]{}",
            statement["label"].as_str().unwrap_or_default(),
            statement["id"].as_str().unwrap_or_default(),
            statement["legacy_id"]
                .as_str()
                .map(|legacy| format!(" ({legacy})"))
                .unwrap_or_default()
        ));
        if let Some(requested) = brief["requested"].as_object() {
            lines.push(format!(
                "Requested {} {}; this brief is of its conclusion.",
                requested
                    .get("kind")
                    .and_then(Value::as_str)
                    .unwrap_or_default(),
                aliases.show(
                    requested
                        .get("id")
                        .and_then(Value::as_str)
                        .unwrap_or_default()
                )
            ));
        }
        if let Some(path) = statement["path"].as_str() {
            lines.push(format!("Record: {path}"));
        }
        lines.push(clip(&statement["paraphrase"], 400));
        lines.push(format!(
            "Lean: {}",
            statement["lean_declaration"].as_str().unwrap_or("none")
        ));
        lines.push(identity_line(&brief["identity"]));
        lines.push(format!("Boundary: {BOUNDARY}."));
        let formal = &brief["formal_status"];
        lines.push(format!(
            "Formal status (frontier, root {}): {}{}; established: {} (a closure is not establishment); reaches root: {}; open leaf on {} of {} root routes",
            brief["identity"]["frontier_root"].as_str().map_or_else(|| "none".into(), |root| aliases.show(root)),
            formal["state"].as_str().unwrap_or_default(),
            formal["closure"].as_str().map(|closure| format!(" ({closure})")).or_else(|| formal["frontier_status"].as_str().map(|s| format!(" ({s})"))).unwrap_or_default(),
            formal["established"],
            formal["reaches_root"],
            formal["routes"]["open_leaf_on"],
            formal["routes"]["root_routes"]
        ));
        for reading in formal["reading"].as_array().into_iter().flatten() {
            lines.push(aliases.humanize(reading.as_str().unwrap_or_default()));
        }
        let senses: Vec<String> = brief["senses"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|sense| {
                format!(
                    "{}: {}",
                    sense["term"].as_str().unwrap_or_default(),
                    crate::pyfmt::text(&sense["senses"])
                )
            })
            .collect();
        if !senses.is_empty() {
            lines.push(format!("Senses: {}", senses.join("; ")));
        }
        // The statement's own links in full; what is reachable only through
        // its claims, arguments and disambiguations is counted (--json).
        for (name, linked, all) in [
            ("Definitions", "linked_definitions", "definitions"),
            (
                "Disambiguations",
                "linked_disambiguations",
                "disambiguations",
            ),
        ] {
            let own: Vec<String> = brief[linked]
                .as_array()
                .into_iter()
                .flatten()
                .map(|d| show(aliases, d))
                .collect();
            let reachable = brief[all]
                .as_array()
                .map_or(0, Vec::len)
                .saturating_sub(own.len());
            lines.push(format!(
                "{name} linked by the statement ({}): {}{}",
                own.len(),
                if own.is_empty() {
                    "none".into()
                } else {
                    own.join(", ")
                },
                if reachable > 0 {
                    format!(
                        "; {reachable} more reachable only through its claims, arguments and \
                         disambiguations (--json)"
                    )
                } else {
                    String::new()
                }
            ));
        }
        let concluding = brief["arguments"]["concluding"]
            .as_array()
            .cloned()
            .unwrap_or_default();
        lines.push(format!("Arguments concluding it ({}):", concluding.len()));
        for argument in concluding.iter().take(limit) {
            let open: Vec<String> = argument["unestablished_premises"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|id| aliases.show(id.as_str().unwrap_or_default()))
                .collect();
            let results: Vec<String> = argument["results"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|result| {
                    format!(
                        "{}{}",
                        result["id"]
                            .as_str()
                            .unwrap_or_default()
                            .get(..8)
                            .unwrap_or_default(),
                        result["transcription"]
                            .as_str()
                            .map(|kind| format!(" ({kind})"))
                            .unwrap_or_default()
                    )
                })
                .collect();
            lines.push(format!(
                "  {} — {}; results: {}; unestablished premises: {}",
                show(aliases, argument),
                argument["reading"].as_str().unwrap_or_default(),
                if results.is_empty() {
                    "none".into()
                } else {
                    results.join(", ")
                },
                if open.is_empty() {
                    "none".into()
                } else {
                    open.join(", ")
                }
            ));
        }
        more(&mut lines, concluding.len(), limit);
        let premise_of = brief["arguments"]["premise_of"]
            .as_array()
            .cloned()
            .unwrap_or_default();
        lines.push(format!(
            "Used as a premise by {} arguments",
            premise_of.len()
        ));
        let rivals = brief["rivals"].as_array().cloned().unwrap_or_default();
        lines.push(format!(
            "Rivals, objections and refutations ({}):",
            rivals.len()
        ));
        for rival in rivals.iter().take(limit) {
            let refuted: Vec<String> = rival["rival_refuted_by"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|r| {
                    let open = r["unestablished_premises"].as_array().map_or(0, Vec::len);
                    if r["counted"] == true && open == 0 {
                        format!("{} (counted)", show(aliases, &r["by"]))
                    } else {
                        format!(
                            "{} (NOT counted: conditional on {open} unestablished premise(s))",
                            show(aliases, &r["by"])
                        )
                    }
                })
                .collect();
            lines.push(format!(
                "  {} {} ({}){}{} [{}]",
                rival["predicate"].as_str().unwrap_or_default(),
                show(aliases, &rival["other"]),
                rival["direction"].as_str().unwrap_or_default(),
                rival["other_state"]
                    .as_str()
                    .map(|state| format!("; frontier: {state}"))
                    .unwrap_or_default(),
                if refuted.is_empty() {
                    String::new()
                } else {
                    format!(
                        "; recorded refutations of the rival: {}",
                        refuted.join(", ")
                    )
                },
                rival["relation"]
                    .as_str()
                    .unwrap_or_default()
                    .get(..8)
                    .unwrap_or_default()
            ));
        }
        more(&mut lines, rivals.len(), limit);
        let strength = brief["strength_and_equivalence"]
            .as_array()
            .cloned()
            .unwrap_or_default();
        lines.push(format!(
            "Strength orders and equivalences ({}):",
            strength.len()
        ));
        for entry in strength.iter().take(limit) {
            lines.push(format!(
                "  {} {} ({})",
                entry["predicate"].as_str().unwrap_or_default(),
                show(aliases, &entry["other"]),
                entry["direction"].as_str().unwrap_or_default()
            ));
        }
        more(&mut lines, strength.len(), limit);
        let current = brief["current_assessments"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default();
        if !current.is_empty() {
            lines.push(format!(
                "Current recorded assessments ({}; each belongs to the attempt it names):",
                current.len()
            ));
            lines.extend(
                crate::lifecycle::assessment_lines(current, &focus)
                    .iter()
                    .map(|line| aliases.humanize(line)),
            );
        }
        let attempts = brief["attempts"].as_array().cloned().unwrap_or_default();
        lines.push(format!("Attempts ({}, newest first):", attempts.len()));
        for attempt in attempts.iter().take(limit) {
            lines.push(format!(
                "  {} {} {} {}: {}",
                attempt["date"].as_str().unwrap_or("undated"),
                attempt["kind"].as_str().unwrap_or_default(),
                attempt["outcome"].as_str().unwrap_or_default(),
                attempt["id"]
                    .as_str()
                    .unwrap_or_default()
                    .get(..8)
                    .unwrap_or_default(),
                clip(&attempt["summary"], 200)
            ));
            for worker in attempt["workers"].as_array().into_iter().flatten() {
                lines.push(format!("    worker: {}", crate::workers::line(worker)));
            }
        }
        more(&mut lines, attempts.len(), limit);
        let sections = brief["notes"]["sections"]
            .as_array()
            .cloned()
            .unwrap_or_default();
        lines.push(format!(
            "Note sections naming the target or its arguments ({}; {}):",
            sections.len(),
            notes::BOUNDARY
        ));
        for section in sections.iter().take(limit) {
            lines.push(format!(
                "  {} line {} ({}): {}",
                section["section"].as_str().unwrap_or_default(),
                section["line"],
                section["note_date"].as_str().unwrap_or("undated"),
                crate::pyfmt::text(&section["mentions"])
            ));
        }
        more(&mut lines, sections.len(), limit);
        assessment_lines(&mut lines, &brief["assessments"], limit);
        issue_lines(&mut lines, &brief["issues"], limit);
        let related: Vec<String> = brief["related"]
            .as_array()
            .into_iter()
            .flatten()
            .take(limit)
            .map(|r| show(aliases, r))
            .collect();
        lines.push(format!(
            "Related statements (truth related): {}",
            if related.is_empty() {
                "none".into()
            } else {
                related.join("; ")
            }
        ));
    }
    lines.push(format!(
        "Not recorded / unknown:{}",
        if absent.is_empty() {
            " nothing reported absent"
        } else {
            ""
        }
    ));
    for entry in &absent {
        lines.push(format!("  - {}", entry.as_str().unwrap_or_default()));
    }
    if brief["mode"] != "question" {
        if let Some(id) = brief["statement"]["id"].as_str() {
            lines.push(format!(
                "Compare the support routes and their shared premises: truth synthesis {id}"
            ));
        }
        graph_lines(&mut lines, &brief["evidence_graph"], limit);
        let impacts = brief["revision_impacts"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default();
        if !impacts.is_empty() {
            lines.push(format!(
                "Downstream reassessment ({} declared revisions reach this statement; consumers are potential uses, not invalidations):",
                impacts.len()
            ));
            lines.extend(
                crate::lifecycle::impact_lines(
                    impacts,
                    &focus,
                    (!downstream).then_some(crate::lifecycle::DOWNSTREAM_SHOWN),
                )
                .iter()
                .map(|line| aliases.humanize(line)),
            );
        }
    }
    lines.join("\n")
}
