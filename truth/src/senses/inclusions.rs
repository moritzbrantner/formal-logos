//! Definitional inclusion between senses of one term (#2212).
//!
//! A sense whose Lean declaration is defined from another sense's declaration
//! (its value, unfolded through project definitions, reaches that constant)
//! is linked together with it: under the convention of #1376 ("Which senses
//! a statement links", docs/corpus-model.md) every statement whose bound type
//! reaches the first constant also links the second sense. Lean decides both
//! facts the checker needs: `scripts/SenseInclusions.lean` reports, for each
//! sense declaration, the other sense declarations its value reaches, and for
//! each statement declaration that links a sense of a disambiguation with two
//! or more declared senses, the sense constants it states (`direct`,
//! unfolding stops at sense constants), those it states outside negative
//! positions (`positive`) and those it reaches at all (`reached`, read by the
//! used-sense rule of the owner decision of 2026-12-03, #2352). [`build`]
//! keeps what the corpus can use and writes it, with the source text of every
//! unfolded declaration as its identity, to the generated
//! `corpus/sense-inclusions.json` (`truth senses inclusions --write`).
//!
//! `truth check` reads the file offline ([`load`]). An entry is stale when the
//! exporter, the toolchain or the Lake manifest changed, or when the source
//! text of a declaration it unfolded changed; `truth check` then fails and
//! names it. Absence from the filtered reach lists is evidence only when the
//! exported candidates match the current corpus. How the checker uses the
//! data is in `senses::argument_term_senses`.

use crate::{Record as Entry, sha256::sha256_hex};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fs,
    path::Path,
};

/// The generated file, relative to the checkout.
pub const FILE: &str = "corpus/sense-inclusions.json";
/// The Lean exporter.
pub const TOOL: &str = "scripts/SenseInclusions.lean";
/// The module the exporter imports: every library module, not the Challenges.
pub const ROOT_MODULE: &str = "TruthCore";
/// The command that regenerates the file.
pub const REGENERATE: &str = "lake build && truth senses inclusions --write";
/// Inputs every entry depends on besides the declarations it unfolded.
const GLOBAL_INPUTS: &[&str] = &[TOOL, "lean-toolchain", "lake-manifest.json"];

/// The source text of one unfolded declaration: located by its first line,
/// so that edits elsewhere in the file (which move it) leave it fresh.
#[derive(Clone, Debug, PartialEq)]
pub struct Span {
    pub file: String,
    pub first: String,
    pub lines: usize,
    pub sha256: String,
}

/// A sense declaration that reaches other sense declarations of its
/// disambiguation.
#[derive(Clone, Debug, PartialEq)]
pub struct Inclusion {
    pub reaches: Vec<String>,
    pub unfolded: Vec<String>,
}

/// The sense constants a statement declaration states and reaches, among
/// the sense declarations the statement links.
#[derive(Clone, Debug, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct RecordReach {
    /// Sorted sense declarations selected by `candidate_records`. Older
    /// exports do not attest which candidates they looked for.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub candidates: Option<Vec<String>>,
    /// Reached with unfolding stopped at sense constants.
    pub direct: Vec<String>,
    /// The same, outside negative positions.
    pub positive: Vec<String>,
    /// Reached at all: `direct` together with every sense constant the
    /// values of those reach when unfolded transitively (binder types and
    /// negative positions included). The used-sense rule reads it. Absent in
    /// schema 2.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reached: Option<Vec<String>>,
    /// The explicit binders of the declaration's type whose type ends in
    /// `Prop`: free predicate parameters. Untagged, they keep every linked
    /// sense used (the reading is unknown). Absent in schema 2.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub binders: Option<Vec<String>>,
    pub unfolded: Vec<String>,
}

/// The generated file.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Data {
    /// `sha256:` of the exporter, `lean-toolchain` and `lake-manifest.json`.
    pub inputs: String,
    pub spans: BTreeMap<String, Span>,
    /// Source file -> `sha256` of its context lines ([`context_hash`]).
    pub contexts: BTreeMap<String, String>,
    pub inclusions: BTreeMap<String, Inclusion>,
    pub records: BTreeMap<String, RecordReach>,
    /// The fillings of every `neutral_parameters` marker (#2380), keyed by
    /// [`neutral_key`]. Absent before schema 4.
    pub neutral: BTreeMap<String, NeutralFillings>,
}

/// One filling of a marked binder in a result theorem's type (#2380).
#[derive(Clone, Debug, Default, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Filling {
    pub theorem: String,
    /// The filler as Lean prints it; absent for a partial filling.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub filler: Option<String>,
    /// The filler is a binder of the theorem itself.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub variable: bool,
    /// The declaration is applied to too few arguments, or occurs unapplied:
    /// the filler is not visible.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub partial: bool,
    /// The sense declarations of the marker's term the filler reaches.
    #[serde(default)]
    pub reaches: Vec<String>,
}

/// The fillings of one `neutral_parameters` marker (#2380): what the
/// used-sense rule needs to decide whether the marker counts.
#[derive(Clone, Debug, Default, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct NeutralFillings {
    pub term: String,
    pub declaration: String,
    pub parameter: String,
    /// The sense declarations of the term the reaches were filtered by
    /// (attested: a changed sense set leaves the entry unused).
    pub senses: Vec<String>,
    /// The result theorems scanned: those whose argument lists a statement
    /// with the declaration (attested like `candidates`).
    pub theorems: Vec<String>,
    /// Those of `senses` the declaration's own type reaches.
    pub own: Vec<String>,
    pub fillings: Vec<Filling>,
    /// Why the fillings could not be read (unknown declaration or theorem,
    /// no such binder).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub blocked: Option<String>,
    /// The declaration, the theorems and the definitions read.
    pub unfolded: Vec<String>,
}

/// The key of a marker's entry in the generated file.
pub fn neutral_key(term: &str, declaration: &str, parameter: &str) -> String {
    format!("{declaration} {parameter} {term}")
}

/// What the current corpus asks of a marker's entry: the term's sense
/// declarations and the result theorems that bind the declaration.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct MarkerInput {
    pub senses: Vec<String>,
    pub theorems: Vec<String>,
}

/// `(term, declaration, parameter)` of a `neutral_parameters` marker.
pub type MarkerKey = (String, String, String);

/// Every `neutral_parameters` marker of the corpus with its [`MarkerInput`]:
/// the sense declarations of the marker's term (retired senses included, so
/// that a retirement leaves the entry valid; only more senses can fail a
/// filling) and the theorems of the results whose argument lists, as
/// conclusion, premise or commitment, a statement whose `lean_declaration`
/// is the marked declaration: the theorems bind-check binds such a
/// statement in. Malformed markers (which `truth check` rejects) are skipped.
pub fn marker_inputs(
    disambiguations: &[&Entry],
    statements: &[&Entry],
    arguments: &[&Entry],
    results: &[&Entry],
) -> BTreeMap<MarkerKey, MarkerInput> {
    let text = |entry: &Entry, key: &str| -> String {
        entry
            .fields
            .get(key)
            .and_then(Value::as_str)
            .unwrap_or_default()
            .to_owned()
    };
    let mut term_senses: HashMap<String, BTreeSet<String>> = HashMap::new();
    let mut markers: BTreeSet<MarkerKey> = BTreeSet::new();
    for disambiguation in disambiguations {
        let term = text(disambiguation, "term_label");
        term_senses.entry(term.clone()).or_default().extend(
            senses(disambiguation)
                .filter_map(declaration)
                .map(str::to_owned),
        );
        for marker in disambiguation
            .fields
            .get("neutral_parameters")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            let field = |key| marker.get(key).and_then(Value::as_str);
            if let (Some(decl), Some(parameter)) = (field("declaration"), field("parameter")) {
                markers.insert((term.clone(), decl.to_owned(), parameter.to_owned()));
            }
        }
    }
    if markers.is_empty() {
        return BTreeMap::new();
    }
    let marked: HashSet<&str> = markers.iter().map(|(_, decl, _)| decl.as_str()).collect();
    let mut statement_declaration: HashMap<String, String> = HashMap::new();
    for statement in statements {
        let decl = text(statement, "lean_declaration");
        if marked.contains(decl.as_str()) {
            statement_declaration.insert(text(statement, "id"), decl);
        }
    }
    let mut argument_declarations: HashMap<String, BTreeSet<String>> = HashMap::new();
    for argument in arguments {
        let ids = argument
            .fields
            .get("conclusion_statement_id")
            .into_iter()
            .chain(
                ["premise_statement_ids", "commitment_statement_ids"]
                    .iter()
                    .filter_map(|key| argument.fields.get(*key).and_then(Value::as_array))
                    .flatten(),
            )
            .filter_map(Value::as_str);
        for id in ids {
            if let Some(decl) = statement_declaration.get(id) {
                argument_declarations
                    .entry(text(argument, "id"))
                    .or_default()
                    .insert(decl.clone());
            }
        }
    }
    let mut theorems: HashMap<String, BTreeSet<String>> = HashMap::new();
    for result in results {
        let theorem = text(result, "theorem");
        if theorem.is_empty() {
            continue;
        }
        for decl in argument_declarations
            .get(&text(result, "argument_id"))
            .into_iter()
            .flatten()
        {
            theorems
                .entry(decl.clone())
                .or_default()
                .insert(theorem.clone());
        }
    }
    markers
        .into_iter()
        .map(|key| {
            let input = MarkerInput {
                senses: term_senses
                    .get(&key.0)
                    .into_iter()
                    .flatten()
                    .cloned()
                    .collect(),
                theorems: theorems
                    .get(&key.1)
                    .into_iter()
                    .flatten()
                    .cloned()
                    .collect(),
            };
            (key, input)
        })
        .collect()
}

/// Whether a marker counts for the used-sense rule (#2380): `Ok` only when
/// its fresh entry was exported for the current sense set and result
/// theorems, at least one result binds the declaration, and every filling is a theorem variable or reaches no sense
/// declaration of the term that the declaration's own type does not reach.
/// `Err` says why the binder stays open (the link stays used).
pub fn judge(
    entry: Option<&NeutralFillings>,
    stale: bool,
    current: &MarkerInput,
) -> Result<(), String> {
    let Some(entry) = entry else {
        return Err(format!(
            "no fillings recorded in {FILE} (run `{REGENERATE}`)"
        ));
    };
    if stale {
        return Err(format!("its entry in {FILE} is stale (run `{REGENERATE}`)"));
    }
    if entry.theorems != current.theorems {
        return Err(format!(
            "the results binding {} changed since {FILE} was written (run `{REGENERATE}`)",
            entry.declaration
        ));
    }
    if entry.senses != current.senses {
        return Err(format!(
            "the sense declarations of {} changed since {FILE} was written (run `{REGENERATE}`)",
            entry.term
        ));
    }
    // No bound result: no filling shows the marker holds, and a statement
    // with the declaration may still sit in an argument without a verified
    // result, so the marker does not count (the conservative fallback).
    if entry.theorems.is_empty() {
        return Err(format!(
            "no result binds {}, so no filling shows the binder is neutral",
            entry.declaration
        ));
    }
    if let Some(reason) = &entry.blocked {
        return Err(format!("its fillings could not be read: {reason}"));
    }
    let own: HashSet<&str> = entry.own.iter().map(String::as_str).collect();
    for filling in &entry.fillings {
        if filling.partial {
            return Err(format!(
                "{} applies {} without a visible {} (partial application)",
                filling.theorem, entry.declaration, entry.parameter
            ));
        }
        if filling.variable {
            continue;
        }
        let beyond: Vec<&str> = filling
            .reaches
            .iter()
            .map(String::as_str)
            .filter(|sense| !own.contains(sense))
            .collect();
        if !beyond.is_empty() {
            return Err(format!(
                "{} fills {} with `{}`, which reaches {} beyond the declaration's own type",
                filling.theorem,
                entry.parameter,
                filling.filler.as_deref().unwrap_or_default(),
                beyond.join(", ")
            ));
        }
    }
    Ok(())
}

fn senses(disambiguation: &Entry) -> impl Iterator<Item = &Value> {
    disambiguation
        .fields
        .get("senses")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
}

fn declaration(sense: &Value) -> Option<&str> {
    sense
        .get("lean_declaration")
        .and_then(Value::as_str)
        .filter(|name| !name.is_empty())
}

fn strings(value: &Value, key: &str) -> Vec<String> {
    value
        .get(key)
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .map(str::to_owned)
        .collect()
}

/// Every sense declaration (retired senses included, so that the file does
/// not change when a sense is retired), sorted.
pub fn sense_constants<'a>(disambiguations: impl IntoIterator<Item = &'a Entry>) -> Vec<String> {
    disambiguations
        .into_iter()
        .flat_map(senses)
        .filter_map(declaration)
        .map(str::to_owned)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

/// Definition id -> (disambiguation id, sense declaration) of every sense
/// with a declaration (retired senses included, so that a retirement does
/// not change the file and `truth senses report` can re-activate one).
fn sense_declarations<'a>(
    disambiguations: &[&'a Entry],
) -> HashMap<&'a str, Vec<(&'a str, &'a str)>> {
    let mut by_definition: HashMap<&str, Vec<(&str, &str)>> = HashMap::new();
    for disambiguation in disambiguations {
        let id = disambiguation
            .fields
            .get("id")
            .and_then(Value::as_str)
            .unwrap_or_default();
        for sense in senses(disambiguation) {
            let (Some(definition), Some(decl)) = (
                sense.get("definition_id").and_then(Value::as_str),
                declaration(sense),
            ) else {
                continue;
            };
            by_definition
                .entry(definition)
                .or_default()
                .push((id, decl));
        }
    }
    by_definition
}

/// Statement declarations whose statement links a sense (with a
/// declaration) of a disambiguation with at least two such senses: the
/// records the checker reads, against an inclusion and for the used-sense
/// rule, with the sense declarations of those disambiguations they link.
pub(crate) fn candidate_records<'a>(
    disambiguations: &[&'a Entry],
    statements: &[&'a Entry],
) -> BTreeMap<&'a str, BTreeSet<&'a str>> {
    let by_definition = sense_declarations(disambiguations);
    let mut declared: HashMap<&str, BTreeSet<&str>> = HashMap::new();
    for pairs in by_definition.values() {
        for &(disambiguation, decl) in pairs {
            declared.entry(disambiguation).or_default().insert(decl);
        }
    }
    let mut records: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for statement in statements {
        let Some(decl) = statement
            .fields
            .get("lean_declaration")
            .and_then(Value::as_str)
        else {
            continue;
        };
        let mut per_record: HashMap<&str, BTreeSet<&str>> = HashMap::new();
        for definition in statement
            .fields
            .get("definition_ids")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
        {
            for (disambiguation, sense_decl) in by_definition.get(definition).into_iter().flatten()
            {
                per_record
                    .entry(disambiguation)
                    .or_default()
                    .insert(sense_decl);
            }
        }
        for (disambiguation, linked) in per_record {
            if declared
                .get(disambiguation)
                .is_some_and(|all| all.len() > 1)
            {
                records.entry(decl).or_default().extend(linked);
            }
        }
    }
    records
}

/// The exporter input.
pub fn tool_input(
    disambiguations: &[&Entry],
    statements: &[&Entry],
    arguments: &[&Entry],
    results: &[&Entry],
) -> String {
    let records: Vec<&str> = candidate_records(disambiguations, statements)
        .into_keys()
        .collect();
    // One entry per marked binder: the theorems depend on the declaration
    // only; [`build`] filters the reaches by each marker's term.
    let neutral: BTreeMap<(String, String), Vec<String>> =
        marker_inputs(disambiguations, statements, arguments, results)
            .into_iter()
            .map(|((_, decl, parameter), input)| ((decl, parameter), input.theorems))
            .collect();
    let neutral: Vec<Value> = neutral
        .into_iter()
        .map(|((declaration, parameter), theorems)| {
            json!({"declaration": declaration, "parameter": parameter, "theorems": theorems})
        })
        .collect();
    json!({"root_module": ROOT_MODULE,
           "sense_constants": sense_constants(disambiguations.iter().copied()),
           "records": records,
           "neutral": neutral})
    .to_string()
}

/// Fails unless `lake build --no-build TruthCore` reports every target up
/// to date: the exporter reads .olean files, and a build older than the
/// sources must not be written as fresh.
pub fn build_up_to_date(root: &Path) -> Result<(), String> {
    let status = std::process::Command::new("lake")
        .args(["build", "--no-build", ROOT_MODULE])
        .current_dir(root)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .map_err(|error| format!("senses inclusions needs `lake` on PATH: {error}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!(
            "the Lean build is not up to date (`lake build --no-build {ROOT_MODULE}` failed); run `lake build` before `truth senses inclusions`"
        ))
    }
}

/// Keywords of the lines outside declarations that change how a module's
/// declarations elaborate.
const CONTEXT_KEYWORDS: &[&str] = &[
    "variable",
    "universe",
    "open",
    "namespace",
    "section",
    "noncomputable",
    "end",
    "set_option",
    "attribute",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "macro",
    "macro_rules",
    "syntax",
    "local",
    "scoped",
    "export",
    "include",
    "omit",
    "import",
    "public",
];

/// The `sha256` of a module's context lines: every line that starts (at
/// column 0) with one of [`CONTEXT_KEYWORDS`], with its indented
/// continuation lines. Comments and declarations do not count, so a comment
/// edit leaves it unchanged while `variable {World : Type u}` becoming
/// `{World : Type}` changes it.
pub fn context_hash(text: &str) -> String {
    let mut kept = Vec::new();
    let mut continuing = false;
    for line in text.lines() {
        let indented = line.starts_with(char::is_whitespace);
        if continuing && indented && !line.trim().is_empty() {
            kept.push(line);
            continue;
        }
        let word = line
            .split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .next();
        continuing = !indented && word.is_some_and(|word| CONTEXT_KEYWORDS.contains(&word));
        if continuing {
            kept.push(line);
        }
    }
    sha256_hex(kept.join("\n").as_bytes())
}

/// Runs `scripts/SenseInclusions.lean` (after `lake build`).
pub fn run_tool(root: &Path, input: &str) -> Result<Vec<Value>, String> {
    crate::bind_check::run_exporter(root, TOOL, input, "senses inclusions")
}

/// The digest of the exporter, the toolchain and the Lake manifest.
pub fn inputs(root: &Path) -> String {
    let lines: String = GLOBAL_INPUTS
        .iter()
        .map(|path| {
            let hash = fs::read(root.join(path))
                .map_or_else(|_| "missing".to_owned(), |bytes| sha256_hex(&bytes));
            format!("{path}\0{hash}\n")
        })
        .collect();
    format!("sha256:{}", sha256_hex(lines.as_bytes()))
}

fn span_text(lines: &[&str]) -> String {
    lines.join("\n")
}

/// The span of the source lines `start..=end` (1-based) of `module`.
pub fn span(root: &Path, module: &str, start: usize, end: usize) -> Result<Span, String> {
    let file = format!("{}.lean", module.replace('.', "/"));
    let text = fs::read_to_string(root.join(&file)).map_err(|error| format!("{file}: {error}"))?;
    let lines: Vec<&str> = text.lines().collect();
    if start == 0 || end < start || end > lines.len() {
        return Err(format!(
            "{file}: lines {start}-{end} are out of range; run `lake build` before `truth senses inclusions`"
        ));
    }
    let body = &lines[start - 1..end];
    Ok(Span {
        file,
        first: body[0].to_owned(),
        lines: body.len(),
        sha256: sha256_hex(span_text(body).as_bytes()),
    })
}

/// Whether the span's text still occurs in its file.
fn span_fresh(root: &Path, span: &Span, files: &mut HashMap<String, Option<String>>) -> bool {
    let text = files
        .entry(span.file.clone())
        .or_insert_with(|| fs::read_to_string(root.join(&span.file)).ok());
    let Some(text) = text else {
        return false;
    };
    let lines: Vec<&str> = text.lines().collect();
    (0..lines.len()).any(|i| {
        lines[i] == span.first
            && i + span.lines <= lines.len()
            && sha256_hex(span_text(&lines[i..i + span.lines]).as_bytes()) == span.sha256
    })
}

/// The data of the exporter output `described`: the inclusions within one
/// disambiguation, and the reach of every candidate statement declaration
/// ([`candidate_records`]).
pub fn build(
    root: &Path,
    disambiguations: &[&Entry],
    statements: &[&Entry],
    arguments: &[&Entry],
    results: &[&Entry],
    described: &[Value],
) -> Result<Data, String> {
    let mut partners: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for disambiguation in disambiguations {
        let declarations: BTreeSet<&str> = senses(disambiguation).filter_map(declaration).collect();
        for &own in &declarations {
            partners
                .entry(own)
                .or_default()
                .extend(declarations.iter().filter(|&&other| other != own));
        }
    }
    let mut data = Data {
        inputs: inputs(root),
        ..Data::default()
    };
    let mut ranges: BTreeMap<String, (String, usize, usize)> = BTreeMap::new();
    for item in described {
        if let Some(spans) = item.get("spans").and_then(Value::as_object) {
            for (name, range) in spans {
                let module = range.get("module").and_then(Value::as_str);
                let start = range.get("start").and_then(Value::as_u64);
                let end = range.get("end").and_then(Value::as_u64);
                if let (Some(module), Some(start), Some(end)) = (module, start, end) {
                    ranges.insert(
                        name.clone(),
                        (module.to_owned(), start as usize, end as usize),
                    );
                }
            }
        }
    }
    // Every sense declaration's full reach (all sense constants, any term)
    // and the definitions read for it, before the partner filter.
    let mut sense_reach: HashMap<&str, (Vec<String>, Vec<String>)> = HashMap::new();
    for item in described {
        if item.get("found") != Some(&Value::Bool(true)) {
            continue;
        }
        if let Some(name) = item.get("declaration").and_then(Value::as_str) {
            sense_reach.insert(name, (strings(item, "reaches"), strings(item, "unfolded")));
        }
    }
    for item in described {
        if item.get("found") != Some(&Value::Bool(true)) {
            continue;
        }
        let Some(name) = item.get("declaration").and_then(Value::as_str) else {
            continue;
        };
        let Some(own) = partners.get(name) else {
            continue;
        };
        let reaches: Vec<String> = strings(item, "reaches")
            .into_iter()
            .filter(|reached| own.contains(reached.as_str()))
            .collect();
        if !reaches.is_empty() {
            data.inclusions.insert(
                name.to_owned(),
                Inclusion {
                    reaches,
                    unfolded: strings(item, "unfolded"),
                },
            );
        }
    }
    let candidates = candidate_records(disambiguations, statements);
    let mut records = BTreeMap::new();
    for item in described {
        if item.get("found") != Some(&Value::Bool(true)) {
            continue;
        }
        let Some(name) = item.get("record").and_then(Value::as_str) else {
            continue;
        };
        let Some(linked) = candidates.get(name) else {
            continue;
        };
        let keep = |key: &str| -> Vec<String> {
            strings(item, key)
                .into_iter()
                .filter(|sense| linked.contains(sense.as_str()))
                .collect()
        };
        // Full reach: the stated sense constants and what their values reach;
        // the definitions read for those count towards freshness.
        let direct_all = strings(item, "direct");
        let mut reached: BTreeSet<String> = direct_all.iter().cloned().collect();
        let mut unfolded: BTreeSet<String> = strings(item, "unfolded").into_iter().collect();
        for stated in &direct_all {
            if let Some((reaches, read)) = sense_reach.get(stated.as_str()) {
                reached.extend(reaches.iter().cloned());
                unfolded.extend(read.iter().cloned());
            }
        }
        records.insert(
            name.to_owned(),
            RecordReach {
                candidates: Some(linked.iter().map(|name| (*name).to_owned()).collect()),
                direct: keep("direct"),
                positive: keep("positive"),
                reached: Some(
                    reached
                        .into_iter()
                        .filter(|sense| linked.contains(sense.as_str()))
                        .collect(),
                ),
                binders: Some(strings(item, "binders")),
                unfolded: unfolded.into_iter().collect(),
            },
        );
    }
    data.records = records;
    data.neutral = neutral_fillings(
        &marker_inputs(disambiguations, statements, arguments, results),
        described,
    );
    let used: BTreeSet<String> = data
        .inclusions
        .values()
        .flat_map(|inclusion| inclusion.unfolded.iter().cloned())
        .chain(
            data.records
                .values()
                .flat_map(|record| record.unfolded.iter().cloned()),
        )
        .chain(
            data.neutral
                .values()
                .flat_map(|entry| entry.unfolded.iter().cloned()),
        )
        .collect();
    for name in used {
        if let Some((module, start, end)) = ranges.get(&name) {
            let span = span(root, module, *start, *end)?;
            // The exporter read the .olean files; a sense or statement
            // declaration whose span names neither of its last two name
            // components means the sources moved on since the build
            // (generated declarations such as derived instances are skipped).
            let text = fs::read_to_string(root.join(&span.file)).unwrap_or_default();
            let lines: Vec<&str> = text.lines().collect();
            let body = span_text(&lines[start - 1..*end]);
            let primary = data.inclusions.contains_key(&name) || data.records.contains_key(&name);
            if primary && !name.rsplit('.').take(2).any(|part| body.contains(part)) {
                return Err(format!(
                    "{}: lines {start}-{end} do not mention {name}; run `lake build` before `truth senses inclusions`",
                    span.file
                ));
            }
            data.contexts
                .entry(span.file.clone())
                .or_insert_with(|| context_hash(&text));
            data.spans.insert(name, span);
        }
    }
    Ok(data)
}

/// The [`NeutralFillings`] of every marker from the exporter's
/// `neutral_declaration` items, reaches filtered to the marker's term.
fn neutral_fillings(
    markers: &BTreeMap<MarkerKey, MarkerInput>,
    described: &[Value],
) -> BTreeMap<String, NeutralFillings> {
    let items: HashMap<(&str, &str), &Value> = described
        .iter()
        .filter_map(|item| {
            Some((
                (
                    item.get("neutral_declaration")?.as_str()?,
                    item.get("parameter")?.as_str()?,
                ),
                item,
            ))
        })
        .collect();
    let mut out = BTreeMap::new();
    for ((term, decl, parameter), input) in markers {
        let Some(item) = items.get(&(decl.as_str(), parameter.as_str())) else {
            continue;
        };
        let senses: HashSet<&str> = input.senses.iter().map(String::as_str).collect();
        let of_term = |value: &Value, key: &str| -> Vec<String> {
            strings(value, key)
                .into_iter()
                .filter(|sense| senses.contains(sense.as_str()))
                .collect()
        };
        let mut blocked = item
            .get("blocked")
            .and_then(Value::as_str)
            .map(str::to_owned);
        let mut fillings = Vec::new();
        for theorem in item
            .get("theorems")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            let name = theorem
                .get("theorem")
                .and_then(Value::as_str)
                .unwrap_or_default();
            if theorem.get("found") != Some(&Value::Bool(true)) {
                blocked.get_or_insert_with(|| format!("unknown theorem {name}"));
                continue;
            }
            for filling in theorem
                .get("fillings")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
            {
                let flag = |key: &str| filling.get(key) == Some(&Value::Bool(true));
                let found = Filling {
                    theorem: name.to_owned(),
                    filler: filling
                        .get("filler")
                        .and_then(Value::as_str)
                        .map(str::to_owned),
                    variable: flag("variable"),
                    partial: flag("partial"),
                    reaches: of_term(filling, "reaches"),
                };
                if !fillings.contains(&found) {
                    fillings.push(found);
                }
            }
        }
        out.insert(
            neutral_key(term, decl, parameter),
            NeutralFillings {
                term: term.clone(),
                declaration: decl.clone(),
                parameter: parameter.clone(),
                senses: input.senses.clone(),
                theorems: input.theorems.clone(),
                own: of_term(item, "own"),
                fillings,
                blocked,
                unfolded: strings(item, "unfolded"),
            },
        );
    }
    out
}

fn section<T>(
    out: &mut String,
    key: &str,
    entries: &BTreeMap<String, T>,
    line: impl Fn(&T) -> Value,
    last: bool,
) {
    out.push_str(&format!("  \"{key}\": {{"));
    let mut first = true;
    for (name, entry) in entries {
        out.push_str(if first { "\n    " } else { ",\n    " });
        first = false;
        out.push_str(&format!("{}: {}", json!(name), line(entry)));
    }
    out.push_str(if first { "}" } else { "\n  }" });
    out.push_str(if last { "\n" } else { ",\n" });
}

/// The file as `--write` writes it: one line per entry, sorted.
pub fn render(data: &Data) -> String {
    let mut out = format!(
        "{{\n  \"schema_version\": 4,\n  \"note\": \"Generated by `truth senses inclusions --write` from {TOOL} after `lake build`; do not edit (docs/corpus-model.md, Definitional inclusion between senses).\",\n  \"inputs\": {},\n",
        json!(data.inputs)
    );
    section(
        &mut out,
        "inclusions",
        &data.inclusions,
        |i| json!({"reaches": i.reaches, "unfolded": i.unfolded}),
        false,
    );
    section(&mut out, "records", &data.records, |r| json!(r), false);
    section(&mut out, "neutral", &data.neutral, |n| json!(n), false);
    section(
        &mut out,
        "spans",
        &data.spans,
        |s| json!({"file": s.file, "first": s.first, "lines": s.lines, "sha256": s.sha256}),
        false,
    );
    section(&mut out, "contexts", &data.contexts, |c| json!(c), true);
    out.push_str("}\n");
    out
}

/// Parses the generated file.
pub fn parse(source: &str) -> Result<Data, String> {
    let value: Value = serde_json::from_str(source).map_err(|error| format!("{FILE}: {error}"))?;
    let object = |key: &str| {
        value
            .get(key)
            .and_then(Value::as_object)
            .ok_or_else(|| format!("{FILE}: {key} must be an object"))
    };
    let list = |name: &str, entry: &Value, key: &str| -> Result<Vec<String>, String> {
        entry
            .get(key)
            .and_then(Value::as_array)
            .and_then(|items| {
                items
                    .iter()
                    .map(|item| item.as_str().map(str::to_owned))
                    .collect()
            })
            .ok_or_else(|| format!("{FILE}: {name}: {key} must be a list of strings"))
    };
    let mut data = Data {
        inputs: value
            .get("inputs")
            .and_then(Value::as_str)
            .ok_or_else(|| format!("{FILE}: inputs must be a string"))?
            .to_owned(),
        ..Data::default()
    };
    for (name, entry) in object("inclusions")? {
        data.inclusions.insert(
            name.clone(),
            Inclusion {
                reaches: list(name, entry, "reaches")?,
                unfolded: list(name, entry, "unfolded")?,
            },
        );
    }
    for (name, entry) in object("records")? {
        data.records.insert(
            name.clone(),
            serde::Deserialize::deserialize(entry)
                .map_err(|error| format!("{FILE}: {name}: {error}"))?,
        );
    }
    // Schema 4 (#2380); older files have no fillings, so no marker counts.
    if let Some(neutral) = value.get("neutral") {
        let neutral = neutral
            .as_object()
            .ok_or_else(|| format!("{FILE}: neutral must be an object"))?;
        for (name, entry) in neutral {
            data.neutral.insert(
                name.clone(),
                serde::Deserialize::deserialize(entry)
                    .map_err(|error| format!("{FILE}: {name}: {error}"))?,
            );
        }
    }
    for (name, entry) in object("spans")? {
        let text = |key: &str| {
            entry
                .get(key)
                .and_then(Value::as_str)
                .map(str::to_owned)
                .ok_or_else(|| format!("{FILE}: {name}: {key} must be a string"))
        };
        let lines = entry
            .get("lines")
            .and_then(Value::as_u64)
            .ok_or_else(|| format!("{FILE}: {name}: lines must be a number"))?;
        data.spans.insert(
            name.clone(),
            Span {
                file: text("file")?,
                first: text("first")?,
                lines: lines as usize,
                sha256: text("sha256")?,
            },
        );
    }
    for (file, hash) in object("contexts")? {
        let hash = hash
            .as_str()
            .ok_or_else(|| format!("{FILE}: contexts: {file} must be a string"))?;
        data.contexts.insert(file.clone(), hash.to_owned());
    }
    Ok(data)
}

/// The committed file, or `None` when it is absent.
pub fn read(root: &Path) -> Result<Option<Data>, String> {
    match fs::read_to_string(root.join(FILE)) {
        Ok(text) => parse(&text).map(Some),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(format!("{FILE}: {error}")),
    }
}

/// One stale entry and why.
#[derive(Clone, Debug, PartialEq)]
pub struct Stale {
    /// The inclusion's or record's declaration.
    pub entry: String,
    /// The changed unfolded declaration, or the changed global input.
    pub changed: String,
}

impl std::fmt::Display for Stale {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} ({} changed)", self.entry, self.changed)
    }
}

/// The sense declarations one statement declaration states (`direct`),
/// states outside negative positions (`positive`) and reaches (`reached`),
/// among those it links.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Reach {
    /// Verified candidates. Empty when coverage is missing or has changed.
    pub coverage: HashSet<String>,
    pub direct: HashSet<String>,
    pub positive: HashSet<String>,
    pub reached: HashSet<String>,
    /// Explicit `Prop`-valued binders of the declaration's type.
    pub binders: HashSet<String>,
    /// The project definitions read for the entry, the declaration included.
    pub unfolded: HashSet<String>,
}

/// The fresh data the checker uses.
#[derive(Debug, Default)]
pub struct Loaded {
    /// `(stronger, weaker)` sense uuids of one disambiguation.
    pub edges: HashSet<(String, String)>,
    /// Sense uuid -> its declaration.
    pub declarations: HashMap<String, String>,
    /// Statement declaration -> its fresh reach.
    pub records: HashMap<String, Reach>,
    /// Every `neutral_parameters` marker and whether it counts ([`judge`]).
    pub neutral: HashMap<MarkerKey, Result<(), String>>,
    /// Entries whose sources changed (ignored).
    pub stale: Vec<Stale>,
}

/// The stale entries of `data` at `root`.
pub fn stale(root: &Path, data: &Data) -> Vec<Stale> {
    let mut out = Vec::new();
    let global = inputs(root) != data.inputs;
    let mut files = HashMap::new();
    let mut fresh: HashMap<String, bool> = HashMap::new();
    let entries = data
        .inclusions
        .iter()
        .map(|(name, inclusion)| (name, &inclusion.unfolded))
        .chain(
            data.records
                .iter()
                .map(|(name, record)| (name, &record.unfolded)),
        )
        .chain(
            data.neutral
                .iter()
                .map(|(name, entry)| (name, &entry.unfolded)),
        );
    for (name, unfolded) in entries {
        if global {
            out.push(Stale {
                entry: name.clone(),
                changed: GLOBAL_INPUTS.join(" or "),
            });
            continue;
        }
        let mut changed = None;
        for declaration in unfolded {
            let Some(span) = data.spans.get(declaration) else {
                continue;
            };
            let context = *fresh
                .entry(format!("context\0{}", span.file))
                .or_insert_with(|| {
                    let text = files
                        .entry(span.file.clone())
                        .or_insert_with(|| fs::read_to_string(root.join(&span.file)).ok());
                    text.as_deref().map(context_hash) == data.contexts.get(&span.file).cloned()
                });
            if !context {
                changed = Some(format!(
                    "the variable, open, notation or option lines of {}",
                    span.file
                ));
                break;
            }
            let ok = *fresh
                .entry(declaration.clone())
                .or_insert_with(|| span_fresh(root, span, &mut files));
            if !ok {
                changed = Some(format!("{declaration} in {}", span.file));
                break;
            }
        }
        if let Some(changed) = changed {
            out.push(Stale {
                entry: name.clone(),
                changed,
            });
        }
    }
    out
}

/// The source-fresh data of the committed file, with coverage checked against
/// the supplied corpus. The inclusion edges do not depend on statement links.
pub fn load(
    root: &Path,
    disambiguations: &[&Entry],
    statements: &[&Entry],
    arguments: &[&Entry],
    results: &[&Entry],
) -> Result<Loaded, String> {
    let markers = marker_inputs(disambiguations, statements, arguments, results);
    let Some(data) = read(root)? else {
        return Ok(Loaded {
            neutral: markers
                .iter()
                .map(|(key, input)| (key.clone(), judge(None, false, input)))
                .collect(),
            ..Loaded::default()
        });
    };
    let mut loaded = Loaded {
        stale: stale(root, &data),
        ..Loaded::default()
    };
    let stale: HashSet<String> = loaded.stale.iter().map(|s| s.entry.clone()).collect();
    for (key, input) in &markers {
        let name = neutral_key(&key.0, &key.1, &key.2);
        loaded.neutral.insert(
            key.clone(),
            judge(data.neutral.get(&name), stale.contains(&name), input),
        );
    }
    let candidates = candidate_records(disambiguations, statements);
    for (name, record) in &data.records {
        if stale.contains(name) {
            continue;
        }
        let coverage = candidates
            .get(name.as_str())
            .filter(|current| {
                record.reached.is_some()
                    && record.binders.is_some()
                    && record.candidates.as_ref().is_some_and(|exported| {
                        current
                            .iter()
                            .copied()
                            .eq(exported.iter().map(String::as_str))
                    })
            })
            .into_iter()
            .flatten()
            .map(|&name| name.to_owned())
            .collect();
        loaded.records.insert(
            name.clone(),
            Reach {
                coverage,
                direct: record.direct.iter().cloned().collect(),
                positive: record.positive.iter().cloned().collect(),
                reached: record
                    .reached
                    .as_deref()
                    .unwrap_or_default()
                    .iter()
                    .cloned()
                    .collect(),
                binders: record
                    .binders
                    .as_deref()
                    .unwrap_or_default()
                    .iter()
                    .cloned()
                    .collect(),
                unfolded: record.unfolded.iter().cloned().collect(),
            },
        );
    }
    for disambiguation in disambiguations {
        let entries: Vec<(&str, &str)> = senses(disambiguation)
            .filter_map(|sense| Some((sense.get("id")?.as_str()?, declaration(sense)?)))
            .collect();
        for &(id, decl) in &entries {
            loaded.declarations.insert(id.to_owned(), decl.to_owned());
        }
        for &(stronger, from) in &entries {
            if stale.contains(from) {
                continue;
            }
            let Some(inclusion) = data.inclusions.get(from) else {
                continue;
            };
            for &(weaker, to) in &entries {
                if to != from && inclusion.reaches.iter().any(|reached| reached == to) {
                    loaded
                        .edges
                        .insert((stronger.to_owned(), weaker.to_owned()));
                }
            }
        }
    }
    Ok(loaded)
}

/// The `truth check` error for stale entries.
pub fn stale_error(stale: &[Stale]) -> String {
    let shown: Vec<String> = stale.iter().take(8).map(ToString::to_string).collect();
    format!(
        "{FILE}: {} stale definitional sense inclusion entr{} (#2212): {}{}; run `{REGENERATE}`",
        stale.len(),
        if stale.len() == 1 { "y" } else { "ies" },
        shown.join(", "),
        if stale.len() > shown.len() {
            format!(" and {} more", stale.len() - shown.len())
        } else {
            String::new()
        }
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn context_lines_exclude_comments_and_declarations() {
        let base = "import A\nvariable {W : Type u}\n  (x : W)\n-- note\ndef f : Prop := True\n";
        let hash = context_hash(base);
        assert_eq!(context_hash(&base.replace("-- note", "-- other")), hash);
        assert_eq!(context_hash(&base.replace("True", "False")), hash);
        assert_ne!(context_hash(&base.replace("Type u", "Type")), hash);
        assert_ne!(context_hash(&base.replace("(x : W)", "(y : W)")), hash);
        assert_ne!(context_hash(&format!("open Nat\n{base}")), hash);
    }

    #[test]
    fn render_and_parse_round_trip() {
        let mut data = Data {
            inputs: "sha256:00".into(),
            ..Data::default()
        };
        assert_eq!(parse(&render(&data)).unwrap(), data);
        data.inclusions.insert(
            "N.strong".into(),
            Inclusion {
                reaches: vec!["N.weak".into()],
                unfolded: vec!["N.strong".into()],
            },
        );
        data.records.insert(
            "N.stmt".into(),
            RecordReach {
                candidates: Some(vec!["N.strong".into(), "N.weak".into()]),
                direct: vec!["N.strong".into()],
                positive: vec![],
                reached: Some(vec!["N.strong".into(), "N.weak".into()]),
                binders: Some(vec!["R".into()]),
                unfolded: vec!["N.stmt".into()],
            },
        );
        data.spans.insert(
            "N.strong".into(),
            Span {
                file: "N.lean".into(),
                first: "def strong := weak".into(),
                lines: 1,
                sha256: "ab".into(),
            },
        );
        data.contexts.insert("N.lean".into(), "cd".into());
        let marker = marked(vec![variable("S"), filler("h.members g", &[])]);
        data.neutral
            .insert(neutral_key("T", "N.Joint", "S"), marker);
        assert_eq!(parse(&render(&data)).unwrap(), data);
        assert!(parse("{\"inputs\": \"x\", \"inclusions\": {\"x\": {\"reaches\": 1}}}").is_err());
    }

    fn variable(name: &str) -> Filling {
        Filling {
            theorem: "R.t".into(),
            filler: Some(name.into()),
            variable: true,
            ..Filling::default()
        }
    }

    fn filler(text: &str, reaches: &[&str]) -> Filling {
        Filling {
            theorem: "R.t".into(),
            filler: Some(text.into()),
            reaches: reaches.iter().map(|r| (*r).to_owned()).collect(),
            ..Filling::default()
        }
    }

    fn current() -> MarkerInput {
        MarkerInput {
            senses: vec!["N.Joint".into(), "N.NecessaryAt".into()],
            theorems: vec!["R.t".into()],
        }
    }

    /// The marker on `S` of `N.Joint` (itself sense 1 of T, so its own type
    /// reaches `N.Joint` but not `N.NecessaryAt`).
    fn marked(fillings: Vec<Filling>) -> NeutralFillings {
        NeutralFillings {
            term: "T".into(),
            declaration: "N.Joint".into(),
            parameter: "S".into(),
            senses: current().senses,
            theorems: current().theorems,
            own: vec!["N.Joint".into()],
            fillings,
            blocked: None,
            unfolded: vec!["N.Joint".into(), "R.t".into()],
        }
    }

    #[test]
    fn a_marker_counts_only_where_every_filling_is_a_variable_or_free_of_other_senses() {
        // A theorem variable passes.
        assert_eq!(
            judge(Some(&marked(vec![variable("S")])), false, &current()),
            Ok(())
        );
        // So does a filler reaching no sense of T, or only the declaration's own.
        let benign = marked(vec![
            variable("S"),
            filler("h.members g", &[]),
            filler("{f | JointTrue A T w}", &["N.Joint"]),
        ]);
        assert_eq!(judge(Some(&benign), false, &current()), Ok(()));
        // A hostile filler: `JointTrue A {x | NecessaryAt m w x} w` writes
        // sense 2 into the marked binder, so the link stays used.
        let hostile = marked(vec![
            variable("S"),
            filler("{x | NecessaryAt m w x}", &["N.NecessaryAt"]),
        ]);
        let error = judge(Some(&hostile), false, &current()).unwrap_err();
        assert!(error.contains("N.NecessaryAt"), "{error}");
        assert!(error.contains("{x | NecessaryAt m w x}"), "{error}");
        // A partial application hides the filler.
        let partial = marked(vec![Filling {
            theorem: "R.t".into(),
            partial: true,
            ..Filling::default()
        }]);
        assert!(judge(Some(&partial), false, &current()).is_err());
        // Missing or stale data falls back.
        assert!(judge(None, false, &current()).is_err());
        assert!(judge(Some(&benign), true, &current()).is_err());
        // Exported for other results or another sense set: falls back.
        let mut more = current();
        more.theorems.push("R.u".into());
        assert!(judge(Some(&benign), false, &more).is_err());
        let mut senses = current();
        senses.senses.push("N.Third".into());
        assert!(judge(Some(&benign), false, &senses).is_err());
        // Unreadable fillings fall back too.
        let mut blocked = benign.clone();
        blocked.blocked = Some("unknown theorem R.t".into());
        assert!(judge(Some(&blocked), false, &current()).is_err());
        // No result binds the declaration: no binding data, so the marker
        // does not count (an unverified argument may still use the statement).
        let mut none = marked(Vec::new());
        none.theorems.clear();
        let idle = MarkerInput {
            theorems: Vec::new(),
            ..current()
        };
        let error = judge(Some(&none), false, &idle).unwrap_err();
        assert!(error.contains("no result binds N.Joint"), "{error}");
    }

    fn entry(path: &str, fields: Value) -> Entry {
        Entry {
            path: path.into(),
            fields: fields.as_object().unwrap().clone(),
        }
    }

    /// One disambiguation of T with a marker on `N.Joint`'s `S`, a statement
    /// with that declaration, an argument concluding it and its result.
    fn marker_corpus() -> [Entry; 4] {
        [
            entry(
                "corpus/disambiguations/t.json",
                json!({"id": "d", "term_label": "T", "senses": [
                    {"id": "s1", "definition_id": "D1", "lean_declaration": "N.Joint"},
                    {"id": "s2", "definition_id": "D2", "lean_declaration": "N.NecessaryAt"}],
                    "neutral_parameters": [
                        {"declaration": "N.Joint", "parameter": "S", "reason": "data"}]}),
            ),
            entry(
                "corpus/statements/s.json",
                json!({"id": "st", "lean_declaration": "N.Joint"}),
            ),
            entry(
                "corpus/arguments/a.json",
                json!({"id": "a", "conclusion_statement_id": "other",
                       "premise_statement_ids": ["st"]}),
            ),
            entry(
                "corpus/results/r.json",
                json!({"id": "r", "argument_id": "a", "theorem": "R.t"}),
            ),
        ]
    }

    #[test]
    fn marker_inputs_list_the_theorems_that_bind_the_declaration() {
        let [disambiguation, statement, argument, result] = marker_corpus();
        let unrelated = entry(
            "corpus/results/q.json",
            json!({"id": "q", "argument_id": "b", "theorem": "R.u"}),
        );
        let inputs = marker_inputs(
            &[&disambiguation],
            &[&statement],
            &[&argument],
            &[&result, &unrelated],
        );
        let key = ("T".to_owned(), "N.Joint".to_owned(), "S".to_owned());
        assert_eq!(inputs.len(), 1);
        assert_eq!(inputs[&key], current());
        let input = tool_input(&[&disambiguation], &[&statement], &[&argument], &[&result]);
        let input: Value = serde_json::from_str(&input).unwrap();
        assert_eq!(
            input["neutral"],
            json!([{"declaration": "N.Joint", "parameter": "S", "theorems": ["R.t"]}])
        );
        // The exporter's item becomes the entry, reaches filtered to T.
        let described = [json!({"neutral_declaration": "N.Joint", "parameter": "S",
            "index": 4, "own": ["N.Joint", "U.Other"],
            "theorems": [{"theorem": "R.t", "found": true, "fillings": [
                {"filler": "S", "variable": true},
                {"filler": "{x | NecessaryAt m w x}", "reaches": ["N.NecessaryAt", "U.Other"]}]}],
            "unfolded": ["N.Joint", "R.t"]})];
        let built = neutral_fillings(&inputs, &described);
        let found = &built[&neutral_key("T", "N.Joint", "S")];
        assert_eq!(found.own, ["N.Joint"]);
        assert_eq!(found.fillings[1].reaches, ["N.NecessaryAt"]);
        assert!(judge(Some(found), false, &inputs[&key]).is_err());
    }

    #[test]
    fn load_judges_each_marker_from_the_committed_file() {
        let root = std::env::temp_dir().join(format!(
            "truth-neutral-fillings-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(root.join("corpus")).unwrap();
        let [disambiguation, statement, argument, result] = marker_corpus();
        let key = ("T".to_owned(), "N.Joint".to_owned(), "S".to_owned());
        let load_here = || {
            load(
                &root,
                &[&disambiguation],
                &[&statement],
                &[&argument],
                &[&result],
            )
            .unwrap()
        };
        // No file: the marker does not count.
        assert!(load_here().neutral[&key].is_err());
        let write = |fillings: Vec<Filling>| {
            let mut data = Data {
                inputs: inputs(&root),
                ..Data::default()
            };
            data.neutral
                .insert(neutral_key("T", "N.Joint", "S"), marked(fillings));
            fs::write(root.join(FILE), render(&data)).unwrap();
        };
        write(vec![variable("S"), filler("h.members g", &[])]);
        assert_eq!(load_here().neutral[&key], Ok(()));
        write(vec![filler("{x | NecessaryAt m w x}", &["N.NecessaryAt"])]);
        assert!(load_here().neutral[&key].is_err());
        let _ = fs::remove_dir_all(&root);
    }
}
