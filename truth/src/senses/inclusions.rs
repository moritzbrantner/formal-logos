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
pub fn tool_input(disambiguations: &[&Entry], statements: &[&Entry]) -> String {
    let records: Vec<&str> = candidate_records(disambiguations, statements)
        .into_keys()
        .collect();
    json!({"root_module": ROOT_MODULE,
           "sense_constants": sense_constants(disambiguations.iter().copied()),
           "records": records})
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
    let used: BTreeSet<String> = data
        .inclusions
        .values()
        .flat_map(|inclusion| inclusion.unfolded.iter().cloned())
        .chain(
            data.records
                .values()
                .flat_map(|record| record.unfolded.iter().cloned()),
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
        "{{\n  \"schema_version\": 3,\n  \"note\": \"Generated by `truth senses inclusions --write` from {TOOL} after `lake build`; do not edit (docs/corpus-model.md, Definitional inclusion between senses).\",\n  \"inputs\": {},\n",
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
) -> Result<Loaded, String> {
    let Some(data) = read(root)? else {
        return Ok(Loaded::default());
    };
    let mut loaded = Loaded {
        stale: stale(root, &data),
        ..Loaded::default()
    };
    let stale: HashSet<String> = loaded.stale.iter().map(|s| s.entry.clone()).collect();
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
        assert_eq!(parse(&render(&data)).unwrap(), data);
        assert!(parse("{\"inputs\": \"x\", \"inclusions\": {\"x\": {\"reaches\": 1}}}").is_err());
    }
}
