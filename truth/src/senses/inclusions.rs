//! Definitional inclusion between senses of one term (#2212).
//!
//! A sense whose Lean declaration is defined from another sense's declaration
//! (its value, unfolded through project definitions, reaches that constant)
//! is linked together with it: under the convention of #1376 ("Which senses
//! a statement links", docs/corpus-model.md) every statement whose bound type
//! reaches the first constant also links the second sense. Lean decides which
//! declarations reach which: `scripts/SenseInclusions.lean` reports, for each
//! sense declaration, the other sense declarations its value reaches and the
//! modules whose definitions it unfolded. [`build`] keeps the pairs within one
//! disambiguation and writes them, with an input identity, to the generated
//! `corpus/sense-inclusions.json` (`truth senses inclusions --write`).
//!
//! `truth check` reads the file offline ([`load`]). An entry whose identity
//! no longer matches the current sources is ignored and reported as stale, so
//! a stale file can only remove inclusions, never add one. How the checker
//! uses an inclusion is in `senses::argument_term_senses`.

use crate::{Record as Entry, sha256::sha256_hex};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet, HashSet},
    fs,
    path::Path,
};

/// The generated file, relative to the checkout.
pub const FILE: &str = "corpus/sense-inclusions.json";
/// The Lean exporter.
pub const TOOL: &str = "scripts/SenseInclusions.lean";
/// The module the exporter imports: every library module, not the Challenges.
pub const ROOT_MODULE: &str = "TruthCore";

/// One sense declaration that reaches other sense declarations of its
/// disambiguation.
#[derive(Clone, Debug, PartialEq)]
pub struct Inclusion {
    /// `sha256:` of the exporter and of the source of every module listed.
    pub identity: String,
    /// The modules whose definitions the exporter unfolded, sorted.
    pub modules: Vec<String>,
    /// The other sense declarations of the same disambiguation it reaches.
    pub reaches: Vec<String>,
}

/// The generated file: inclusions by stronger (reaching) declaration.
pub type Inclusions = BTreeMap<String, Inclusion>;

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

/// The exporter input.
pub fn tool_input<'a>(disambiguations: impl IntoIterator<Item = &'a Entry>) -> String {
    json!({"root_module": ROOT_MODULE, "sense_constants": sense_constants(disambiguations)})
        .to_string()
}

/// Runs `scripts/SenseInclusions.lean` (after `lake build`).
pub fn run_tool(root: &Path, input: &str) -> Result<Vec<Value>, String> {
    crate::bind_check::run_exporter(root, TOOL, input, "senses inclusions")
}

fn file_hash(root: &Path, path: &str) -> String {
    fs::read(root.join(path)).map_or_else(|_| "missing".to_owned(), |bytes| sha256_hex(&bytes))
}

/// The input identity of an entry whose exporter run unfolded `modules`: the
/// SHA-256 of the sorted `path NUL sha256` lines of the exporter and of each
/// module's source.
pub fn identity(root: &Path, modules: &[String]) -> String {
    let mut paths: Vec<String> = modules
        .iter()
        .map(|module| format!("{}.lean", module.replace('.', "/")))
        .collect();
    paths.push(TOOL.to_owned());
    paths.sort();
    paths.dedup();
    let lines: String = paths
        .iter()
        .map(|path| format!("{path}\0{}\n", file_hash(root, path)))
        .collect();
    format!("sha256:{}", sha256_hex(lines.as_bytes()))
}

/// For each sense declaration, the other declarations of the disambiguations
/// that list it.
fn record_partners<'a>(
    disambiguations: impl IntoIterator<Item = &'a Entry>,
) -> BTreeMap<&'a str, BTreeSet<&'a str>> {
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
    partners
}

/// The inclusions of the exporter output `described`: for each sense
/// declaration, the reached declarations of its own disambiguations.
pub fn build<'a>(
    root: &Path,
    disambiguations: impl IntoIterator<Item = &'a Entry>,
    described: &[Value],
) -> Result<Inclusions, String> {
    let partners = record_partners(disambiguations);
    let mut inclusions = Inclusions::new();
    for item in described {
        let name = item
            .get("declaration")
            .and_then(Value::as_str)
            .ok_or_else(|| format!("{TOOL}: an output item has no declaration"))?;
        if item.get("found") != Some(&Value::Bool(true)) {
            continue;
        }
        let strings = |key: &str| -> Vec<String> {
            item.get(key)
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .filter_map(Value::as_str)
                .map(str::to_owned)
                .collect()
        };
        let Some(own) = partners.get(name) else {
            continue;
        };
        let reaches: Vec<String> = strings("reaches")
            .into_iter()
            .filter(|reached| own.contains(reached.as_str()))
            .collect();
        if reaches.is_empty() {
            continue;
        }
        let modules = strings("modules");
        inclusions.insert(
            name.to_owned(),
            Inclusion {
                identity: identity(root, &modules),
                modules,
                reaches,
            },
        );
    }
    Ok(inclusions)
}

/// The file as `--write` writes it: one line per entry, sorted.
pub fn render(inclusions: &Inclusions) -> String {
    let mut out = format!(
        "{{\n  \"schema_version\": 1,\n  \"note\": \"Generated by `truth senses inclusions --write` from {TOOL} after `lake build`; do not edit (docs/corpus-model.md, Definitional inclusion between senses).\",\n  \"inclusions\": {{"
    );
    let mut first = true;
    for (name, inclusion) in inclusions {
        out.push_str(if first { "\n    " } else { ",\n    " });
        first = false;
        out.push_str(&format!(
            "{}: {{\"identity\": {}, \"modules\": {}, \"reaches\": {}}}",
            json!(name),
            json!(inclusion.identity),
            json!(inclusion.modules),
            json!(inclusion.reaches)
        ));
    }
    out.push_str(if first { "}\n}\n" } else { "\n  }\n}\n" });
    out
}

/// Parses the generated file.
pub fn parse(source: &str) -> Result<Inclusions, String> {
    let value: Value = serde_json::from_str(source).map_err(|error| format!("{FILE}: {error}"))?;
    let entries = value
        .get("inclusions")
        .and_then(Value::as_object)
        .ok_or_else(|| format!("{FILE}: inclusions must be an object"))?;
    let mut inclusions = Inclusions::new();
    for (name, entry) in entries {
        let strings = |key: &str| -> Result<Vec<String>, String> {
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
        let identity = entry
            .get("identity")
            .and_then(Value::as_str)
            .ok_or_else(|| format!("{FILE}: {name}: identity must be a string"))?;
        inclusions.insert(
            name.clone(),
            Inclusion {
                identity: identity.to_owned(),
                modules: strings("modules")?,
                reaches: strings("reaches")?,
            },
        );
    }
    Ok(inclusions)
}

/// The committed file, or `None` when it is absent.
pub fn read(root: &Path) -> Result<Option<Inclusions>, String> {
    match fs::read_to_string(root.join(FILE)) {
        Ok(text) => parse(&text).map(Some),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(format!("{FILE}: {error}")),
    }
}

/// The inclusions the checker uses.
#[derive(Debug, Default)]
pub struct Loaded {
    /// `(stronger, weaker)` sense uuids of one disambiguation whose
    /// declarations are in a fresh entry.
    pub edges: HashSet<(String, String)>,
    /// Declarations whose committed entry no longer matches its sources
    /// (ignored).
    pub stale: Vec<String>,
}

/// The fresh inclusions of the committed file as sense-uuid edges.
pub fn load<'a>(
    root: &Path,
    disambiguations: impl IntoIterator<Item = &'a Entry> + Clone,
) -> Result<Loaded, String> {
    let Some(inclusions) = read(root)? else {
        return Ok(Loaded::default());
    };
    let mut loaded = Loaded::default();
    let mut fresh: BTreeMap<&str, &Inclusion> = BTreeMap::new();
    for (name, inclusion) in &inclusions {
        if identity(root, &inclusion.modules) == inclusion.identity {
            fresh.insert(name, inclusion);
        } else {
            loaded.stale.push(name.clone());
        }
    }
    for disambiguation in disambiguations {
        let entries: Vec<(&str, &str)> = senses(disambiguation)
            .filter_map(|sense| Some((sense.get("id")?.as_str()?, declaration(sense)?)))
            .collect();
        for &(stronger, from) in &entries {
            let Some(inclusion) = fresh.get(from) else {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn render_and_parse_round_trip() {
        let mut inclusions = Inclusions::new();
        assert_eq!(parse(&render(&inclusions)).unwrap(), inclusions);
        inclusions.insert(
            "N.strong".into(),
            Inclusion {
                identity: "sha256:00".into(),
                modules: vec!["N.M".into()],
                reaches: vec!["N.weak".into()],
            },
        );
        assert_eq!(parse(&render(&inclusions)).unwrap(), inclusions);
        assert!(parse("{\"inclusions\": {\"x\": {\"identity\": 1}}}").is_err());
    }
}
