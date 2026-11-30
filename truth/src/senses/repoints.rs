//! Declaration-only sense re-points since a base revision (#2297).
//!
//! A sense keeps its uuid and `definition_id` for good: the owner decision
//! of 2026-11-29 (docs/decisions/2026-11-29-01-misregistered-senses.md)
//! never lets a uuid name a different definition (retire the sense and
//! append a new one instead). Its coordinator clarification lets a sense's
//! `lean_declaration`, or its definition's, change without retirement when
//! the old declaration stated the same meaning unfaithfully, and requires
//! that such a re-point be listed with its old and new declarations and the
//! arguments whose mixing it removes, as a retirement is. A re-point can
//! clear allowlisted mixings (the statements are relinked by their types'
//! reach, and the definitional inclusions follow the new declaration), so
//! `truth senses ratchet --base` and `truth senses report --base` list each
//! one for review. A re-point is listed, never counted as progress.
//!
//! Base data is read with Git, as the other `--base` paths do: the changed
//! disambiguation and definition files are shown at the base to find the
//! re-points, and only when there is one the base revision is extracted
//! ([`crate::frontier::base_tree`]) and its mixing computed by this binary's
//! rules with the base's own `corpus/sense-inclusions.json` and Lean sources.
//!
//! Approximation: "mixing removed" is every argument that mixed the sense
//! without a bridge at the base with another sense still active at the head,
//! and no longer does at the head. A pair with a sense retired since the base
//! is left to that retirement's listing. Other edits in the same range (an
//! argument split, deleted or given a bridge, another re-point of the same
//! term) also remove mixings and are not told apart from the re-point; the
//! list is what review must account for, not an attribution proof.

use super::{Mixing, is_retired, mixing_at, string, text};
use crate::Corpus;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::Path;

/// The decision entry a refusal and the listing cite.
pub const DECISION: &str = "docs/decisions/2026-11-29-01-misregistered-senses.md";

const DISAMBIGUATIONS: &str = "corpus/disambiguations";
const DEFINITIONS: &str = "corpus/definitions";

/// A declaration that changed since the base.
#[derive(Debug, Serialize, PartialEq)]
pub struct Change {
    pub base: String,
    pub head: String,
}

/// One active sense whose `lean_declaration`, or its definition's, differs
/// from the base while its uuid and `definition_id` are unchanged.
#[derive(Debug, Serialize, PartialEq)]
pub struct Repoint {
    pub path: String,
    pub id: String,
    pub label: String,
    pub term: String,
    pub definition_id: String,
    /// The sense's own `lean_declaration`, when it changed.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub declaration: Option<Change>,
    /// The definition record's `lean_declaration`, when it changed.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub definition_declaration: Option<Change>,
    /// Arguments that mixed this sense with another sense of the term
    /// without a bridge at the base and no longer do (sorted).
    pub mixing_removed: Vec<String>,
}

/// A sense uuid whose `definition_id` changed since the base: refused.
#[derive(Debug, Serialize, PartialEq)]
pub struct Redefined {
    pub path: String,
    pub id: String,
    pub label: String,
    pub term: String,
    pub base_definition_id: String,
    pub head_definition_id: String,
}

impl Redefined {
    /// The refusal message.
    pub fn message(&self) -> String {
        format!(
            "sense {} [{}] of {} changed its definition_id from {} to {}: a sense uuid is never \
             re-pointed to a different definition; retire the sense and append a new one ({DECISION})",
            self.label, self.id, self.term, self.base_definition_id, self.head_definition_id
        )
    }
}

/// The re-points and refused redefinitions since a base revision.
#[derive(Debug, Default, Serialize)]
pub struct Repoints {
    /// Whether the base revision could be read (`false`: nothing compared).
    pub compared: bool,
    pub repoints: Vec<Repoint>,
    pub refused: Vec<Redefined>,
}

/// One sense entry as the base revision has it.
struct BaseSense {
    definition_id: String,
    declaration: Option<String>,
    retired: bool,
}

fn git(root: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
    let output = std::process::Command::new("git")
        .arg("-C")
        .arg(root)
        .args(args)
        .output()
        .map_err(|error| format!("cannot run git: {error}"))?;
    if output.status.success() {
        Ok(output.stdout)
    } else {
        Err(String::from_utf8_lossy(&output.stderr).trim().to_owned())
    }
}

/// The files under `directories` that differ between `base` and the
/// working tree (relative to `root`), and the JSON records of those that
/// exist at `base`. Unchanged files hold the same records at both ends.
fn changed_at_base(
    root: &Path,
    base: &str,
    directories: &[&str],
) -> Result<(HashSet<String>, Vec<Value>), String> {
    let mut args = vec![
        "diff",
        "--name-only",
        "--no-renames",
        "--relative",
        base,
        "--",
    ];
    args.extend(directories);
    let listed = git(root, &args).map_err(|error| format!("git diff {base}: {error}"))?;
    let changed: HashSet<String> = String::from_utf8_lossy(&listed)
        .lines()
        .map(str::to_owned)
        .collect();
    let mut records = Vec::new();
    for path in &changed {
        // Absent at the base: a file added since.
        let Ok(shown) = git(root, &["show", &format!("{base}:./{path}")]) else {
            continue;
        };
        let record = serde_json::from_slice::<Value>(&shown)
            .map_err(|error| format!("{path} at {base}: {error}"))?;
        records.push(record);
    }
    Ok((changed, records))
}

/// Both declarations named and different: a re-point. A declaration added
/// where none was clears a `senses_without_lean_declaration` entry, and one
/// removed adds such an entry, which the allowlist ratchet already reports.
fn changed(base: Option<&str>, head: Option<&str>) -> Option<Change> {
    match (base, head) {
        (Some(base), Some(head)) if base != head => Some(Change {
            base: base.to_owned(),
            head: head.to_owned(),
        }),
        _ => None,
    }
}

/// The arguments whose mixing entries include `sense` together with another
/// sense in `active` (the senses active at the head): a pair with a sense
/// retired since the base is that retirement's to list, not the re-point's.
fn mixing_arguments<'m>(
    mixing: &'m [Mixing],
    sense: &str,
    active: &HashSet<&str>,
) -> BTreeSet<&'m str> {
    mixing
        .iter()
        .filter(|entry| {
            entry.sense_ids.iter().any(|id| id == sense)
                && entry
                    .sense_ids
                    .iter()
                    .any(|id| id != sense && active.contains(id.as_str()))
        })
        .map(|entry| entry.argument_id.as_str())
        .collect()
}

/// The declaration-only re-points and refused redefinitions of `corpus`
/// (the checkout at `root`, whose current mixing is `head_mixing`) since
/// `base`. A base that does not resolve compares nothing, as the allowlist
/// ratchet does.
pub fn since(
    root: &Path,
    corpus: &Corpus,
    head_mixing: &[Mixing],
    base: &str,
) -> Result<Repoints, String> {
    if git(
        root,
        &[
            "rev-parse",
            "--verify",
            "--quiet",
            &format!("{base}^{{commit}}"),
        ],
    )
    .is_err()
    {
        return Ok(Repoints::default());
    }
    let (changed_files, base_disambiguations) = changed_at_base(root, base, &[DISAMBIGUATIONS])?;
    let (_, base_definitions) = changed_at_base(root, base, &[DEFINITIONS])?;
    let mut base_senses: HashMap<String, BaseSense> = HashMap::new();
    for record in &base_disambiguations {
        let senses = record.get("senses").and_then(Value::as_array);
        for sense in senses.into_iter().flatten() {
            let field = |key| sense.get(key).and_then(Value::as_str);
            if let Some(id) = field("id") {
                base_senses.insert(
                    id.to_owned(),
                    BaseSense {
                        definition_id: field("definition_id").unwrap_or_default().to_owned(),
                        declaration: field("lean_declaration").map(str::to_owned),
                        retired: is_retired(sense),
                    },
                );
            }
        }
    }
    // Definitions changed since the base: id -> base `lean_declaration`.
    let base_definition_declarations: HashMap<&str, Option<&str>> = base_definitions
        .iter()
        .filter_map(|record| {
            Some((
                record.get("id")?.as_str()?,
                record.get("lean_declaration").and_then(Value::as_str),
            ))
        })
        .collect();
    let head_definitions: HashMap<&str, Option<&str>> = corpus
        .records("definitions")
        .into_iter()
        .map(|record| (text(record, "id"), string(record, "lean_declaration")))
        .collect();
    let mut outcome = Repoints {
        compared: true,
        ..Repoints::default()
    };
    for disambiguation in corpus.entries("disambiguations") {
        let fields = &disambiguation.fields;
        let term = text(fields, "term_label");
        // An unchanged file holds the same senses at the base.
        let unchanged_file = !changed_files.contains(&disambiguation.path);
        let senses = fields.get("senses").and_then(Value::as_array);
        for sense in senses.into_iter().flatten() {
            let field = |key| sense.get(key).and_then(Value::as_str);
            let id = field("id").unwrap_or_default();
            let label = field("label").unwrap_or_default();
            let definition_id = field("definition_id").unwrap_or_default();
            let before = base_senses.get(id);
            if let Some(before) = before
                && before.definition_id != definition_id
            {
                outcome.refused.push(Redefined {
                    path: disambiguation.path.clone(),
                    id: id.to_owned(),
                    label: label.to_owned(),
                    term: term.to_owned(),
                    base_definition_id: before.definition_id.clone(),
                    head_definition_id: definition_id.to_owned(),
                });
                continue;
            }
            // Only a sense active at both ends is re-pointed; a new sense, a
            // retirement and its undoing are reported elsewhere.
            let active_at_base = match before {
                Some(before) => !before.retired,
                None => unchanged_file,
            };
            if is_retired(sense) || !active_at_base {
                continue;
            }
            let declaration = before.and_then(|before| {
                changed(before.declaration.as_deref(), field("lean_declaration"))
            });
            let definition_declaration =
                base_definition_declarations
                    .get(definition_id)
                    .and_then(|base| {
                        changed(
                            *base,
                            head_definitions.get(definition_id).copied().flatten(),
                        )
                    });
            if declaration.is_some() || definition_declaration.is_some() {
                outcome.repoints.push(Repoint {
                    path: disambiguation.path.clone(),
                    id: id.to_owned(),
                    label: label.to_owned(),
                    term: term.to_owned(),
                    definition_id: definition_id.to_owned(),
                    declaration,
                    definition_declaration,
                    mixing_removed: Vec::new(),
                });
            }
        }
    }
    if outcome.repoints.is_empty() {
        return Ok(outcome);
    }
    // The base's mixing under its own records, declarations and inclusions.
    let tree = crate::frontier::base_tree(root, base)?;
    let base_corpus = Corpus::load(tree.path()).map_err(|error| {
        format!(
            "sense re-points: corpus at {base}: {}: {}",
            error.path, error.message
        )
    })?;
    let base_mixing =
        mixing_at(tree.path(), &base_corpus).map_err(|error| format!("{base}: {error}"))?;
    let disambiguations = corpus.entries("disambiguations");
    let active: HashSet<&str> = disambiguations
        .iter()
        .flat_map(|disambiguation| super::active_senses(&disambiguation.fields))
        .filter_map(|sense| sense.get("id").and_then(Value::as_str))
        .collect();
    for repoint in &mut outcome.repoints {
        let now = mixing_arguments(head_mixing, &repoint.id, &active);
        repoint.mixing_removed = mixing_arguments(&base_mixing, &repoint.id, &active)
            .difference(&now)
            .map(|id| (*id).to_owned())
            .collect();
    }
    Ok(outcome)
}

impl Repoint {
    /// `OLD -> NEW` for each changed declaration.
    pub fn declarations(&self) -> String {
        let mut parts = Vec::new();
        if let Some(change) = &self.declaration {
            parts.push(format!("{} -> {}", change.base, change.head));
        }
        if let Some(change) = &self.definition_declaration {
            parts.push(format!(
                "definition {}: {} -> {}",
                self.definition_id, change.base, change.head
            ));
        }
        parts.join("; ")
    }

    /// The arguments whose mixing it removes, or `none`.
    pub fn removed(&self) -> String {
        if self.mixing_removed.is_empty() {
            "none".to_owned()
        } else {
            self.mixing_removed.join(", ")
        }
    }

    /// The ratchet's line (CI copies lines with this prefix to the summary).
    pub fn line(&self) -> String {
        format!(
            "re-pointed sense: {} [{}] of {}: {}; mixing removed in {} argument(s): {}\n",
            self.label,
            self.id,
            self.term,
            self.declarations(),
            self.mixing_removed.len(),
            self.removed()
        )
    }
}

impl Repoints {
    /// The note the listing opens with: re-points are reviewed, not progress.
    pub fn heading(&self, base: &str) -> String {
        format!(
            "sense ratchet: {} declaration-only re-point(s) since {base}, listed for review like \
             retirements, not counted as progress ({DECISION})\n",
            self.repoints.len()
        )
    }

    /// The `truth senses report --base` section.
    pub fn report_lines(&self, base: &str) -> Vec<String> {
        let mut lines = vec![
            String::new(),
            format!("## Declaration-only re-points since `{base}`"),
            String::new(),
            "A declaration-only re-point keeps a sense's uuid and definition and changes its"
                .to_owned(),
            "`lean_declaration` or its definition's (#2297; coordinator clarification in"
                .to_owned(),
            format!("`{DECISION}`). Re-points are listed for review, like"),
            "retirements, and are not counted as progress. \"Mixing removed\" lists the arguments"
                .to_owned(),
            "that mixed the sense, unbridged, with another sense still active, at the base and no"
                .to_owned(),
            "longer do. A pair with a sense retired since the base is left to that retirement;"
                .to_owned(),
            "other edits in the same range are not told apart from the re-point.".to_owned(),
            String::new(),
        ];
        if !self.compared {
            lines.push(format!("`{base}` does not resolve; nothing compared."));
            return lines;
        }
        if self.repoints.is_empty() {
            lines.push("None.".to_owned());
        } else {
            lines.push("| Sense | Old -> new declaration | Mixing removed |".to_owned());
            lines.push("| --- | --- | --- |".to_owned());
            for repoint in &self.repoints {
                lines.push(format!(
                    "| {} `{}` | {} | {} |",
                    repoint.label,
                    repoint.id,
                    repoint.declarations(),
                    if repoint.mixing_removed.is_empty() {
                        "none".to_owned()
                    } else {
                        repoint
                            .mixing_removed
                            .iter()
                            .map(|id| format!("`{id}`"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    }
                ));
            }
        }
        for refused in &self.refused {
            lines.push(String::new());
            lines.push(format!("Refused: {}.", refused.message()));
        }
        lines
    }
}
