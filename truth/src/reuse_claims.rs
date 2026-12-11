//! Prose reuse claims checked against the diff's Lean: a blocking gate
//! (owner decision 2026-12-11) from the reuse audit of 2026-12-10
//! (`docs/notes/reuse-audit-2026-12-10.md`).
//!
//! A research note or record that says it "reuses", "imports", "composes" or
//! "builds on" an earlier result, statement, definition or Lean declaration
//! makes a checkable claim: the Lean the same diff adds or changes should
//! reference that result's theorem (or import its Solution module), the
//! statement's or definition's `lean_declaration`, or the named declaration.
//! The audit found a note (#2250) claiming that result `28f1b4f2` "is reused"
//! while no Lean declaration of the PR used it.
//!
//! Scope, all of it a heuristic:
//!
//! - prose: `docs/notes/**/*.md` files and `corpus/**/*.json` string fields
//!   new or changed since the base; a sentence counts when the base version
//!   of the same note or field (whitespace collapsed) does not contain it;
//! - claims: a reuse verb ("reuses", "builds on", "imports", "composes" and
//!   their forms; not the noun "import", not "composed of", not followed by
//!   a pronoun) that is not negated or hedged ("does not reuse", "should
//!   reuse", "claims to reuse") and, after it (before it for a passive "is
//!   reused"), a record uuid or eight-digit prefix, or a backticked Lean name;
//! - targets: a result, statement or definition that already existed at the
//!   base (a record new in the diff is the diff's own work, not reuse), and a
//!   backticked name that the base's `TruthCore` declares;
//! - backing: a changed or new `TruthCore/**/*.lean` file (aggregators under
//!   `TruthCore/Imports/` excluded) that names the declaration fully
//!   qualified, by its last namespace segment, or by its short name when that
//!   name is unambiguous at the base or the file opens its namespace; for a
//!   result also an `import` of its Solution module.
//!
//! - reuser: when the record cited nearest before an active verb existed at
//!   the base ("result X composes Y"), the claim is about that earlier work: for a result it is checked against the result's own Solution
//!   module, for another record it is skipped.
//!
//! Gate ([`Claim::blocking`], [`failing`]): an unbacked claim fails when its
//! target is a result or a backticked declaration, the two kinds whose
//! unbacked claims were all true in the audit's replay. An unbacked claim on
//! a statement or definition stays an advisory `scout: reuse:` line: such a
//! record stands for a sense, and its one `lean_declaration` need not be the
//! declaration a faithful reuse of the sense names (both replay findings of
//! this kind were of that sort). Only sentences new or changed since the
//! base are read: one the base already has, in the same note or field or in
//! any prose file the diff changes or deletes (a moved or renamed note),
//! never fails.
//!
//! A claim is checked only in prose that is about the diff's Lean
//! ([`Prose::anchored`]): a record the diff adds, or a note or record whose
//! text names a Lean module the diff changes or a record the diff adds. An
//! audit, a plan or a memo about earlier work names neither; in a diff that
//! happens to change Lean (a train) every claim it describes would otherwise
//! fail. Such claims, and all claims without a reuser when no Lean file
//! changed, are counted as unchecked. A verb inside quotation marks is a
//! mention of a claim, not a claim. The check reads text only. It certifies no reuse and
//! finds no unclaimed duplication (that stays a review question).

use fancy_regex::Regex;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    process::Command,
    sync::OnceLock,
};

/// The record kinds a reuse claim may name, with the field holding their
/// Lean declaration.
const TARGET_KINDS: &[(&str, &str, &str)] = &[
    ("results", "result", "theorem"),
    ("statements", "statement", "lean_declaration"),
    ("definitions", "definition", "lean_declaration"),
];

fn regex(cell: &'static OnceLock<Regex>, pattern: &str) -> &'static Regex {
    cell.get_or_init(|| Regex::new(pattern).expect("valid pattern"))
}

/// A revision's files: the working tree or a committed revision.
#[derive(Clone, Debug)]
pub enum Tree {
    Worktree(PathBuf),
    Revision { checkout: PathBuf, revision: String },
}

fn git(checkout: &Path, args: &[&str]) -> Result<String, String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(checkout)
        .args(args)
        .output()
        .map_err(|error| format!("cannot run git: {error}"))?;
    if output.status.success() {
        Ok(String::from_utf8_lossy(&output.stdout).into_owned())
    } else {
        Err(format!(
            "git {} failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&output.stderr).trim()
        ))
    }
}

impl Tree {
    /// The text of `path`, `None` when the tree has no such file.
    pub fn read(&self, path: &str) -> Option<String> {
        match self {
            Tree::Worktree(root) => std::fs::read_to_string(root.join(path)).ok(),
            Tree::Revision { checkout, revision } => {
                git(checkout, &["show", &format!("{revision}:{path}")]).ok()
            }
        }
    }

    /// The file names (not paths) directly in `directory`.
    fn names(&self, directory: &str) -> BTreeSet<String> {
        match self {
            Tree::Worktree(root) => std::fs::read_dir(root.join(directory))
                .into_iter()
                .flatten()
                .filter_map(|entry| entry.ok()?.file_name().into_string().ok())
                .collect(),
            Tree::Revision { checkout, revision } => git(
                checkout,
                &["ls-tree", "--name-only", revision, &format!("{directory}/")],
            )
            .map(|listing| {
                listing
                    .lines()
                    .filter_map(|line| line.rsplit('/').next().map(str::to_owned))
                    .collect()
            })
            .unwrap_or_default(),
        }
    }
}

/// Paths changed from `base` to `head` (or to the working tree, untracked
/// files included), deletions excluded.
pub fn changed_paths(
    checkout: &Path,
    base: &str,
    head: Option<&str>,
) -> Result<Vec<String>, String> {
    let mut args = vec![
        "diff",
        "--name-only",
        "--no-renames",
        "--diff-filter=d",
        base,
    ];
    if let Some(head) = head {
        args.push(head);
    }
    args.push("--");
    let mut paths: BTreeSet<String> = git(checkout, &args)?
        .lines()
        .filter(|line| !line.is_empty())
        .map(str::to_owned)
        .collect();
    if head.is_none() {
        paths.extend(
            git(checkout, &["ls-files", "--others", "--exclude-standard"])?
                .lines()
                .filter(|line| !line.is_empty())
                .map(str::to_owned),
        );
    }
    Ok(paths.into_iter().collect())
}

/// The base text (whitespace collapsed; for a record, its string fields) of
/// every note or record the diff changes or deletes.
pub fn base_prose(checkout: &Path, base: &str, head: Option<&str>) -> Result<Vec<String>, String> {
    let mut args = vec![
        "diff",
        "--name-only",
        "--no-renames",
        "--diff-filter=DM",
        base,
    ];
    if let Some(head) = head {
        args.push(head);
    }
    args.push("--");
    let tree = Tree::Revision {
        checkout: checkout.to_owned(),
        revision: base.to_owned(),
    };
    Ok(git(checkout, &args)?
        .lines()
        .filter(|path| is_prose(path))
        .filter_map(|path| Some(prose_text(path, &tree.read(path)?)))
        .collect())
}

/// A prose file's text with whitespace collapsed: a note as it is, a record
/// as its string fields.
fn prose_text(path: &str, text: &str) -> String {
    if path.ends_with(".md") {
        return collapse(text);
    }
    let strings = serde_json::from_str::<Value>(text)
        .map(|record| changed_strings(None, &record))
        .unwrap_or_default();
    strings
        .iter()
        .map(|(_, text, _)| collapse(text))
        .collect::<Vec<_>>()
        .join("\n")
}

/// How often the base's `TruthCore` declares each short (last-component)
/// name.
pub fn base_declarations(checkout: &Path, base: &str) -> Result<BTreeMap<String, usize>, String> {
    let pattern = "^[[:space:]]*(@\\[[^]]*\\][[:space:]]*)?((private|protected|noncomputable|partial|unsafe|nonrec|public)[[:space:]]+)*(theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom)[[:space:]]+[^[:space:]:({]+";
    let listing = git(
        checkout,
        &[
            "grep",
            "-h",
            "-o",
            "-E",
            pattern,
            base,
            "--",
            "TruthCore/*.lean",
        ],
    )
    .or_else(|error| {
        // `git grep` exits 1 when nothing matches.
        if error.ends_with("failed: ") {
            Ok(String::new())
        } else {
            Err(error)
        }
    })?;
    let mut counts = BTreeMap::new();
    for line in listing.lines() {
        if let Some(name) = line.split_whitespace().last() {
            *counts.entry(short_name(name).to_owned()).or_insert(0) += 1;
        }
    }
    Ok(counts)
}

/// A changed prose unit: a note, or one string field of a record.
#[derive(Clone, Debug)]
pub struct Prose {
    pub path: String,
    /// The JSON pointer of a record field.
    pub field: Option<String>,
    pub text: String,
    /// The same note or field at the base, `None` when it is new. A sentence
    /// counts when the base (whitespace collapsed) does not contain it.
    pub base: Option<String>,
    /// Whether the note or record is about the diff's Lean: the diff adds
    /// the record, or the file names a changed Lean module or a record the
    /// diff adds ([`anchors`]). Claims in other prose are not checked.
    pub anchored: bool,
}

/// A resolved claim target.
#[derive(Clone, Debug, PartialEq)]
pub struct Target {
    pub kind: String,
    pub id: String,
    pub lean: String,
    /// A result's Solution module.
    pub module: Option<String>,
}

/// What a cited reference resolves to.
#[derive(Clone, Debug, PartialEq)]
pub enum Resolved {
    Target(Target),
    /// A record the diff adds, or a name the base does not declare.
    Own,
    /// No record, or a record without a Lean declaration.
    Nothing,
}

/// What a record cited before an active verb ("result X composes Y") says
/// about whose Lean the claim concerns.
#[derive(Clone, Debug, PartialEq)]
pub enum Subject {
    /// A result that existed at the base: the claim is about its Solution
    /// module (path and head text, `None` when unreadable).
    EarlierResult {
        id: String,
        module: Option<(String, String)>,
    },
    /// Another record that existed at the base: the claim is about earlier
    /// work this check cannot locate.
    Earlier,
    /// A record the diff adds, or no record.
    NotEarlier,
}

/// The diff's evidence: its changed Lean files and the resolvers.
pub struct Evidence<'a> {
    /// Changed or new Lean files, path to text.
    pub lean: &'a BTreeMap<String, String>,
    /// Base declaration counts by short name.
    pub declared: &'a BTreeMap<String, usize>,
    /// Resolves a uuid or eight-digit prefix.
    pub record: &'a dyn Fn(&str) -> Resolved,
    /// Classifies a uuid or prefix cited before an active verb.
    pub subject: &'a dyn Fn(&str) -> Subject,
    /// The base prose (whitespace collapsed) of every note or record the
    /// diff changes or deletes ([`base_prose`]): a sentence found there was
    /// moved, not written.
    pub elsewhere: &'a [String],
}

/// One reuse claim found in changed prose.
#[derive(Clone, Debug)]
pub struct Claim {
    pub location: String,
    pub verb: String,
    pub reference: String,
    pub target: Target,
    pub sentence: String,
    /// Where backing was sought: `None` for the diff's changed Lean, or the
    /// earlier result whose Solution the sentence names as the reuser.
    pub reuser: Option<String>,
    /// `Some(path: how)` when that Lean backs it.
    pub backed_by: Option<String>,
    /// [`Prose::anchored`] of the note or record the claim is in.
    pub anchored: bool,
}

impl Claim {
    /// Whether an unbacked claim fails the gate: its target is a result or
    /// a named declaration. Statement and definition targets stay advisory
    /// (module comment).
    pub fn blocking(&self) -> bool {
        matches!(self.target.kind.as_str(), "result" | "declaration")
    }
}

fn short_name(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

fn qualifier(name: &str) -> Option<&str> {
    let mut parts = name.rsplit('.');
    parts.next();
    parts.next().filter(|part| !part.is_empty())
}

fn ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\''
}

/// Whether `text` contains `name` as a whole (possibly further qualified)
/// identifier.
fn mentions(text: &str, name: &str) -> bool {
    text.match_indices(name).any(|(at, _)| {
        let before = text[..at].chars().next_back();
        let after = text[at + name.len()..].chars().next();
        !before.is_some_and(ident_char) && !after.is_some_and(ident_char)
    })
}

/// Whether the Lean `text` opens or is inside a namespace ending in `segment`.
fn opens(text: &str, segment: &str) -> bool {
    text.lines().any(|line| {
        let line = line.trim_start();
        (line.starts_with("open ") || line.starts_with("namespace ")) && mentions(line, segment)
    })
}

fn imports(text: &str, module: &str) -> bool {
    text.lines().any(|line| {
        let line = line.trim();
        let line = line.strip_prefix("public ").unwrap_or(line);
        line.strip_prefix("import ")
            .is_some_and(|rest| rest.split_whitespace().any(|item| item == module))
    })
}

/// Whether the Lean `text` imports a module whose name is a proper prefix
/// (of at least three components) of the declaration `full`.
fn imports_prefix(text: &str, full: &str) -> bool {
    let parts: Vec<&str> = full.split('.').collect();
    (3..parts.len()).any(|count| imports(text, &parts[..count].join(".")))
}

/// The first of `files` backing `target`, and how.
fn backing<'a>(
    target: &Target,
    files: impl Iterator<Item = (&'a String, &'a String)> + Clone,
    declared: &BTreeMap<String, usize>,
) -> Option<String> {
    let full = target.lean.as_str();
    let short = short_name(full);
    let qualified = qualifier(full).map(|q| format!("{q}.{short}"));
    let ambiguous = declared.get(short).copied().unwrap_or(0) > 1;
    for (path, text) in files.clone() {
        if mentions(text, full) {
            return Some(format!("{path}: names {full}"));
        }
        if let Some(qualified) = &qualified
            && mentions(text, qualified)
        {
            return Some(format!("{path}: names {qualified}"));
        }
        if mentions(text, short)
            && (!ambiguous
                || qualifier(full).is_some_and(|segment| opens(text, segment))
                || imports_prefix(text, full))
        {
            return Some(format!("{path}: names {short}"));
        }
    }
    let module = target.module.as_deref()?;
    files
        .into_iter()
        .find(|(_, text)| imports(text, module))
        .map(|(path, _)| format!("{path}: imports {module}"))
}

/// Sentence spans (byte ranges) of `text`: blank lines, headings, list
/// items, table rows and fences separate blocks; `.`, `!` or `?` followed by
/// whitespace and a character that is not lower case ends a sentence.
/// Fenced code is skipped.
fn sentences(text: &str) -> Vec<(usize, usize)> {
    let mut blocks: Vec<(usize, usize)> = Vec::new();
    let mut current: Option<(usize, usize)> = None;
    let mut fenced = false;
    let mut offset = 0;
    for line in text.split_inclusive('\n') {
        let start = offset;
        offset += line.len();
        let trimmed = line.trim();
        if trimmed.starts_with("```") {
            fenced = !fenced;
            blocks.extend(current.take());
            continue;
        }
        if fenced {
            continue;
        }
        let item = trimmed.starts_with('#')
            || trimmed.starts_with('|')
            || trimmed.starts_with('>')
            || trimmed.starts_with("- ")
            || trimmed.starts_with("* ")
            || trimmed.starts_with("+ ")
            || trimmed.split_once(". ").is_some_and(|(number, _)| {
                !number.is_empty() && number.bytes().all(|b| b.is_ascii_digit())
            });
        if trimmed.is_empty() || item {
            blocks.extend(current.take());
        }
        if trimmed.is_empty() {
            continue;
        }
        match &mut current {
            Some((_, end)) => *end = offset,
            None => current = Some((start, offset)),
        }
        if trimmed.starts_with('|') || trimmed.starts_with('#') {
            blocks.extend(current.take());
        }
    }
    blocks.extend(current);
    const ABBREVIATIONS: &[&str] = &[
        "e.g.", "i.e.", "cf.", "vs.", "al.", "no.", "p.", "pp.", "ch.", "art.", "q.", "a.", "ad.",
    ];
    let mut spans = Vec::new();
    for (start, end) in blocks {
        let block = &text[start..end];
        let mut from = 0;
        let chars: Vec<(usize, char)> = block.char_indices().collect();
        for (index, &(at, c)) in chars.iter().enumerate() {
            if !matches!(c, '.' | '!' | '?') {
                continue;
            }
            let Some(&(_, space)) = chars.get(index + 1) else {
                continue;
            };
            if !space.is_whitespace() {
                continue;
            }
            let next = chars[index + 1..].iter().find(|(_, c)| !c.is_whitespace());
            if next.is_some_and(|(_, c)| c.is_lowercase()) {
                continue;
            }
            let word_start = block[..at].rfind(char::is_whitespace).map_or(0, |i| i + 1);
            let word = block[word_start..=at].to_lowercase();
            let word = word.trim_start_matches(['(', '[', '*', '_']);
            if c == '.' && ABBREVIATIONS.contains(&word) {
                continue;
            }
            spans.push((start + from, start + at + 1));
            from = at + 1;
        }
        if block[from..].trim().is_empty() {
            continue;
        }
        spans.push((start + from, end));
    }
    spans
}

fn line_of(text: &str, at: usize) -> usize {
    text[..at].matches('\n').count() + 1
}

/// Whether the text after `before` lies inside quotation marks: a quoted
/// claim is mentioned, not made.
fn quoted(before: &str) -> bool {
    before.matches('"').count() % 2 == 1
        || before.matches('\u{201c}').count() > before.matches('\u{201d}').count()
}

/// A reuse verb in a sentence: its text and the byte range to search for
/// references (after it, or before it for a passive form).
fn verbs(sentence: &str) -> Vec<(String, bool, (usize, usize))> {
    static VERB: OnceLock<Regex> = OnceLock::new();
    static HEDGE: OnceLock<Regex> = OnceLock::new();
    static PASSIVE: OnceLock<Regex> = OnceLock::new();
    static CLAUSE: OnceLock<Regex> = OnceLock::new();
    let verb = regex(
        &VERB,
        r"(?i)(?<![/.\w-])(re-?us(?:es|ed|ing|e)|buil(?:ds?|t|ding)\s+(?:directly\s+)?(?:up)?on|import(?:s|ed|ing)|compos(?:es|ed|ing|e))(?![/\w-]|\.\w|\s+(?:of|it|them|this|these|those|which)\b)",
    );
    let hedge = regex(
        &HEDGE,
        r"(?i)(?:\b(?:not|no|never|without|nor|instead\s+of|rather\s+than|should|could|would|might|must|to|can|cannot|whether|if)|n't)\s+(?:\w+\s+){0,2}$",
    );
    let clause = regex(
        &CLAUSE,
        r"(?i);|\s[—–]\s|\s--\s|,\s+(?:which|while|but|whereas)\b|\s(?:and|but)\s+(?:is|are|was|were|has|have)\s",
    );
    let passive = regex(
        &PASSIVE,
        r"(?i)\b(?:is|are|was|were|be|been|being)\s+(?:\w+\s+)?$",
    );
    let mut found = Vec::new();
    for matched in verb.find_iter(sentence).filter_map(Result::ok) {
        let before = &sentence[..matched.start()];
        if hedge.is_match(before).unwrap_or(false) || quoted(before) {
            continue;
        }
        let word = matched.as_str().to_lowercase();
        let is_passive = ["reused", "re-used", "imported", "composed"].contains(&word.as_str())
            && passive.is_match(before).unwrap_or(false);
        let range = if is_passive {
            (0, matched.start())
        } else {
            // The objects end with the clause.
            let rest = &sentence[matched.end()..];
            let end = clause
                .find(rest)
                .ok()
                .flatten()
                .map_or(sentence.len(), |found| matched.end() + found.start());
            (matched.end(), end)
        };
        found.push((matched.as_str().to_owned(), !is_passive, range));
    }
    found
}

/// The references in `text`: record ids (uuid or eight hex digits with a
/// letter) and backticked Lean names, with their byte offsets.
fn references(text: &str) -> Vec<(usize, String, bool)> {
    static ID: OnceLock<Regex> = OnceLock::new();
    static NAME: OnceLock<Regex> = OnceLock::new();
    let id = regex(
        &ID,
        r"(?<![0-9A-Za-z-])([0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}|[0-9a-f]{8})(?![0-9A-Za-z])",
    );
    let name = regex(&NAME, r"`([A-Za-z_][A-Za-z0-9_'.]*)`");
    let mut found = Vec::new();
    for matched in id.find_iter(text).filter_map(Result::ok) {
        let token = matched.as_str();
        if token.len() == 8 && !token.bytes().any(|b| b.is_ascii_lowercase()) {
            continue;
        }
        found.push((matched.start(), token.to_owned(), true));
    }
    for captures in name.captures_iter(text).filter_map(Result::ok) {
        let Some(inner) = captures.get(1) else {
            continue;
        };
        let token = inner.as_str().trim_end_matches('.');
        let label_like = token
            .bytes()
            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_');
        let lean_like = token.contains('.') || token.chars().skip(1).any(char::is_uppercase);
        if label_like
            || !lean_like
            || token.len() == 8 && token.bytes().all(|b| b.is_ascii_hexdigit())
        {
            continue;
        }
        found.push((inner.start(), token.to_owned(), false));
    }
    found.sort();
    found
}

fn collapse(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Every reuse claim in `prose` whose target exists at the base, checked
/// against `evidence`; the second value counts references that resolved to
/// the diff's own records or to nothing, or whose reuser is earlier work
/// the check cannot locate.
pub fn claims(prose: &[Prose], evidence: &Evidence) -> (Vec<Claim>, usize) {
    let mut out = Vec::new();
    let mut skipped = 0;
    for unit in prose {
        let base = unit.base.as_deref().map(collapse);
        for (start, end) in sentences(&unit.text) {
            let sentence = &unit.text[start..end];
            let flat = collapse(sentence);
            if base.as_deref().is_some_and(|base| base.contains(&flat))
                || evidence.elsewhere.iter().any(|base| base.contains(&flat))
            {
                continue;
            }
            let mut seen = BTreeSet::new();
            for (verb, active, (from, to)) in verbs(sentence) {
                // "Result X composes Y": the reuser is X, not the diff.
                let mut reuser = None;
                let mut earlier = false;
                if active {
                    // The record cited nearest before the verb.
                    let nearest = references(&sentence[..from])
                        .into_iter()
                        .rfind(|(_, _, is_id)| *is_id);
                    if let Some((_, token, _)) = nearest {
                        match (evidence.subject)(&token) {
                            Subject::EarlierResult { id, module } => {
                                reuser = Some((id, module));
                            }
                            Subject::Earlier => earlier = true,
                            Subject::NotEarlier => {}
                        }
                    }
                }
                for (at, reference, is_id) in references(&sentence[from..to]) {
                    if !seen.insert(reference.clone()) {
                        continue;
                    }
                    let resolved = if is_id {
                        (evidence.record)(&reference)
                    } else if evidence
                        .declared
                        .get(short_name(&reference))
                        .copied()
                        .unwrap_or(0)
                        == 0
                    {
                        Resolved::Own
                    } else {
                        Resolved::Target(Target {
                            kind: "declaration".into(),
                            id: reference.clone(),
                            lean: reference.clone(),
                            module: None,
                        })
                    };
                    let Resolved::Target(target) = resolved else {
                        skipped += 1;
                        continue;
                    };
                    if earlier && reuser.is_none() {
                        skipped += 1;
                        continue;
                    }
                    let location = match &unit.field {
                        Some(field) => format!("{}#{field}", unit.path),
                        None => format!("{}:{}", unit.path, line_of(&unit.text, start + from + at)),
                    };
                    let snippet = if flat.chars().count() > 220 {
                        format!("{}...", flat.chars().take(217).collect::<String>())
                    } else {
                        flat.clone()
                    };
                    let backed_by = match &reuser {
                        Some((_, Some((path, text)))) => {
                            backing(&target, std::iter::once((path, text)), evidence.declared)
                        }
                        Some((_, None)) => None,
                        None => backing(&target, evidence.lean.iter(), evidence.declared),
                    };
                    out.push(Claim {
                        location,
                        verb: verb.clone(),
                        reference,
                        target,
                        sentence: snippet,
                        reuser: reuser.as_ref().map(|(id, _)| id.clone()),
                        backed_by,
                        anchored: unit.anchored,
                    });
                }
            }
        }
    }
    (out, skipped)
}

/// The string fields of `head` (JSON pointer, text, base text) that `base`
/// lacks or holds with another value.
pub fn changed_strings(
    base: Option<&Value>,
    head: &Value,
) -> Vec<(String, String, Option<String>)> {
    type Found = Vec<(String, String, Option<String>)>;
    fn walk(base: Option<&Value>, head: &Value, pointer: String, out: &mut Found) {
        match head {
            Value::String(text) => {
                let before = base.and_then(Value::as_str);
                if before != Some(text.as_str()) {
                    out.push((pointer, text.clone(), before.map(str::to_owned)));
                }
            }
            Value::Array(items) => {
                for (index, item) in items.iter().enumerate() {
                    let base_item = base.and_then(|b| b.get(index));
                    walk(base_item, item, format!("{pointer}/{index}"), out);
                }
            }
            Value::Object(map) => {
                for (key, item) in map {
                    let base_item = base.and_then(|b| b.get(key));
                    walk(base_item, item, format!("{pointer}/{key}"), out);
                }
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    walk(base, head, String::new(), &mut out);
    out
}

/// Resolves uuids and prefixes against the head's result, statement and
/// definition records (and, as reusers only, arguments); a record missing at
/// the base is the diff's own.
pub struct Records {
    head: Tree,
    /// Head file stem (uuid) and its directory, per kind.
    files: Vec<(String, &'static str, &'static str, &'static str)>,
    base: BTreeSet<String>,
}

impl Records {
    pub fn new(head: &Tree, base: &Tree) -> Self {
        let mut files = Vec::new();
        let mut at_base = BTreeSet::new();
        let kinds = TARGET_KINDS
            .iter()
            .copied()
            .chain([("arguments", "argument", "")]);
        for (directory, kind, field) in kinds {
            let directory_path = format!("corpus/{directory}");
            for name in head.names(&directory_path) {
                if let Some(stem) = name.strip_suffix(".json") {
                    files.push((stem.to_owned(), directory, kind, field));
                }
            }
            for name in base.names(&directory_path) {
                if let Some(stem) = name.strip_suffix(".json") {
                    at_base.insert(stem.to_owned());
                }
            }
        }
        files.sort();
        Records {
            head: head.clone(),
            files,
            base: at_base,
        }
    }

    fn find(&self, token: &str) -> Option<&(String, &'static str, &'static str, &'static str)> {
        let mut matching = self
            .files
            .iter()
            .filter(|(stem, ..)| stem.starts_with(token));
        let found = matching.next()?;
        matching.next().is_none().then_some(found)
    }

    fn record(&self, directory: &str, stem: &str) -> Option<Value> {
        self.head
            .read(&format!("corpus/{directory}/{stem}.json"))
            .and_then(|text| serde_json::from_str::<Value>(&text).ok())
    }

    /// A cited record as a reuse target.
    pub fn resolve(&self, token: &str) -> Resolved {
        let Some((stem, directory, kind, field)) = self.find(token) else {
            return Resolved::Nothing;
        };
        if field.is_empty() {
            return Resolved::Nothing;
        }
        if !self.base.contains(stem) {
            return Resolved::Own;
        }
        let Some(record) = self.record(directory, stem) else {
            return Resolved::Nothing;
        };
        let lean = record[*field].as_str().unwrap_or_default();
        if lean.is_empty() {
            return Resolved::Nothing;
        }
        Resolved::Target(Target {
            kind: (*kind).to_owned(),
            id: stem.clone(),
            lean: lean.to_owned(),
            module: record["solution_module"].as_str().map(str::to_owned),
        })
    }

    /// A record cited before an active reuse verb, as the reuser.
    pub fn subject(&self, token: &str) -> Subject {
        let Some((stem, directory, kind, _)) = self.find(token) else {
            return Subject::NotEarlier;
        };
        if !self.base.contains(stem) {
            return Subject::NotEarlier;
        }
        if *kind != "result" {
            return Subject::Earlier;
        }
        let module = self
            .record(directory, stem)
            .and_then(|record| record["solution_module"].as_str().map(str::to_owned))
            .and_then(|module| {
                let path = format!("{}.lean", module.replace('.', "/"));
                self.head.read(&path).map(|text| (path, text))
            });
        Subject::EarlierResult {
            id: stem.clone(),
            module,
        }
    }
}

/// Whether `path` is prose this check reads: a note, or a record
/// (`corpus/<kind>/<file>.json`; generated files such as
/// `corpus/sense-inclusions.json` are not records).
fn is_prose(path: &str) -> bool {
    (path.starts_with("docs/notes/") && path.ends_with(".md"))
        || (path.starts_with("corpus/")
            && path.ends_with(".json")
            && path.matches('/').count() == 2)
}

/// Whether `path` is Lean whose references can back a claim: any Lean file
/// (a scratch module too) except the generated import aggregators and build
/// output.
fn is_lean(path: &str) -> bool {
    path.ends_with(".lean")
        && !path.starts_with("TruthCore/Imports/")
        && !path.split('/').any(|part| part == ".lake")
}

/// Module path segments too generic to identify a module in prose.
const GENERIC_SEGMENTS: &[&str] = &[
    "Solution",
    "Challenge",
    "Control",
    "Controls",
    "ControlProofs",
    "Proofs",
    "Basic",
    "Restatement",
];

/// The names by which prose can refer to the diff's Lean work: for each
/// changed Lean file its path, its dotted module name (with and without the
/// root namespace) and its last distinctive path segment; for each record
/// the diff adds, its uuid and eight-digit prefix.
pub fn anchors(changed: &[String], base: &Tree) -> Vec<String> {
    let mut names = BTreeSet::new();
    for path in changed {
        if is_lean(path) {
            let stem = path.strip_suffix(".lean").unwrap_or(path);
            let module = stem.replace('/', ".");
            if let Some((_, rest)) = module.split_once('.') {
                names.insert(rest.to_owned());
            }
            if let Some(segment) = stem
                .rsplit('/')
                .find(|segment| !GENERIC_SEGMENTS.contains(segment) && !stem.starts_with(segment))
            {
                names.insert(segment.to_owned());
            }
            names.insert(module);
            names.insert(path.clone());
        } else if let Some(stem) = new_record(path, base) {
            if let Some(prefix) = stem.get(..8) {
                names.insert(prefix.to_owned());
            }
            names.insert(stem.to_owned());
        }
    }
    names.into_iter().collect()
}

/// The file stem of `path` when it is a record the base lacks.
fn new_record<'a>(path: &'a str, base: &Tree) -> Option<&'a str> {
    let stem = path.strip_prefix("corpus/")?.strip_suffix(".json")?;
    let (_, stem) = stem.split_once('/')?;
    (!stem.contains('/') && base.read(path).is_none()).then_some(stem)
}

/// The changed prose units and Lean files between `base` and `head`.
pub fn collect(
    changed: &[String],
    base: &Tree,
    head: &Tree,
) -> (Vec<Prose>, BTreeMap<String, String>) {
    let mut prose = Vec::new();
    let mut lean = BTreeMap::new();
    let anchors = anchors(changed, base);
    for path in changed {
        if is_lean(path) {
            if let Some(text) = head.read(path) {
                lean.insert(path.clone(), text);
            }
            continue;
        }
        if !is_prose(path) {
            continue;
        }
        let Some(text) = head.read(path) else {
            continue;
        };
        let before = base.read(path);
        let named = anchors.iter().any(|name| mentions(&text, name));
        if path.ends_with(".md") {
            prose.push(Prose {
                path: path.clone(),
                field: None,
                text,
                base: before,
                anchored: named,
            });
        } else if let Ok(record) = serde_json::from_str::<Value>(&text) {
            let anchored = named || before.is_none();
            let base_record = before.and_then(|before| serde_json::from_str::<Value>(&before).ok());
            for (pointer, field_text, base_text) in changed_strings(base_record.as_ref(), &record) {
                // Ids, labels without spaces and other tokens carry no claim.
                if !field_text.contains(char::is_whitespace) {
                    continue;
                }
                prose.push(Prose {
                    path: path.clone(),
                    field: Some(pointer),
                    text: field_text,
                    base: base_text,
                    anchored,
                });
            }
        }
    }
    (prose, lean)
}

/// The three honest ways to resolve a failing claim, printed once after the
/// `fail: reuse:` lines.
pub const RESOLUTIONS: &str = "\
Resolve each `fail: reuse:` line in one of three ways:
  1. back the claim in Lean: name the cited theorem or declaration (for a result, or import its Solution module) in a Lean file of this diff;
  2. correct the prose to what was done: if the diff restates, re-proves or only resembles the earlier work, say so (\"restates\", \"is analogous to\") with the id and name the difference;
  3. if earlier work does the reuse, name it as the subject (\"result <id> composes <id>\"): the claim is then checked against that result's Solution.
Sentences the base already has never fail. Rule: docs/systematic-corpus-loop.md#reuse-review";

/// Whether `claim` can be checked: its note or record is about the diff's
/// Lean ([`Prose::anchored`]), and it names an earlier result as its reuser
/// (checked against that result's Solution) or the diff changes a Lean file.
fn checkable(claim: &Claim, lean: &BTreeMap<String, String>) -> bool {
    claim.anchored && (claim.reuser.is_some() || !lean.is_empty())
}

/// The claims that fail the gate: checkable, unbacked and
/// [blocking](Claim::blocking).
pub fn failing<'a>(claims: &'a [Claim], lean: &BTreeMap<String, String>) -> Vec<&'a Claim> {
    claims
        .iter()
        .filter(|claim| checkable(claim, lean) && claim.backed_by.is_none() && claim.blocking())
        .collect()
}

/// The report: JSON value and text. An unbacked claim prints as a
/// `fail: reuse:` line when it fails the gate and as a `scout: reuse:` line
/// when it is advisory.
pub fn report(
    claims: &[Claim],
    skipped: usize,
    lean: &BTreeMap<String, String>,
    prose_units: usize,
    base: &str,
    head: &str,
) -> (Value, String) {
    let checkable = |claim: &Claim| checkable(claim, lean);
    let unchecked = claims.iter().filter(|claim| !checkable(claim)).count();
    let unbacked: Vec<&Claim> = claims
        .iter()
        .filter(|claim| checkable(claim) && claim.backed_by.is_none())
        .collect();
    let failing = failing(claims, lean);
    let entries: Vec<Value> = claims
        .iter()
        .map(|claim| {
            json!({
                "location": claim.location,
                "verb": claim.verb,
                "reference": claim.reference,
                "target": {"kind": claim.target.kind, "id": claim.target.id,
                           "lean": claim.target.lean, "module": claim.target.module},
                "sentence": claim.sentence,
                "status": if !checkable(claim) { "unchecked" } else if claim.backed_by.is_some() { "backed" } else { "unbacked" },
                "blocking": claim.blocking(),
                "anchored": claim.anchored,
                "reuser": claim.reuser,
                "backed_by": claim.backed_by,
            })
        })
        .collect();
    let value = json!({
        "schema_version": 2,
        "ok": failing.is_empty(),
        "base": base,
        "head": head,
        "changed_lean": lean.keys().collect::<Vec<_>>(),
        "prose_units": prose_units,
        "claims": entries,
        "unbacked": unbacked.len(),
        "failing": failing.len(),
        "unchecked": unchecked,
        "skipped_references": skipped,
    });
    let mut lines = vec![format!(
        "reuse-claims (gate; reuse audit 2026-12-10): {} reuse claim{} on earlier records or declarations in {} changed prose unit{} since {base}; {} changed Lean file{}{}",
        claims.len(),
        if claims.len() == 1 { "" } else { "s" },
        prose_units,
        if prose_units == 1 { "" } else { "s" },
        lean.len(),
        if lean.len() == 1 { "" } else { "s" },
        if unchecked > 0 {
            format!(
                "; {} backed, {} unbacked, {unchecked} unchecked (no changed Lean, or prose that names no changed Lean module or new record)",
                claims.len() - unbacked.len() - unchecked,
                unbacked.len()
            )
        } else {
            format!(
                "; {} backed, {} unbacked",
                claims.len() - unbacked.len(),
                unbacked.len()
            )
        }
    )];
    for claim in claims.iter().filter(|claim| claim.backed_by.is_some()) {
        lines.push(format!(
            "backed: {}: {} {} ({}) <- {}",
            claim.location,
            claim.target.kind,
            claim.reference,
            claim.target.lean,
            claim.backed_by.as_deref().unwrap_or_default()
        ));
    }
    let line = |prefix: &str, claim: &Claim| {
        let module = claim
            .target
            .module
            .as_deref()
            .map(|module| format!(" or imports {module}"))
            .unwrap_or_default();
        let scope = match &claim.reuser {
            Some(id) => format!("the Solution of result {id} does not name it"),
            None => "no changed Lean file names it".to_owned(),
        };
        format!(
            "{prefix}: reuse: {}: \"{}\" claims reuse ({}) of {} {} ({}); {scope}{module}",
            claim.location,
            claim.sentence,
            claim.verb,
            claim.target.kind,
            claim.reference,
            claim.target.lean
        )
    };
    for claim in unbacked.iter().filter(|claim| !claim.blocking()) {
        lines.push(format!(
            "{} (advisory: a {} stands for a sense; cite the declaration the Lean uses, or reword)",
            line("scout", claim),
            claim.target.kind
        ));
    }
    for claim in &failing {
        lines.push(line("fail", claim));
    }
    if !failing.is_empty() {
        lines.push(format!(
            "reuse-claims: FAILED: {} reuse claim{} in new or changed prose {} not backed by Lean.",
            failing.len(),
            if failing.len() == 1 { "" } else { "s" },
            if failing.len() == 1 { "is" } else { "are" },
        ));
        lines.push(RESOLUTIONS.to_owned());
    }
    (value, lines.join("\n"))
}

#[cfg(test)]
mod tests {
    use super::*;

    const IDENTITY: &str = "28f1b4f2-2468-4382-99ae-97498f1a98e0";
    const POSTERIOR: &str = "697e2177-62a3-4c3c-b7c3-c4032f2bcf7a";

    fn target(id: &str, lean: &str, module: Option<&str>) -> Resolved {
        Resolved::Target(Target {
            kind: "result".into(),
            id: id.into(),
            lean: lean.into(),
            module: module.map(str::to_owned),
        })
    }

    fn resolver(token: &str) -> Resolved {
        match token {
            t if IDENTITY.starts_with(t) => target(
                IDENTITY,
                "TruthCore.Results.Causality.ImitabilityPlurality.identityAndRankingLaws",
                Some("TruthCore.Results.Causality.ImitabilityPlurality.Solution"),
            ),
            t if POSTERIOR.starts_with(t) => target(
                POSTERIOR,
                "TruthCore.Results.Causality.IntentionalUnity.posteriorConstitutionLaws",
                Some("TruthCore.Results.Causality.IntentionalUnity.Solution"),
            ),
            "aaaabbbb" => Resolved::Own,
            _ => Resolved::Nothing,
        }
    }

    /// `cccc0001` is an earlier result whose Solution names the posterior
    /// law; `dddd0002` an earlier argument.
    fn subjects(token: &str) -> Subject {
        match token {
            "cccc0001" => Subject::EarlierResult {
                id: "cccc0001".into(),
                module: Some(("TruthCore/Results/C/Solution.lean".into(), SOLUTION.into())),
            },
            "dddd0002" => Subject::Earlier,
            _ => Subject::NotEarlier,
        }
    }

    fn declared() -> BTreeMap<String, usize> {
        [
            ("identityAndRankingLaws", 1),
            ("posteriorConstitutionLaws", 1),
            ("controls", 4),
            ("Screening", 1),
        ]
        .into_iter()
        .map(|(name, count)| (name.to_owned(), count))
        .collect()
    }

    fn note(text: &str) -> Prose {
        Prose {
            path: "docs/notes/x.md".into(),
            field: None,
            text: text.into(),
            base: None,
            anchored: true,
        }
    }

    fn run(prose: &[Prose], lean: &[(&str, &str)]) -> Vec<Claim> {
        let lean: BTreeMap<String, String> = lean
            .iter()
            .map(|(path, text)| ((*path).to_owned(), (*text).to_owned()))
            .collect();
        let declared = declared();
        let evidence = Evidence {
            lean: &lean,
            declared: &declared,
            record: &resolver,
            subject: &subjects,
            elsewhere: &[],
        };
        claims(prose, &evidence).0
    }

    const SOLUTION: &str = "import TruthCore.Results.Causality.IntentionalUnity.Solution\n\
        theorem x : True := by\n  exact (TruthCore.Results.Causality.IntentionalUnity.posteriorConstitutionLaws _).1\n";

    #[test]
    fn the_2250_note_flags_only_the_unused_result() {
        // The #2250 note's sentence, with its line breaks.
        let text = "All checks pass. The older\n[posterior-constitution result](../../corpus/results/697e2177-62a3-4c3c-b7c3-c4032f2bcf7a.json)\nand [identity/ranking result](../../corpus/results/28f1b4f2-2468-4382-99ae-97498f1a98e0.json)\nare reused. These checks certify the formal consequences.\n";
        let found = run(
            &[note(text)],
            &[("TruthCore/Results/A/Solution.lean", SOLUTION)],
        );
        assert_eq!(found.len(), 2);
        let by_id: BTreeMap<&str, &Claim> = found
            .iter()
            .map(|claim| (&claim.target.id[..8], claim))
            .collect();
        assert!(by_id["697e2177"].backed_by.is_some());
        assert!(by_id["28f1b4f2"].backed_by.is_none());
        assert_eq!(by_id["28f1b4f2"].location, "docs/notes/x.md:3");
    }

    #[test]
    fn module_import_backs_a_result_and_hedges_are_not_claims() {
        let text = "This module imports result 28f1b4f2. It does not reuse 697e2177. A later PR should reuse 697e2177.";
        let lean = "import TruthCore.Results.Causality.ImitabilityPlurality.Solution\n";
        let found = run(&[note(text)], &[("TruthCore/X.lean", lean)]);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].reference, "28f1b4f2");
        assert!(found[0].backed_by.as_deref().unwrap().contains("imports"));
    }

    #[test]
    fn active_claims_look_after_the_verb_and_skip_own_records() {
        let text = "Result aaaabbbb composes `IntentionalUnity.posteriorConstitutionLaws` and builds on `RevisionUptake.Screening`.";
        let found = run(&[note(text)], &[("TruthCore/X.lean", SOLUTION)]);
        let refs: Vec<(&str, bool)> = found
            .iter()
            .map(|claim| (claim.reference.as_str(), claim.backed_by.is_some()))
            .collect();
        assert_eq!(
            refs,
            vec![
                ("IntentionalUnity.posteriorConstitutionLaws", true),
                ("RevisionUptake.Screening", false)
            ]
        );
    }

    #[test]
    fn an_earlier_reuser_is_checked_in_its_own_solution() {
        let text = "Result cccc0001 composes 697e2177 and 28f1b4f2. Argument dddd0002 composes 28f1b4f2. \
            After cccc0001, the new result aaaabbbb composes 28f1b4f2.";
        let found = run(&[note(text)], &[]);
        let refs: Vec<(&str, Option<&str>, bool)> = found
            .iter()
            .map(|claim| {
                (
                    claim.reference.as_str(),
                    claim.reuser.as_deref(),
                    claim.backed_by.is_some(),
                )
            })
            .collect();
        assert_eq!(
            refs,
            vec![
                ("697e2177", Some("cccc0001"), true),
                ("28f1b4f2", Some("cccc0001"), false),
                ("28f1b4f2", None, false)
            ]
        );
    }

    #[test]
    fn ambiguous_short_names_need_a_qualifier_or_open_namespace() {
        let text = "It reuses `IntentionalExemplarExtension.controls`.";
        let bare = run(
            &[note(text)],
            &[("TruthCore/X.lean", "theorem y := controls\n")],
        );
        assert!(bare[0].backed_by.is_none());
        let opened = run(
            &[note(text)],
            &[(
                "TruthCore/X.lean",
                "open TruthCore.IntentionalExemplarExtension\ntheorem y := controls\n",
            )],
        );
        assert!(opened[0].backed_by.is_some());
    }

    #[test]
    fn sentences_the_base_has_and_unknown_names_are_skipped() {
        let mut unit = note("Old text\nreuses 28f1b4f2.\n\nNew text reuses 697e2177.\n");
        unit.base = Some("Old text reuses\n28f1b4f2.\n".into());
        let found = run(&[unit], &[("TruthCore/X.lean", "")]);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].reference, "697e2177");
        let unknown = run(
            &[note("It reuses `NotDeclaredAnywhere` and 20261129.")],
            &[],
        );
        assert!(unknown.is_empty());
    }

    #[test]
    fn nouns_paths_and_pronouns_are_not_claims() {
        let text = "See TruthCore/Imports/Causality.lean for 28f1b4f2. The whole is composed of 697e2177. \
            Direct existential import, via `IntentionalUnity.posteriorConstitutionLaws`. \
            Statements built on them (for example 28f1b4f2) differ.";
        assert!(run(&[note(text)], &[]).is_empty());
    }

    #[test]
    fn objects_end_with_the_clause() {
        let text = "It reuses `IntentionalUnity.posteriorConstitutionLaws` on new episodes and is placed as a diagnostic of 28f1b4f2. \
            Hume's cause (reuse lemmas to the readings); a premise 28f1b4f2 stays open.";
        let found = run(&[note(text)], &[("TruthCore/X.lean", SOLUTION)]);
        let refs: Vec<&str> = found.iter().map(|claim| claim.reference.as_str()).collect();
        assert_eq!(refs, vec!["IntentionalUnity.posteriorConstitutionLaws"]);
    }

    #[test]
    fn an_imported_declaring_module_disambiguates_a_short_name() {
        let target = Target {
            kind: "declaration".into(),
            id: "x".into(),
            lean: "TruthCore.Causality.Frame.CausalityFrame.controls".into(),
            module: None,
        };
        let lean = BTreeMap::from([(
            "TruthCore/X.lean".to_owned(),
            "import TruthCore.Causality.Frame\ntheorem y := F.controls\n".to_owned(),
        )]);
        assert!(backing(&target, lean.iter(), &declared()).is_some());
    }

    #[test]
    fn generated_corpus_files_and_build_output_are_not_read() {
        assert!(is_prose("corpus/attempts/x.json"));
        assert!(!is_prose("corpus/sense-inclusions.json"));
        assert!(is_lean("Scratch/q44/Supply.lean"));
        assert!(!is_lean("TruthCore/Imports/Causality.lean"));
        assert!(!is_lean(".lake/packages/x/Y.lean"));
    }

    #[test]
    fn sentences_respect_abbreviations_and_tables() {
        let text =
            "It reuses, e.g. 28f1b4f2, the law.\n| a | reuses 697e2177 |\n| b | 28f1b4f2 |\n";
        let found = run(&[note(text)], &[]);
        let refs: Vec<&str> = found.iter().map(|claim| claim.reference.as_str()).collect();
        assert_eq!(refs, vec!["28f1b4f2", "697e2177"]);
    }

    #[test]
    fn changed_strings_keep_their_base_text() {
        let base = json!({"summary": "old", "evidence": [{"note": "same"}]});
        let head = json!({"summary": "new", "evidence": [{"note": "same"}, {"note": "added"}]});
        assert_eq!(
            changed_strings(Some(&base), &head),
            vec![
                ("/evidence/1/note".to_owned(), "added".to_owned(), None),
                (
                    "/summary".to_owned(),
                    "new".to_owned(),
                    Some("old".to_owned())
                )
            ]
        );
    }

    #[test]
    fn the_gate_fails_only_on_checkable_unbacked_result_and_declaration_claims() {
        let none = BTreeMap::new();
        let lean = BTreeMap::from([("TruthCore/X.lean".to_owned(), String::new())]);
        // No changed Lean: unchecked, never failing.
        let found = run(&[note("The result 28f1b4f2 is reused.")], &[]);
        let (value, printed) = report(&found, 0, &none, 1, "B", "working tree");
        assert_eq!(value["claims"][0]["status"], "unchecked");
        assert_eq!(value["ok"], true);
        assert!(failing(&found, &none).is_empty());
        assert!(!printed.contains("fail: reuse:"));
        // A changed Lean file that does not name the result: the gate fails.
        let found = run(
            &[note("The result 28f1b4f2 is reused.")],
            &[("TruthCore/X.lean", "")],
        );
        let (value, printed) = report(&found, 0, &lean, 1, "B", "working tree");
        assert_eq!(value["unbacked"], 1);
        assert_eq!(value["failing"], 1);
        assert_eq!(value["ok"], false);
        assert_eq!(failing(&found, &lean).len(), 1);
        assert!(printed.contains(
            "fail: reuse: docs/notes/x.md:1: \"The result 28f1b4f2 is reused.\" claims reuse (reused) of result 28f1b4f2 (TruthCore.Results.Causality.ImitabilityPlurality.identityAndRankingLaws); no changed Lean file names it or imports TruthCore.Results.Causality.ImitabilityPlurality.Solution"
        ));
        assert!(printed.contains(
            "reuse-claims: FAILED: 1 reuse claim in new or changed prose is not backed by Lean."
        ));
        assert!(printed.ends_with(RESOLUTIONS));
        // A named declaration fails too.
        let found = run(
            &[note("It builds on `RevisionUptake.Screening`.")],
            &[("TruthCore/X.lean", "")],
        );
        assert_eq!(failing(&found, &lean).len(), 1);
        // An earlier reuser is checked without changed Lean.
        let found = run(&[note("Result cccc0001 composes 28f1b4f2.")], &[]);
        let (_, printed) = report(&found, 0, &none, 1, "B", "working tree");
        assert!(printed.contains("fail: reuse:"));
        assert!(printed.contains("the Solution of result cccc0001 does not name it"));
        // A backed claim passes.
        let found = run(
            &[note("The result 697e2177 is reused.")],
            &[("TruthCore/X.lean", SOLUTION)],
        );
        let solution = BTreeMap::from([("TruthCore/X.lean".to_owned(), SOLUTION.to_owned())]);
        let (value, printed) = report(&found, 0, &solution, 1, "B", "working tree");
        assert_eq!(value["ok"], true);
        assert!(printed.contains("backed: docs/notes/x.md:1:"));
        assert!(!printed.contains("FAILED"));
    }

    #[test]
    fn an_unbacked_claim_on_a_definition_is_advisory() {
        let resolve = |_: &str| {
            Resolved::Target(Target {
                kind: "definition".into(),
                id: "75d4dd78-c070-4961-8130-6b0d248863c3".into(),
                lean: "TruthCore.Causality.ImitabilityPlurality.Control.OneActApprehendsModes"
                    .into(),
                module: None,
            })
        };
        let lean = BTreeMap::from([("TruthCore/X.lean".to_owned(), String::new())]);
        let declared = declared();
        let evidence = Evidence {
            lean: &lean,
            declared: &declared,
            record: &resolve,
            subject: &subjects,
            elsewhere: &[],
        };
        let (found, _) = claims(
            &[note("Reuses the role/realizer distinction 75d4dd78.")],
            &evidence,
        );
        assert_eq!(found.len(), 1);
        assert!(!found[0].blocking());
        let (value, printed) = report(&found, 0, &lean, 1, "B", "working tree");
        assert_eq!(value["unbacked"], 1);
        assert_eq!(value["failing"], 0);
        assert_eq!(value["ok"], true);
        assert!(printed.contains("scout: reuse: docs/notes/x.md:1:"));
        assert!(!printed.contains("fail: reuse:"));
    }

    #[test]
    fn prose_that_is_not_about_the_diff_and_quoted_claims_are_not_checked() {
        let lean = BTreeMap::from([("TruthCore/X.lean".to_owned(), String::new())]);
        // An audit note in a diff that changes unrelated Lean.
        let mut audit = note("The result 28f1b4f2 is reused. Result cccc0001 composes 28f1b4f2.");
        audit.anchored = false;
        let declared = declared();
        let evidence = Evidence {
            lean: &lean,
            declared: &declared,
            record: &resolver,
            subject: &subjects,
            elsewhere: &[],
        };
        let (found, _) = claims(&[audit], &evidence);
        assert_eq!(found.len(), 2);
        assert!(failing(&found, &lean).is_empty());
        let (value, printed) = report(&found, 0, &lean, 1, "B", "working tree");
        assert_eq!(value["unchecked"], 2);
        assert_eq!(value["ok"], true);
        assert!(!printed.contains("fail: reuse:"));
        // A quoted claim is a mention.
        let quoting = "The note says result 28f1b4f2 \"is reused\", and \u{201c}the reused `RevisionUptake.Screening`\u{201d} too.";
        assert!(run(&[note(quoting)], &[("TruthCore/X.lean", "")]).is_empty());
    }

    #[test]
    fn anchors_name_changed_lean_modules_and_new_records() {
        let directory =
            std::env::temp_dir().join(format!("truth-reuse-anchors-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(directory.join("corpus/results")).unwrap();
        std::fs::write(directory.join("corpus/results/old00000-1.json"), "{}").unwrap();
        let base = Tree::Worktree(directory.clone());
        let changed = [
            "TruthCore/Results/Causality/ApprehensionOrigin/Solution.lean".to_owned(),
            "corpus/results/old00000-1.json".to_owned(),
            "corpus/results/new00000-2.json".to_owned(),
            "corpus/sense-inclusions.json".to_owned(),
        ];
        let found = anchors(&changed, &base);
        let _ = std::fs::remove_dir_all(&directory);
        for name in [
            "TruthCore/Results/Causality/ApprehensionOrigin/Solution.lean",
            "TruthCore.Results.Causality.ApprehensionOrigin.Solution",
            "Results.Causality.ApprehensionOrigin.Solution",
            "ApprehensionOrigin",
            "new00000-2",
            "new00000",
        ] {
            assert!(found.iter().any(|anchor| anchor == name), "{name}");
        }
        assert!(!found.iter().any(|anchor| anchor == "Solution"));
        assert!(!found.iter().any(|anchor| anchor.starts_with("old00000")));
        assert!(mentions(
            "See `ApprehensionOrigin.lean`.",
            "ApprehensionOrigin"
        ));
        assert!(!mentions(
            "See `ApprehensionOriginAccessible`.",
            "ApprehensionOrigin"
        ));
    }

    #[test]
    fn only_new_or_changed_sentences_can_fail() {
        let lean = BTreeMap::from([("TruthCore/X.lean".to_owned(), String::new())]);
        let declared = declared();
        let check = |unit: Prose, elsewhere: &[String]| {
            let evidence = Evidence {
                lean: &lean,
                declared: &declared,
                record: &resolver,
                subject: &subjects,
                elsewhere,
            };
            let (found, _) = claims(&[unit], &evidence);
            failing(&found, &lean).len()
        };
        let sentence = "The result 28f1b4f2 is reused.";
        // New note: fails.
        assert_eq!(check(note(sentence), &[]), 1);
        // The same note had the sentence at the base (rewrapped): backlog.
        let mut unchanged = note("Intro.\n\nThe result 28f1b4f2\nis reused.\n\nA new paragraph.\n");
        unchanged.base = Some(format!("Intro.\n\n{sentence}\n"));
        assert_eq!(check(unchanged, &[]), 0);
        // The sentence is reworded: it is read again.
        let mut reworded = note("The identity result 28f1b4f2 is reused.");
        reworded.base = Some(sentence.into());
        assert_eq!(check(reworded, &[]), 1);
        // A new note that took the sentence from a note the diff deletes or
        // changes (a rename or a move): backlog.
        let moved = [prose_text(
            "docs/notes/old.md",
            &format!("Old.\n{sentence}\n"),
        )];
        assert_eq!(check(note(sentence), &moved), 0);
        // A record field moved to another record.
        let record = json!({"note": sentence}).to_string();
        let moved = [prose_text("corpus/definitions/a.json", &record)];
        assert_eq!(check(note(sentence), &moved), 0);
    }
}
