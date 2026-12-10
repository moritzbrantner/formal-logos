//! Committed review reports (`docs/reviews/*.md`; owner direction
//! 2026-12-10) as retrieval material.
//!
//! Every independent semantic challenge, re-check and delta review of a PR is
//! committed as one file per reviewed PR, `docs/reviews/pr-NNNN.md`: a front
//! matter block of `key: value` lines ([`REQUIRED`] keys, `kind` one of
//! [`KINDS`]) and the reviewer's report, verbatim. This module reads those
//! files and finds the lines that name a record, so `truth reviews`,
//! `context`, `dossier`, `related`, `brief` and `lexicon show` show earlier
//! findings next to the records they concern.
//!
//! A review names a record by its full uuid, by the uuid's first eight hex
//! digits (the usual form in review prose) or by its legacy id, each as a
//! whole token. The front matter `records` line lists the eight-digit
//! prefixes of the corpus records the reviewed PR changed. Nothing else links
//! a review to a record. A finding is a reviewer's judgment at a reviewed
//! revision: no proof, status or warrant.

use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::Path};

/// The review directory, relative to the checkout.
pub const DIRECTORY: &str = "docs/reviews";
/// Front matter keys every review file has.
pub const REQUIRED: &[&str] = &[
    "pr", "title", "kind", "reviewed", "reviewer", "verdict", "repairs", "records",
];
/// `full`: the reviewer's own report; `summary`: only what a PR body or
/// comment kept of a report that was lost.
pub const KINDS: &[&str] = &["full", "summary"];
/// What every listing of review mentions says about itself.
pub const BOUNDARY: &str = "committed reviews of earlier PRs, matched by record id, its first \
     8 hex digits or legacy id; a finding is a reviewer's judgment at the reviewed revision, \
     not a proof or a status: read it, then build on it or say why you depart from it";
/// The first line of the text block.
pub const HEADER: &str = "Reviews mentioning the target records";
/// Matching lines shown per review file in the text block.
pub const LINES_PER_FILE: usize = 4;
/// Characters of a matching line shown in the text block.
const LINE_CHARS: usize = 220;

/// One review file: its path, front matter and body lines.
#[derive(Clone, Debug)]
pub struct Review {
    pub path: String,
    pub fields: BTreeMap<String, String>,
    /// 1-based file line of `lines[0]`.
    pub first_line: usize,
    pub lines: Vec<String>,
}

impl Review {
    fn field(&self, key: &str) -> &str {
        self.fields.get(key).map(String::as_str).unwrap_or_default()
    }

    /// The PR number, when the `pr` field is one.
    pub fn pr(&self) -> Option<u64> {
        self.field("pr").parse().ok()
    }

    /// The eight-digit prefixes of the records the reviewed PR changed.
    pub fn records(&self) -> Vec<&str> {
        self.field("records")
            .split(',')
            .map(str::trim)
            .filter(|id| !id.is_empty())
            .collect()
    }
}

/// Parses a review file: a `---` front matter block of `key: value` lines,
/// then the body. A value may contain colons; a key may not repeat.
pub fn parse(path: &str, text: &str) -> Result<Review, String> {
    let lines: Vec<&str> = text.lines().collect();
    if lines.first() != Some(&"---") {
        return Err(format!(
            "{path}: a review starts with a '---' front matter line"
        ));
    }
    let end = lines[1..]
        .iter()
        .position(|line| *line == "---")
        .map(|index| index + 1)
        .ok_or_else(|| format!("{path}: front matter is not closed by a '---' line"))?;
    let mut fields = BTreeMap::new();
    for line in &lines[1..end] {
        let (key, value) = line
            .split_once(':')
            .ok_or_else(|| format!("{path}: front matter line is not 'key: value': {line:?}"))?;
        let key = key.trim();
        if key.is_empty() || fields.contains_key(key) {
            return Err(format!(
                "{path}: front matter key {key:?} is empty or repeated"
            ));
        }
        fields.insert(key.to_owned(), value.trim().to_owned());
    }
    Ok(Review {
        path: path.to_owned(),
        fields,
        first_line: end + 2,
        lines: lines[end + 1..]
            .iter()
            .map(|line| (*line).to_owned())
            .collect(),
    })
}

/// The format problems of one review: a missing or empty required key
/// (`records` may be empty), a `pr` that is no number, an unknown `kind`, a
/// `records` entry that is not eight lower-case hex digits, a file name other
/// than `pr-NNNN.md` for its PR, or an empty body.
pub fn problems(review: &Review) -> Vec<String> {
    let mut out = Vec::new();
    for key in REQUIRED {
        match review.fields.get(*key) {
            None => out.push(format!("missing front matter key {key:?}")),
            Some(value) if value.is_empty() && *key != "records" => {
                out.push(format!("empty front matter key {key:?}"))
            }
            _ => {}
        }
    }
    match review.pr() {
        Some(number) => {
            let expected = format!("{DIRECTORY}/pr-{number:04}.md");
            if review.path != expected {
                out.push(format!("a review of PR #{number} is named {expected}"));
            }
        }
        None if review.fields.contains_key("pr") => {
            out.push(format!("pr {:?} is not a PR number", review.field("pr")))
        }
        None => {}
    }
    let kind = review.field("kind");
    if review.fields.contains_key("kind") && !KINDS.contains(&kind) {
        out.push(format!("kind {kind:?} is not one of {}", KINDS.join(", ")));
    }
    for id in review.records() {
        if !is_prefix(id) {
            out.push(format!(
                "records entry {id:?} is not 8 lower-case hex digits"
            ));
        }
    }
    if review.lines.iter().all(|line| line.trim().is_empty()) {
        out.push("the review has no body".to_owned());
    }
    out
}

fn is_prefix(token: &str) -> bool {
    token.len() == 8
        && token
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Every `docs/reviews/*.md` file except `README.md`, parsed, in file-name
/// order. A missing directory has no reviews.
pub fn read_all(root: &Path) -> Result<Vec<Review>, String> {
    let directory = root.join(DIRECTORY);
    if !directory.is_dir() {
        return Ok(Vec::new());
    }
    let mut names = Vec::new();
    for entry in fs::read_dir(&directory).map_err(|e| format!("{DIRECTORY}: {e}"))? {
        let entry = entry.map_err(|e| e.to_string())?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.ends_with(".md") && name != "README.md" && entry.path().is_file() {
            names.push(name);
        }
    }
    names.sort();
    names
        .into_iter()
        .map(|name| {
            let path = format!("{DIRECTORY}/{name}");
            let text = fs::read_to_string(root.join(&path)).map_err(|e| format!("{path}: {e}"))?;
            parse(&path, &text)
        })
        .collect()
}

/// `path: problem` for every format problem under `root` (a parse error is
/// one problem).
pub fn check(root: &Path) -> Result<(usize, Vec<String>), String> {
    let directory = root.join(DIRECTORY);
    if !directory.is_dir() {
        return Ok((0, Vec::new()));
    }
    let mut count = 0;
    let mut out = Vec::new();
    for entry in fs::read_dir(&directory).map_err(|e| format!("{DIRECTORY}: {e}"))? {
        let entry = entry.map_err(|e| e.to_string())?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if !name.ends_with(".md") || name == "README.md" {
            continue;
        }
        count += 1;
        let path = format!("{DIRECTORY}/{name}");
        let text = fs::read_to_string(entry.path()).map_err(|e| format!("{path}: {e}"))?;
        match parse(&path, &text) {
            Ok(review) => out.extend(
                problems(&review)
                    .into_iter()
                    .map(|p| format!("{path}: {p}")),
            ),
            Err(error) => out.push(error),
        }
    }
    out.sort();
    Ok((count, out))
}

/// A record to look for: its id and, when it has one, its legacy id, with
/// the role it plays for the asking view (`target`, `linked definition`, …).
#[derive(Clone, Debug)]
pub struct Target {
    pub id: String,
    pub legacy: Option<String>,
    pub role: String,
}

impl Target {
    /// The whole tokens that name this record in review prose.
    fn tokens(&self) -> Vec<String> {
        let mut out = vec![self.id.to_lowercase()];
        if crate::identity::is_uuid(&self.id) {
            out.push(self.id[..8].to_lowercase());
        }
        out.extend(self.legacy.iter().filter(|id| !id.is_empty()).cloned());
        out
    }
}

/// The targets for `ids`, with their legacy ids from `corpus`.
pub fn targets(corpus: &crate::Corpus, ids: &[(&str, &str)]) -> Vec<Target> {
    let mut legacy: BTreeMap<&str, String> = BTreeMap::new();
    for &kind in crate::KINDS {
        for record in corpus.entries(kind) {
            let fields = &record.fields;
            if let (Some(id), Some(old)) = (
                fields.get("id").and_then(Value::as_str),
                fields.get("legacy_id").and_then(Value::as_str),
            ) && ids.iter().any(|(wanted, _)| *wanted == id)
            {
                legacy.insert(id, old.to_owned());
            }
        }
    }
    ids.iter()
        .map(|(id, role)| Target {
            id: (*id).to_owned(),
            legacy: legacy.get(id).cloned(),
            role: (*role).to_owned(),
        })
        .collect()
}

/// Whole tokens of a line: runs of letters, digits, `_` and `-`, and the
/// `-`-separated parts of each run (so a full uuid also yields its first
/// eight digits, and `a7bb40e8` in `` `a7bb40e8` `` or `a7bb40e8,` counts).
fn tokens(line: &str) -> Vec<&str> {
    let mut out = Vec::new();
    for run in line.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '-')) {
        let run = run.trim_matches('-');
        if run.is_empty() {
            continue;
        }
        out.push(run);
        if run.contains('-') {
            out.extend(run.split('-').filter(|part| !part.is_empty()));
        }
    }
    out
}

/// The ATX heading text of a line outside code fences, if it is one.
fn heading(line: &str) -> Option<&str> {
    let trimmed = line.trim_start();
    let level = trimmed.len() - trimmed.trim_start_matches('#').len();
    ((1..=6).contains(&level) && trimmed[level..].starts_with(' ')).then(|| trimmed.trim())
}

/// The review files under `root` that name one of `targets`, newest PR
/// first: per file and target, the matching body lines (with the heading of
/// the section each sits in) and whether the reviewed PR changed the record.
pub fn mentioning(root: &Path, targets: &[Target]) -> Result<Vec<Value>, String> {
    let mut reviews = read_all(root)?;
    reviews.sort_by_key(|review| std::cmp::Reverse(review.pr()));
    let mut out = Vec::new();
    for review in &reviews {
        let changed = review.records();
        for target in targets {
            let wanted = target.tokens();
            let mut lines = Vec::new();
            let mut section = String::new();
            let mut fence = false;
            for (index, line) in review.lines.iter().enumerate() {
                if crate::notes::fence(line).is_some() {
                    fence = !fence;
                    continue;
                }
                if fence {
                    continue;
                }
                if let Some(text) = heading(line) {
                    section = text.to_owned();
                }
                if tokens(line).iter().any(|token| {
                    wanted.iter().any(|w| {
                        token.eq_ignore_ascii_case(w) && (w.len() != 8 || is_prefix(token))
                    })
                }) {
                    lines.push(json!({
                        "line": review.first_line + index,
                        "section": section,
                        "text": line.trim(),
                    }));
                }
            }
            let prefix = target.id.get(..8).unwrap_or(&target.id);
            let changed_by_pr = changed.contains(&prefix);
            if lines.is_empty() && !changed_by_pr {
                continue;
            }
            out.push(json!({
                "path": review.path,
                "pr": review.pr(),
                "title": review.field("title"),
                "kind": review.field("kind"),
                "verdict": review.field("verdict"),
                "reviewed": review.field("reviewed"),
                "id": target.id,
                "role": target.role,
                "changed_by_pr": changed_by_pr,
                "lines": lines,
            }));
        }
    }
    Ok(out)
}

/// 0 for a record the view was asked about (a target or a shown lexicon
/// entry), 1 for a record one link away, 2 for one two links away.
fn rank(entry: &Value) -> usize {
    let role = entry["role"].as_str().unwrap_or_default();
    if role == "target" || role.starts_with("lexicon entry") {
        0
    } else if role.starts_with("via ") {
        2
    } else {
        1
    }
}

fn clip(text: &str) -> String {
    if text.chars().count() <= LINE_CHARS {
        return text.to_owned();
    }
    let cut: String = text.chars().take(LINE_CHARS).collect();
    format!("{cut}…")
}

/// The text block the research views append: per review file (at most
/// `limit` files), the records it names and at most `lines_per_file`
/// matching lines under their section headings ([`LINES_PER_FILE`] in the
/// research views, every line in `truth reviews`).
pub fn format_mentions(found: &[Value], limit: usize, lines_per_file: usize) -> String {
    let mut files: Vec<(&str, Vec<&Value>)> = Vec::new();
    for entry in found {
        let path = entry["path"].as_str().unwrap_or_default();
        match files.iter_mut().find(|(p, _)| *p == path) {
            Some((_, entries)) => entries.push(entry),
            None => files.push((path, vec![entry])),
        }
    }
    // Files whose findings name a target itself come first, then files whose
    // PR changed a target, then the same for records reached through one
    // link and through two; newest PR first within each group (the order of
    // `found`).
    files.sort_by_key(|(_, entries)| {
        entries
            .iter()
            .map(|entry| {
                let silent = entry["lines"].as_array().is_none_or(Vec::is_empty);
                2 * rank(entry) + usize::from(silent)
            })
            .min()
            .unwrap_or(usize::MAX)
    });
    let mut text = format!("\n{HEADER} ({BOUNDARY}):\n");
    if files.is_empty() {
        text.push_str("- none\n");
    }
    for (path, entries) in files.iter().take(limit) {
        let first = entries[0];
        let named: Vec<String> = entries
            .iter()
            .map(|entry| {
                let id = entry["id"].as_str().unwrap_or_default();
                let mut note = entry["role"].as_str().unwrap_or_default().to_owned();
                if entry["changed_by_pr"] == true {
                    note.push_str("; changed by the PR");
                }
                if entry["lines"].as_array().is_none_or(Vec::is_empty) {
                    note.push_str("; no finding line names it");
                }
                format!("{} ({note})", id.get(..8).unwrap_or(id))
            })
            .collect();
        let pr = first["pr"]
            .as_u64()
            .map(|n| format!("PR #{n} "))
            .unwrap_or_default();
        text.push_str(&format!(
            "- {path}: {pr}{} [{}; verdict {}] names {}\n",
            first["title"].as_str().unwrap_or_default(),
            first["kind"].as_str().unwrap_or_default(),
            first["verdict"].as_str().unwrap_or_default(),
            named.join(", ")
        ));
        // Each line with the best rank of the records it names; the lines
        // naming a direct target are kept under the cap before the others,
        // and within a rank a heading naming the record (a finding's title,
        // `### P2-6: the a7bb40e8 rewording …`) before body lines; the kept
        // lines are shown in file order.
        let mut lines: Vec<(usize, &Value)> = entries
            .iter()
            .flat_map(|entry| {
                let rank = rank(entry);
                entry["lines"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .map(move |line| (rank, line))
            })
            .collect();
        lines.sort_by_key(|(rank, line)| (line["line"].as_u64(), *rank));
        lines.dedup_by_key(|(_, line)| line["line"].as_u64());
        lines.sort_by_key(|(rank, line)| {
            let heading = line["text"]
                .as_str()
                .is_some_and(|text| text.starts_with('#'));
            (*rank, !heading, line["line"].as_u64())
        });
        let total = lines.len();
        lines.truncate(lines_per_file);
        lines.sort_by_key(|(_, line)| line["line"].as_u64());
        let lines: Vec<&Value> = lines.into_iter().map(|(_, line)| line).collect();
        let mut section = "";
        for line in &lines {
            let here = line["section"].as_str().unwrap_or_default();
            if here != section && !here.is_empty() {
                text.push_str(&format!("  under {}\n", clip(here)));
                section = here;
            }
            text.push_str(&format!(
                "    line {}: {}\n",
                line["line"],
                clip(line["text"].as_str().unwrap_or_default())
            ));
        }
        if total > lines.len() {
            text.push_str(&format!(
                "    … {} more lines (truth reviews ID, or --json)\n",
                total - lines.len()
            ));
        }
    }
    if files.len() > limit {
        text.push_str(&format!(
            "- … {} more review files (truth reviews ID, or --json)\n",
            files.len() - limit
        ));
    }
    text
}

#[cfg(test)]
mod tests {
    use super::*;

    const REVIEW: &str = "---\npr: 2421\ntitle: Relate the eminent senses\nkind: full\n\
        reviewed: d528f97cb\nreviewer: independent semantic challenger\nverdict: ACCEPT\n\
        repairs: none\nrecords: a7bb40e8, 7d5d7291\n---\n\n# Challenge\n\n## P2-6: the a7bb40e8 rewording\n\
        - DEF a7bb40e8 says less than `IntrinsicExemplarEminence`.\n```\na7bb40e8 in a fence\n```\n\
        Unrelated a7bb40e81 and xa7bb40e8 and STMT-OLD-ID, also 11111111-2222-3333-4444-555555555555.\n";

    fn fixture(name: &str, files: &[(&str, &str)]) -> std::path::PathBuf {
        let root =
            std::env::temp_dir().join(format!("truth-reviews-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(root.join(DIRECTORY)).unwrap();
        for (file, text) in files {
            fs::write(root.join(DIRECTORY).join(file), text).unwrap();
        }
        root
    }

    fn target(id: &str, legacy: Option<&str>) -> Target {
        Target {
            id: id.to_owned(),
            legacy: legacy.map(str::to_owned),
            role: "target".to_owned(),
        }
    }

    #[test]
    fn parses_front_matter_and_counts_body_lines() {
        let review = parse("docs/reviews/pr-2421.md", REVIEW).unwrap();
        assert_eq!(review.pr(), Some(2421));
        assert_eq!(review.records(), ["a7bb40e8", "7d5d7291"]);
        assert_eq!(review.lines[1], "# Challenge");
        assert_eq!(review.first_line + 1, 12);
        assert!(problems(&review).is_empty(), "{:?}", problems(&review));
    }

    #[test]
    fn reports_format_problems() {
        let review = parse(
            "docs/reviews/x.md",
            "---\npr: x\nkind: lost\nrecords: ABC\n---\n",
        )
        .unwrap();
        let found = problems(&review).join("\n");
        for expected in [
            "missing front matter key \"title\"",
            "pr \"x\" is not a PR number",
            "kind \"lost\" is not one of full, summary",
            "records entry \"ABC\" is not 8 lower-case hex digits",
            "the review has no body",
        ] {
            assert!(found.contains(expected), "{expected} in {found}");
        }
        let misnamed = parse("docs/reviews/2421.md", REVIEW).unwrap();
        assert_eq!(
            problems(&misnamed),
            ["a review of PR #2421 is named docs/reviews/pr-2421.md"]
        );
        assert!(parse("p", "no front matter").is_err());
        assert!(parse("p", "---\npr: 1\npr: 2\n---\nbody").is_err());
        let root = fixture(
            "check",
            &[("pr-2421.md", REVIEW), ("README.md", "# Reviews\n")],
        );
        assert_eq!(check(&root).unwrap(), (1, Vec::new()));
        fs::write(root.join(DIRECTORY).join("bad.md"), "body only\n").unwrap();
        assert_eq!(check(&root).unwrap().1.len(), 1);
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn finds_prefix_uuid_and_legacy_mentions_with_their_sections() {
        let root = fixture("mentions", &[("pr-2421.md", REVIEW)]);
        let found = mentioning(
            &root,
            &[
                target("a7bb40e8-0000-4000-8000-000000000000", None),
                target("11111111-2222-3333-4444-555555555555", Some("STMT-OLD-ID")),
                target("7d5d7291-0000-4000-8000-000000000000", None),
                target("99999999-0000-4000-8000-000000000000", None),
            ],
        )
        .unwrap();
        assert_eq!(found.len(), 3);
        // The prefix matches whole tokens outside fences only.
        let lines: Vec<u64> = found[0]["lines"]
            .as_array()
            .unwrap()
            .iter()
            .map(|l| l["line"].as_u64().unwrap())
            .collect();
        assert_eq!(lines, [14, 15]);
        assert_eq!(
            found[0]["lines"][1]["section"],
            "## P2-6: the a7bb40e8 rewording"
        );
        assert_eq!(found[0]["changed_by_pr"], true);
        assert_eq!(found[1]["lines"].as_array().unwrap().len(), 1);
        // Changed by the PR but never named in a finding line.
        assert_eq!(found[2]["lines"].as_array().unwrap().len(), 0);
        assert_eq!(found[2]["changed_by_pr"], true);
        let text = format_mentions(&found, 5, LINES_PER_FILE);
        assert!(text.contains(
            "- docs/reviews/pr-2421.md: PR #2421 Relate the eminent senses [full; verdict ACCEPT] names a7bb40e8 (target; changed by the PR), 11111111 (target), 7d5d7291 (target; changed by the PR; no finding line names it)"
        ), "{text}");
        assert!(
            text.contains("  under ## P2-6: the a7bb40e8 rewording\n    line 14: ## P2-6: the a7bb40e8 rewording\n    line 15: - DEF a7bb40e8")
        );
        assert!(format_mentions(&[], 5, 1).contains("- none"));
        fs::remove_dir_all(root).unwrap();
    }

    fn hit(path: &str, pr: u64, id: &str, role: &str, lines: &[u64]) -> Value {
        let lines: Vec<Value> = lines
            .iter()
            .map(|line| serde_json::json!({"line": line, "section": "", "text": format!("finding {line} on {id}")}))
            .collect();
        serde_json::json!({"path": path, "pr": pr, "title": "T", "kind": "full", "verdict": "v",
            "id": id, "role": role, "changed_by_pr": false, "lines": lines})
    }

    /// A file's lines naming the target itself are kept under the line cap
    /// before lines naming only a linked record (so a finding late in a long
    /// review is not cut), and files reached two links away come last.
    #[test]
    fn lines_and_files_naming_the_target_come_first() {
        let found = [
            hit(
                "docs/reviews/pr-0009.md",
                9,
                "aaaaaaaa",
                "via linked definition",
                &[3],
            ),
            hit(
                "docs/reviews/pr-0008.md",
                8,
                "bbbbbbbb",
                "linked definition",
                &[3, 4, 5],
            ),
            hit("docs/reviews/pr-0008.md", 8, "cccccccc", "target", &[90]),
            hit(
                "docs/reviews/pr-0007.md",
                7,
                "dddddddd",
                "linked definition",
                &[1],
            ),
        ];
        // Within a rank a finding's heading naming the record outranks
        // earlier body lines.
        let mut titled = hit(
            "docs/reviews/pr-0006.md",
            6,
            "eeeeeeee",
            "linked definition",
            &[2, 3, 40],
        );
        titled["lines"][2]["text"] = "### P2-6: the eeeeeeee rewording".into();
        let text6 = format_mentions(&[titled], 5, 2);
        assert!(
            text6.contains("    line 2: finding 2 on eeeeeeee\n    line 40: ### P2-6"),
            "{text6}"
        );
        let text = format_mentions(&found, 5, 2);
        let order: Vec<&str> = text
            .lines()
            .filter_map(|line| line.strip_prefix("- docs/reviews/"))
            .map(|line| &line[..7])
            .collect();
        assert_eq!(order, ["pr-0008", "pr-0007", "pr-0009"], "{text}");
        assert!(
            text.contains("    line 3: finding 3 on bbbbbbbb\n    line 90: finding 90 on cccccccc\n    … 2 more lines"),
            "{text}"
        );
    }

    #[test]
    fn a_missing_directory_has_no_reviews() {
        let root = std::env::temp_dir().join(format!("truth-reviews-none-{}", std::process::id()));
        assert!(read_all(&root).unwrap().is_empty());
        assert_eq!(check(&root).unwrap(), (0, Vec::new()));
    }
}
