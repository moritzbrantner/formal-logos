//! Lean-text transcription heuristics (invariant 16, #391), ported from
//! `scripts/corpus.py` (`transcription_flags`, `lean_declarations`,
//! `assembly_of`, `assembled_hypotheses`, `opaque_atoms` and their helpers).
//!
//! Two heuristics make a result a transcription: a proof whose logical shape
//! is a single application of one hypothesis to arguments supplied verbatim
//! (#1214, `single_application`), and a proof that only assembles hypotheses
//! into a tuple. The goal-consequent, opaque-atom and short-proof heuristics
//! only warn (they appear in the frontier's `transcription_flags`) and change
//! no closure. The checks read Lean source text; they are deterministic
//! heuristics, not proofs.

use std::{
    collections::{HashMap, HashSet},
    fs,
    path::Path,
};

/// The closure kind of a result that declares `restates_conclusion`
/// (#2190): a verified lemma shows that its premise bundle, with free
/// parameters existentially closed, restates its conclusion. The frontier
/// lists it among `transcription_results` with this kind, so it closes its
/// conclusion only by rule (d) and is never a substantive support option.
pub const RESTATES_CONCLUSION: &str = "restates_conclusion";

/// The restating lemma a result record declares, if any (#2190).
pub fn restating_lemma(result: &serde_json::Map<String, serde_json::Value>) -> Option<&str> {
    result
        .get(RESTATES_CONCLUSION)
        .and_then(|marker| marker.get("lemma"))
        .and_then(serde_json::Value::as_str)
}

/// Python `SHORT_PROOF_STEPS`.
const SHORT_PROOF_STEPS: usize = 2;

const OPEN_BRACKETS: &str = "([{⟨";
const CLOSE_BRACKETS: &str = ")]}⟩";

/// Python `\w` on `str`: Unicode alphanumerics and underscore.
fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

/// Python `" ".join(text.split())`.
fn normalize(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// `re.sub(r"/-.*?-/", " ", DOTALL)` then `re.sub(r"--[^\n]*", "")`.
pub fn strip_lean_comments(text: &str) -> String {
    let mut without_blocks = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(start) = rest.find("/-") {
        let Some(end) = rest[start + 2..].find("-/") else {
            break;
        };
        without_blocks.push_str(&rest[..start]);
        without_blocks.push(' ');
        rest = &rest[start + 2 + end + 2..];
    }
    without_blocks.push_str(rest);
    let mut output = String::with_capacity(without_blocks.len());
    let mut rest = without_blocks.as_str();
    while let Some(start) = rest.find("--") {
        output.push_str(&rest[..start]);
        rest = &rest[start..];
        rest = &rest[rest.find('\n').unwrap_or(rest.len())..];
    }
    output.push_str(rest);
    output
}

/// Python `split_top_level`: split at `separator` outside brackets. A
/// separator that is itself a bracket never splits (bracket handling wins).
pub fn split_top_level(text: &str, separator: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut depth: i64 = 0;
    let mut start = 0;
    let mut index = 0;
    while index < text.len() {
        let c = text[index..].chars().next().unwrap_or_default();
        if OPEN_BRACKETS.contains(c) {
            depth += 1;
        } else if CLOSE_BRACKETS.contains(c) {
            depth -= 1;
        } else if depth == 0 && text[index..].starts_with(separator) {
            parts.push(normalize(&text[start..index]));
            start = index + separator.len();
            index = start;
            continue;
        }
        index += c.len_utf8();
    }
    parts.push(normalize(&text[start..]));
    parts
}

/// Text up to the next line that starts with a non-whitespace character.
fn declaration_block(text: &str) -> &str {
    let mut offset = 0;
    while let Some(position) = text[offset..].find('\n') {
        let newline = offset + position;
        if text[newline + 1..]
            .chars()
            .next()
            .is_some_and(|c| !c.is_whitespace())
        {
            return &text[..newline];
        }
        offset = newline + 1;
    }
    text
}

/// Binder groups `(bracket, names, type)` and the remaining header.
fn binder_groups(header: &str) -> (Vec<(char, Vec<String>, String)>, String) {
    let mut groups = Vec::new();
    let mut rest = header.trim().to_owned();
    while let Some(first) = rest.chars().next().filter(|c| "({[".contains(*c)) {
        let mut depth = 0;
        let mut end = rest.char_indices().last().map_or(0, |(index, _)| index);
        for (index, c) in rest.char_indices() {
            if OPEN_BRACKETS.contains(c) {
                depth += 1;
            } else if CLOSE_BRACKETS.contains(c) {
                depth -= 1;
                if depth == 0 {
                    end = index;
                    break;
                }
            }
        }
        let inner = &rest[first.len_utf8()..end.max(first.len_utf8())];
        let (names, binder_type) = inner.split_once(':').unwrap_or((inner, ""));
        groups.push((
            first,
            names.split_whitespace().map(str::to_owned).collect(),
            normalize(binder_type),
        ));
        let after = end + rest[end..].chars().next().map_or(0, char::len_utf8);
        rest = rest[after..].trim().to_owned();
    }
    (groups, rest)
}

/// `LEAN_IDENT_RE.match` at the start: `[A-Za-z_][\w.']*`.
pub(crate) fn ident_prefix(text: &str) -> Option<&str> {
    let mut chars = text.char_indices();
    let (_, first) = chars.next()?;
    if !ident_start(first) {
        return None;
    }
    let end = chars
        .find(|(_, c)| !(is_word(*c) || *c == '.' || *c == '\''))
        .map_or(text.len(), |(index, _)| index);
    Some(&text[..end])
}

/// `LEAN_IDENT_RE.findall`.
fn find_identifiers(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut index = 0;
    while index < text.len() {
        if let Some(ident) = ident_prefix(&text[index..]) {
            found.push(ident.to_owned());
            index += ident.len();
        } else {
            index += text[index..].chars().next().map_or(1, char::len_utf8);
        }
    }
    found
}

/// Whether `text` starts with `word` followed by a regex word boundary.
fn starts_with_word(text: &str, word: &str) -> bool {
    text.strip_prefix(word)
        .is_some_and(|rest| !rest.chars().next().is_some_and(is_word))
}

/// `[A-Za-z_][\w']*` matching the whole of `text`.
fn plain_ident(text: &str) -> bool {
    let mut chars = text.chars();
    chars.next().is_some_and(ident_start) && chars.all(|c| is_word(c) || c == '\'')
}

/// Python `str.splitlines()`.
fn split_lines(text: &str) -> Vec<&str> {
    let mut lines = Vec::new();
    let mut start = 0;
    let mut chars = text.char_indices().peekable();
    while let Some((index, c)) = chars.next() {
        let breaks = matches!(
            c,
            '\n' | '\r'
                | '\x0b'
                | '\x0c'
                | '\x1c'
                | '\x1d'
                | '\x1e'
                | '\u{85}'
                | '\u{2028}'
                | '\u{2029}'
        );
        if breaks {
            lines.push(&text[start..index]);
            start = index + c.len_utf8();
            if c == '\r' && chars.peek().is_some_and(|(_, next)| *next == '\n') {
                chars.next();
                start += 1;
            }
        }
    }
    if start < text.len() {
        lines.push(&text[start..]);
    }
    lines
}

/// `PROJECTION_RE`: a hypothesis name with optional projections.
fn projection_head(term: &str) -> Option<&str> {
    let (head, projections) = term.split_once('.').unwrap_or((term, ""));
    if !plain_ident(head) {
        return None;
    }
    if !term.contains('.') {
        return Some(head);
    }
    projections
        .split('.')
        .all(|segment| {
            matches!(segment, "left" | "right" | "mp" | "mpr")
                || (!segment.is_empty() && segment.chars().all(|c| c.is_ascii_digit()))
        })
        .then_some(head)
}

fn assembled_hypotheses(term: &str, names: &HashSet<String>) -> Option<Vec<String>> {
    let mut term = normalize(term);
    while term.starts_with('(') && term.ends_with(')') && term.len() >= 2 {
        let inner = &term[1..term.len() - 1];
        if split_top_level(inner, ")")[0] != inner.trim() {
            break;
        }
        term = inner.trim().to_owned();
    }
    if let Some(head) = projection_head(&term) {
        return names.contains(head).then(|| vec![head.to_owned()]);
    }
    let parts = if term.starts_with('⟨') && term.ends_with('⟩') && term.len() >= 6 {
        let inner = &term['⟨'.len_utf8()..term.len() - '⟩'.len_utf8()];
        if split_top_level(inner, "⟩")[0] != normalize(inner) {
            return None;
        }
        split_top_level(inner, ",")
    } else {
        split_top_level(term.strip_prefix("And.intro ")?, " ")
    };
    let mut found = Vec::new();
    for part in parts {
        found.extend(assembled_hypotheses(&part, names)?);
    }
    Some(found)
}

/// `obtain ⟨…⟩ := h` (greedy pattern), as `(pattern, source)`.
fn obtain_step(step: &str) -> Option<(&str, &str)> {
    let rest = step.strip_prefix("obtain")?;
    let trimmed = rest.trim_start();
    if trimmed.len() == rest.len() || !trimmed.starts_with('⟨') {
        return None;
    }
    // Greedy `⟨.*⟩`: the last closing bracket after which `\s*:=\s*ident$` holds.
    for (index, _) in trimmed
        .match_indices('⟩')
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
    {
        let end = index + '⟩'.len_utf8();
        let remainder = trimmed[end..].trim_start();
        if let Some(source) = remainder.strip_prefix(":=") {
            let source = source.trim_start();
            if plain_ident(source) && !trimmed[..end].contains('\n') {
                return Some((&trimmed[..end], source));
            }
        }
    }
    None
}

/// `rcases h with ⟨…⟩`, as `(pattern, source)`.
fn rcases_step(step: &str) -> Option<(&str, &str)> {
    let rest = step.strip_prefix("rcases")?;
    let trimmed = rest.trim_start();
    if trimmed.len() == rest.len() {
        return None;
    }
    let end = trimmed
        .find(|c: char| !(is_word(c) || c == '\''))
        .unwrap_or(trimmed.len());
    let source = &trimmed[..end];
    let after = &trimmed[end..];
    let after_trimmed = after.trim_start();
    if !plain_ident(source) || after_trimmed.len() == after.len() {
        return None;
    }
    let with = after_trimmed.strip_prefix("with")?;
    let pattern = with.trim_start();
    (pattern.len() < with.len()
        && pattern.starts_with('⟨')
        && pattern.ends_with('⟩')
        && !pattern.contains('\n'))
    .then_some((pattern, source))
}

fn assembly_of(applied: &[String], hypothesis_names: &HashSet<String>) -> Option<Vec<String>> {
    let mut names = hypothesis_names.clone();
    let mut steps: &[String] = applied;
    while let Some(first) = steps.first() {
        let Some((pattern, source)) = obtain_step(first).or_else(|| rcases_step(first)) else {
            break;
        };
        if !names.contains(source) {
            return None;
        }
        names.extend(find_identifiers(pattern));
        steps = &steps[1..];
    }
    let first = steps.first()?;
    if first == "constructor" && steps.len() >= 3 {
        let mut found = Vec::new();
        for step in &steps[1..] {
            let step = step
                .strip_prefix('·')
                .map_or(step.as_str(), str::trim_start);
            let rest = step.strip_prefix("exact")?;
            let term = rest.trim_start();
            if term.len() == rest.len() || term.is_empty() {
                return None;
            }
            found.extend(assembled_hypotheses(term, &names)?);
        }
        return Some(found);
    }
    if steps.len() != 1 {
        return None;
    }
    let mut term = first.as_str();
    for keyword in ["exact", "refine", "apply"] {
        if let Some(rest) = term.strip_prefix(keyword) {
            let trimmed = rest.trim_start();
            if trimmed.len() < rest.len() {
                term = trimmed;
            }
            break;
        }
    }
    assembled_hypotheses(term, &names).filter(|found| found.len() >= 2)
}

/// `keyword` followed by whitespace at the start of `step`: the rest, trimmed.
fn keyword_rest<'a>(step: &'a str, keyword: &str) -> Option<&'a str> {
    let rest = step.strip_prefix(keyword)?;
    let trimmed = rest.trim_start();
    (trimmed.len() < rest.len()).then_some(trimmed)
}

/// `text` without enclosing parentheses that match each other.
fn strip_parens(text: &str) -> &str {
    let mut text = text.trim();
    while text.starts_with('(') && text.ends_with(')') && text.len() >= 2 {
        let mut depth = 0;
        let encloses = text.char_indices().all(|(index, c)| {
            if OPEN_BRACKETS.contains(c) {
                depth += 1;
            } else if CLOSE_BRACKETS.contains(c) {
                depth -= 1;
            }
            depth > 0 || index == text.len() - 1
        });
        if !encloses {
            break;
        }
        text = text[1..text.len() - 1].trim();
    }
    text
}

/// The tactic steps of a proof: a term-mode proof is one step; a `by` block
/// is split at its lines, with a line indented deeper than the block's
/// first tactic continuing the step before it (a wrapped argument, a nested
/// `by`), and at top-level `;`.
fn logical_steps(proof: &str) -> (bool, Vec<String>) {
    let proof = proof.trim();
    if !starts_with_word(proof, "by") {
        return (false, vec![normalize(proof)]);
    }
    let mut steps: Vec<String> = Vec::new();
    let mut base = None;
    for (index, line) in split_lines(&proof[2..]).into_iter().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let indent = line.len() - line.trim_start().len();
        if index > 0 {
            match base {
                Some(base) if indent > base && !steps.is_empty() => {
                    let last = steps.last_mut().expect("a step");
                    last.push(' ');
                    last.push_str(trimmed);
                    continue;
                }
                None => base = Some(indent),
                _ => {}
            }
        }
        steps.push(trimmed.to_owned());
    }
    let steps = steps
        .iter()
        .flat_map(|step| split_top_level(step, ";"))
        .filter(|step| !step.is_empty())
        .collect();
    (true, steps)
}

/// `term` with each `have` name replaced by its (parenthesized) value.
fn substitute(term: &str, lets: &[(String, String)]) -> String {
    replace_identifiers(term, |ident| {
        let (root, suffix) = ident
            .split_once('.')
            .map_or((ident, ""), |(root, rest)| (root, rest));
        let (_, value) = lets.iter().rev().find(|(name, _)| name == root)?;
        let value = if full_ident(value) {
            value.clone()
        } else {
            format!("({value})")
        };
        Some(if suffix.is_empty() {
            value
        } else {
            format!("{value}.{suffix}")
        })
    })
}

/// Whether `argument` is supplied verbatim: a bound name (a binder, an
/// introduced variable, a destructured component) or a field of one, `_`, or
/// an anonymous-constructor tuple of such arguments.
fn supplied_verbatim(argument: &str, bound: &HashSet<String>) -> bool {
    let argument = strip_parens(argument);
    if argument == "_" {
        return true;
    }
    if let Some(inner) = argument
        .strip_prefix('⟨')
        .and_then(|rest| rest.strip_suffix('⟩'))
    {
        let parts = split_top_level(inner, ",");
        return !inner.trim().is_empty() && parts.iter().all(|part| supplied_verbatim(part, bound));
    }
    full_ident(argument) && bound.contains(argument.split('.').next().unwrap_or(argument))
}

/// The hypothesis `term` applies when it is one hypothesis (or a logical
/// projection of one: `.1`, `.left`, `.mp`, …) applied only to arguments
/// supplied verbatim, under any `fun` binders.
fn applied_hypothesis(
    term: &str,
    hypotheses: &HashSet<String>,
    bound: &HashSet<String>,
) -> Option<String> {
    let mut bound = bound.clone();
    let mut term = normalize(strip_parens(term));
    while let Some(rest) = keyword_rest(&term, "fun").or_else(|| keyword_rest(&term, "λ")) {
        let parts = split_top_level(rest, "=>");
        if parts.len() < 2 {
            return None;
        }
        bound.extend(find_identifiers(&parts[0]));
        term = strip_parens(&parts[1..].join("=>")).to_owned();
    }
    let parts = split_top_level(&term, " ");
    let head = projection_head(&parts[0])?;
    (hypotheses.contains(head)
        && parts[1..]
            .iter()
            .all(|argument| supplied_verbatim(argument, &bound)))
    .then(|| head.to_owned())
}

/// The logical-shape single-application criterion (invariant 16, #1214):
/// the proof, once `intro`, `have`, `obtain`/`rcases` and the definitional
/// steps (`unfold`, `show`, `change`, `delta`) are read through and every
/// `have` value is inlined, is one hypothesis applied to arguments the other
/// hypotheses and bound variables supply verbatim. A hypothesis applied to
/// another hypothesis's application is a chain through a middle term, a
/// derivation, however it is written: `exact hBC x (hAB x hx)` and
/// `have hB := hAB x hx` then `exact hBC x hB` classify alike.
fn single_application(
    proof: &str,
    hypotheses: &HashSet<String>,
    mut bound: HashSet<String>,
) -> Option<String> {
    let (tactics, steps) = logical_steps(proof);
    if !tactics {
        return applied_hypothesis(steps.first()?, hypotheses, &bound);
    }
    let mut lets: Vec<(String, String)> = Vec::new();
    for (index, step) in steps.iter().enumerate() {
        let last = index + 1 == steps.len();
        if let Some(names) = ["intro", "intros", "rintro"]
            .iter()
            .find_map(|keyword| keyword_rest(step, keyword))
        {
            bound.extend(find_identifiers(names));
        } else if ["unfold", "show", "change", "delta"]
            .iter()
            .any(|keyword| keyword_rest(step, keyword).is_some())
        {
        } else if let Some((pattern, source)) = obtain_step(step).or_else(|| rcases_step(step)) {
            if let Some((_, value)) = lets.iter().rev().find(|(name, _)| name == source) {
                // Components of a derived term are derived, not supplied.
                let derived = format!("({value})");
                for name in find_identifiers(pattern) {
                    lets.push((name, derived.clone()));
                }
            } else if bound.contains(source) {
                bound.extend(find_identifiers(pattern));
            } else {
                return None;
            }
        } else if let Some(rest) = keyword_rest(step, "have") {
            let parts = split_top_level(rest, ":=");
            if parts.len() < 2 {
                return None;
            }
            let name = parts[0].split(':').next().unwrap_or_default().trim();
            let name = if name.is_empty() { "this" } else { name };
            if !plain_ident(name) {
                return None;
            }
            let value = substitute(&parts[1..].join(":="), &lets);
            lets.push((name.to_owned(), value));
        } else if let Some(term) = keyword_rest(step, "exact") {
            return last
                .then(|| applied_hypothesis(&substitute(term, &lets), hypotheses, &bound))
                .flatten();
        } else if let Some(term) = keyword_rest(step, "apply") {
            // `apply h` then one `exact` per remaining goal: `h` applied to them.
            let mut term = substitute(term, &lets);
            for goal in &steps[index + 1..] {
                let goal = goal
                    .strip_prefix('·')
                    .map_or(goal.as_str(), str::trim_start);
                let argument = keyword_rest(goal, "exact")?;
                term = format!("{term} ({})", substitute(argument, &lets));
            }
            return applied_hypothesis(&term, hypotheses, &bound);
        } else {
            return None;
        }
    }
    None
}

/// One theorem's parsed proof: what `transcription_flags` reads from it.
pub struct Analysis {
    pub groups: Vec<(char, Vec<String>, String)>,
    pub goal: String,
    pub proof_steps: usize,
    pub single_application_of: Option<String>,
    pub assembly_of: Option<Vec<String>>,
}

/// Find the theorem `name` in the Lean source `text` and parse its header and
/// proof as Python `transcription_flags` does; `None` when it is missing.
pub fn analyze_source(text: &str, name: &str) -> Option<Analysis> {
    let text = strip_lean_comments(text);
    let mut block = None;
    let mut line_start = 0;
    for line in text.split_inclusive('\n') {
        if let Some(rest) = text[line_start..].strip_prefix("theorem") {
            let trimmed = rest.trim_start();
            if trimmed.len() < rest.len()
                && let Some(after) = trimmed.strip_prefix(name)
            {
                let before_word = name.chars().last().is_some_and(is_word);
                let after_word = after.chars().next().is_some_and(is_word);
                if !name.is_empty() && before_word != after_word {
                    let start = text.len() - after.len();
                    block = Some(declaration_block(&text[start..]));
                    break;
                }
            }
        }
        line_start += line.len();
    }
    let block = block?;
    let (header, proof) = block.split_once(":=").unwrap_or((block, ""));
    let (groups, rest) = binder_groups(header);
    let goal = rest.strip_prefix(':').map(normalize).unwrap_or_default();
    let hypothesis_names: HashSet<String> = groups
        .iter()
        .filter(|(bracket, _, _)| *bracket == '(')
        .flat_map(|(_, names, _)| names.iter().cloned())
        .collect();
    let proof = proof.trim();
    let raw_steps = if starts_with_word(proof, "by") {
        split_lines(proof).into_iter().map(str::to_owned).collect()
    } else {
        vec![normalize(proof)]
    };
    let mut steps: Vec<String> = raw_steps
        .iter()
        .map(|line| line.trim().to_owned())
        .filter(|line| !line.is_empty() && line != "by")
        .collect();
    if let Some(first) = steps.first_mut()
        && let Some(rest) = first.strip_prefix("by ")
    {
        *first = rest.trim().to_owned();
    }
    let proof_steps = steps.len();
    let applied: Vec<String> = steps
        .into_iter()
        .filter(|step| !(starts_with_word(step, "intro") || starts_with_word(step, "intros")))
        .collect();
    let bound: HashSet<String> = groups
        .iter()
        .flat_map(|(_, names, _)| names.iter().cloned())
        .collect();
    let single = single_application(proof, &hypothesis_names, bound);
    let assembly = if single.is_some() {
        None
    } else {
        assembly_of(&applied, &hypothesis_names)
    };
    Some(Analysis {
        groups,
        goal,
        proof_steps,
        single_application_of: single,
        assembly_of: assembly,
    })
}

/// Lean definitions keyed by the last name component: explicit parameter
/// names and normalized body (Python `lean_declarations`, definitions only).
#[derive(Default)]
pub struct Definitions(HashMap<String, (Vec<String>, String)>);

/// `TruthCore/**/*.lean` in Python `sorted(rglob)` order (by path components).
fn lean_files(directory: &Path, found: &mut Vec<(Vec<String>, std::path::PathBuf)>) {
    let Ok(entries) = fs::read_dir(directory) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let Ok(kind) = entry.file_type() else {
            continue;
        };
        if kind.is_dir() {
            lean_files(&path, found);
        } else if path
            .extension()
            .is_some_and(|extension| extension == "lean")
        {
            let parts = path
                .components()
                .map(|part| part.as_os_str().to_string_lossy().into_owned())
                .collect();
            found.push((parts, path));
        }
    }
}

/// `LEAN_DEF_RE` at a line start: `(?:noncomputable\s+)?(?:def|abbrev)\s+NAME`;
/// returns the name and the byte offset just after it.
fn definition_head(line: &str) -> Option<(&str, usize)> {
    let mut rest = line;
    if let Some(after) = rest.strip_prefix("noncomputable") {
        let trimmed = after.trim_start();
        if trimmed.len() < after.len() {
            rest = trimmed;
        }
    }
    let after = rest
        .strip_prefix("def")
        .or_else(|| rest.strip_prefix("abbrev"))?;
    let trimmed = after.trim_start();
    if trimmed.len() == after.len() {
        return None;
    }
    let name = ident_prefix(trimmed)?;
    Some((name, line.len() - trimmed.len() + name.len()))
}

impl Definitions {
    /// Scan every Lean file under `root/TruthCore`; the first definition of a
    /// last name component wins.
    pub fn load(root: &Path) -> Self {
        let mut files = Vec::new();
        lean_files(&root.join("TruthCore"), &mut files);
        files.sort();
        let mut definitions = HashMap::new();
        for (_, path) in files {
            let Ok(text) = fs::read_to_string(&path) else {
                continue;
            };
            let text = strip_lean_comments(&text);
            let mut line_start = 0;
            for line in text.split_inclusive('\n') {
                let here = &text[line_start..];
                line_start += line.len();
                let Some((name, end)) = definition_head(here) else {
                    continue;
                };
                let block = declaration_block(&here[end..]);
                let Some((header, body)) = block.split_once(":=") else {
                    continue;
                };
                let (groups, rest) = binder_groups(header);
                if !rest.starts_with(':') {
                    continue;
                }
                let params = groups
                    .into_iter()
                    .filter(|(bracket, _, _)| *bracket == '(')
                    .flat_map(|(_, names, _)| names)
                    .collect();
                let tail = name.rsplit('.').next().unwrap_or(name).to_owned();
                definitions
                    .entry(tail)
                    .or_insert_with(|| (params, normalize(body)));
            }
        }
        Self(definitions)
    }

    /// The explicit parameter names and normalized body of the definition
    /// whose last name component is `tail`.
    pub fn get(&self, tail: &str) -> Option<&(Vec<String>, String)> {
        self.0.get(tail)
    }

    #[cfg(test)]
    fn from_pairs(pairs: &[(&str, &[&str], &str)]) -> Self {
        Self(
            pairs
                .iter()
                .map(|(name, params, body)| {
                    (
                        (*name).to_owned(),
                        (
                            params.iter().map(|p| (*p).to_owned()).collect(),
                            (*body).to_owned(),
                        ),
                    )
                })
                .collect(),
        )
    }
}

/// `LEAN_IDENT_RE.sub(replace, text)`.
fn replace_identifiers(text: &str, replace: impl Fn(&str) -> Option<String>) -> String {
    let mut output = String::with_capacity(text.len());
    let mut index = 0;
    while index < text.len() {
        if let Some(ident) = ident_prefix(&text[index..]) {
            match replace(ident) {
                Some(value) => output.push_str(&value),
                None => output.push_str(ident),
            }
            index += ident.len();
        } else {
            let c = text[index..].chars().next().unwrap_or_default();
            output.push(c);
            index += c.len_utf8();
        }
    }
    output
}

/// `LEAN_IDENT_RE.fullmatch`.
fn full_ident(text: &str) -> bool {
    ident_prefix(text).is_some_and(|ident| ident.len() == text.len())
}

/// Python `unfold_once`: unfold a head definition applied to identifiers.
fn unfold_once(expression: &str, definitions: &Definitions) -> String {
    let tokens: Vec<&str> = expression.split_whitespace().collect();
    let Some(first) = tokens.first() else {
        return expression.to_owned();
    };
    let head = first.rsplit('.').next().unwrap_or(first);
    let Some((params, body)) = definitions.0.get(head) else {
        return expression.to_owned();
    };
    let args = &tokens[1..];
    if args.len() != params.len() || !args.iter().all(|arg| full_ident(arg)) {
        return expression.to_owned();
    }
    let mapping: HashMap<&str, &str> = params
        .iter()
        .map(String::as_str)
        .zip(args.iter().copied())
        .collect();
    replace_identifiers(body, |ident| {
        mapping.get(ident).map(|arg| (*arg).to_owned())
    })
}

/// Python `strip_quantifier_prefix`.
fn strip_quantifier_prefix(expression: &str) -> String {
    let mut expression = expression.trim().to_owned();
    while expression.starts_with('∀') {
        let parts = split_top_level(&expression, ",");
        if parts.len() < 2 {
            break;
        }
        expression = parts[1..].join(",").trim().to_owned();
    }
    while expression.starts_with('(') && expression.ends_with(')') && expression.len() >= 2 {
        let inner = &expression[1..expression.len() - 1];
        if split_top_level(inner, ")")[0] != normalize(inner) {
            break;
        }
        expression = inner.trim().to_owned();
    }
    normalize(&expression)
}

/// Python `consequent`.
fn consequent(expression: &str) -> Option<String> {
    let parts = split_top_level(&strip_quantifier_prefix(expression), "→");
    (parts.len() > 1).then(|| strip_quantifier_prefix(&parts[parts.len() - 1]))
}

const LOGIC_IDENTIFIERS: &[&str] = &["True", "False", "Not", "And", "Or", "Iff"];

/// Python `propositional_over`.
fn propositional_over(
    expression: &str,
    atoms: &HashSet<String>,
    definitions: &Definitions,
    depth: usize,
) -> bool {
    find_identifiers(expression).iter().all(|name| {
        if atoms.contains(name) || LOGIC_IDENTIFIERS.contains(&name.as_str()) {
            return true;
        }
        let tail = name.rsplit('.').next().unwrap_or(name);
        depth > 0
            && definitions.0.get(tail).is_some_and(|(params, body)| {
                !params.is_empty()
                    && propositional_over(
                        body,
                        &params.iter().cloned().collect(),
                        definitions,
                        depth - 1,
                    )
            })
    })
}

/// Python `opaque_atoms`.
fn opaque_atoms(
    groups: &[(char, Vec<String>, String)],
    goal: &str,
    definitions: &Definitions,
) -> bool {
    let mut atoms = HashSet::new();
    let mut hypotheses = Vec::new();
    for (bracket, names, kind) in groups {
        if kind == "Prop" {
            atoms.extend(names.iter().cloned());
        } else if *bracket == '(' {
            hypotheses.push(kind.as_str());
        } else if kind.ends_with("Type") || kind.starts_with("Type") || kind.starts_with("Sort") {
            return false;
        }
    }
    if atoms.is_empty() || hypotheses.is_empty() || goal.is_empty() {
        return false;
    }
    hypotheses
        .into_iter()
        .chain(std::iter::once(goal))
        .all(|kind| propositional_over(kind, &atoms, definitions, 3))
}

/// A hypothesis whose consequent is syntactically the goal.
pub struct GoalPremise {
    pub hypothesis: String,
    pub statement_ids: Vec<String>,
}

/// One entry of Python `transcription_flags`.
pub struct Flag {
    pub result_id: String,
    pub argument_id: String,
    pub proof_steps: usize,
    pub single_application_of: Option<String>,
    pub assembly_of: Option<Vec<String>>,
    pub opaque_atoms: bool,
    pub goal_consequent_premises: Vec<GoalPremise>,
}

/// The flag of one result whose theorem was analysed (Python
/// `transcription_flags` loop body); `None` when nothing is flagged.
/// `declaration_tail` maps a statement ID to its Lean declaration's last component.
pub fn flag(
    analysis: Analysis,
    definitions: &Definitions,
    premises: &[&str],
    declaration_tail: &HashMap<&str, &str>,
    result_id: &str,
    argument_id: &str,
) -> Option<Flag> {
    let goal_forms = [
        strip_quantifier_prefix(&analysis.goal),
        strip_quantifier_prefix(&unfold_once(&analysis.goal, definitions)),
    ];
    let mut goal_premises = Vec::new();
    for (bracket, names, kind) in &analysis.groups {
        if *bracket != '(' {
            continue;
        }
        for name in names {
            if kind.is_empty() || kind.ends_with("Prop") || kind.ends_with("Type") {
                continue;
            }
            let ends = [
                consequent(kind),
                consequent(&unfold_once(kind, definitions)),
            ];
            if !ends.iter().flatten().any(|end| goal_forms.contains(end)) {
                continue;
            }
            let first = kind.split_whitespace().next().unwrap_or_default();
            let head = first.rsplit('.').next().unwrap_or(first);
            let mut statement_ids: Vec<String> = premises
                .iter()
                .filter(|sid| declaration_tail.get(*sid) == Some(&head))
                .map(|sid| (*sid).to_owned())
                .collect();
            statement_ids.sort();
            goal_premises.push(GoalPremise {
                hypothesis: name.clone(),
                statement_ids,
            });
        }
    }
    let opaque = opaque_atoms(&analysis.groups, &analysis.goal, definitions);
    let short = analysis.proof_steps <= SHORT_PROOF_STEPS;
    let assembly = analysis
        .assembly_of
        .as_ref()
        .is_some_and(|found| !found.is_empty());
    (!goal_premises.is_empty()
        || analysis.single_application_of.is_some()
        || assembly
        || opaque
        || short)
        .then(|| Flag {
            result_id: result_id.to_owned(),
            argument_id: argument_id.to_owned(),
            proof_steps: analysis.proof_steps,
            single_application_of: analysis.single_application_of,
            assembly_of: analysis.assembly_of,
            opaque_atoms: opaque,
            goal_consequent_premises: goal_premises,
        })
}

/// The analysis of a result's theorem in its Solution module under `root`.
pub fn analyze_result(root: &Path, solution_module: &str, theorem: &str) -> Option<Analysis> {
    let path = root.join(solution_module.replace('.', "/") + ".lean");
    if !path.is_file() {
        return None;
    }
    let text = fs::read_to_string(path).ok()?;
    analyze_source(&text, theorem.rsplit('.').next().unwrap_or(theorem))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The heuristic transcription kind of a proof, if any.
    #[derive(Debug, PartialEq, Eq)]
    pub enum Heuristic {
        SingleApplication,
        Assembly,
    }

    /// The heuristic kind of the theorem `name` in the Lean source `text`, as
    /// Python `transcription_flags` derives `single_application_of` and
    /// `assembly_of`.
    pub fn classify_source(text: &str, name: &str) -> Option<Heuristic> {
        let analysis = analyze_source(text, name)?;
        if analysis.single_application_of.is_some() {
            return Some(Heuristic::SingleApplication);
        }
        analysis
            .assembly_of
            .filter(|found| !found.is_empty())
            .map(|_| Heuristic::Assembly)
    }

    #[test]
    fn single_application_and_assembly() {
        let single = "theorem t (P Q : Prop) (h : P → Q) (hp : P) : Q := by\n  exact h hp\n";
        assert_eq!(
            classify_source(single, "t"),
            Some(Heuristic::SingleApplication)
        );
        let assembly = "theorem t (a : A) (b : B) : A ∧ B := ⟨a, b⟩\n";
        assert_eq!(classify_source(assembly, "t"), Some(Heuristic::Assembly));
        let destructured =
            "theorem t (h : A ∧ B) : B ∧ A := by\n  obtain ⟨a, b⟩ := h\n  exact ⟨b, a⟩\n";
        assert_eq!(
            classify_source(destructured, "t"),
            Some(Heuristic::Assembly)
        );
        let constructor =
            "theorem t (a : A) (b : B) : A ∧ B := by\n  constructor\n  · exact a\n  · exact b\n";
        assert_eq!(classify_source(constructor, "t"), Some(Heuristic::Assembly));
        let real = "theorem t (n : Nat) : n + 0 = n := by\n  simp\n";
        assert_eq!(classify_source(real, "t"), None);
        // A commented-out theorem and a longer name are not the theorem.
        let commented = "/- theorem t (h : Q) : Q := h -/\ntheorem t2 (h : Q) : Q := h\n";
        assert_eq!(classify_source(commented, "t"), None);
    }

    /// #1214: the classification follows the proof's logical shape, so
    /// equivalent proofs of one shape classify alike however they are written.
    #[test]
    fn single_application_follows_logical_shape() {
        let header = "theorem t {A : Type} (P Q R : A → Prop) (hAB : ∀ x, P x → Q x) \
                      (hBC : ∀ x, Q x → R x) : ∀ x, P x → R x :=";
        // A two-premise chain through a middle term is a derivation.
        for chain in [
            "by\n  intro x hx\n  exact hBC x (hAB x hx)\n",
            "by\n  intro x hx\n  have hQ := hAB x hx\n  exact hBC x hQ\n",
            "by\n  intro x hx\n  have hQ : Q x := hAB x hx\n  exact hBC x hQ\n",
            "by\n  intro x hx\n  apply hBC x\n  exact hAB x hx\n",
            "by\n  intro x hx\n  exact hBC x\n    (hAB x hx)\n",
            "by intro x hx; exact hBC x (hAB x hx)\n",
            "fun x hx => hBC x (hAB x hx)\n",
        ] {
            let source = format!("{header} {chain}");
            assert_eq!(classify_source(&source, "t"), None, "{chain}");
        }
        // A premise supplied through another premise's application is composed.
        let header = "theorem t {A : Type} (P R : A → Prop) (hBridge : ∀ x, P x ∧ P x → R x) \
                      (hP : ∀ x, P x) : ∀ x, R x :=";
        for composed in [
            "by\n  intro x\n  exact hBridge x ⟨hP x, hP x⟩\n",
            "fun x => hBridge x ⟨hP x, hP x⟩\n",
        ] {
            let source = format!("{header} {composed}");
            assert_eq!(classify_source(&source, "t"), None, "{composed}");
        }
        // One premise applied to what the binders supply verbatim is a
        // single application, however it is written.
        let header = "theorem t (A B C : Prop) (hBridge : A ∧ B → C) (a : A) (b : B) : C :=";
        for single in [
            "hBridge ⟨a, b⟩\n",
            "by\n  exact hBridge ⟨a, b⟩\n",
            "by\n  have hC := hBridge ⟨a, b⟩\n  exact hC\n",
            "by\n  apply hBridge\n  exact ⟨a, b⟩\n",
            "by\n  unfold Foo\n  exact (hBridge ⟨a, b⟩)\n",
        ] {
            let source = format!("{header} {single}");
            assert_eq!(
                classify_source(&source, "t"),
                Some(Heuristic::SingleApplication),
                "{single}"
            );
        }
        // Instantiation at introduced variables and projections of them.
        let source =
            "theorem t {W : Type} (o : W) (h : Strong o) : Weak o :=\n  fun x hx _ => h x hx.2 x\n";
        assert_eq!(
            classify_source(source, "t"),
            Some(Heuristic::SingleApplication)
        );
        let source = "theorem t (h : Strong) : Weak := by\n  intro x hx\n  obtain ⟨a, b⟩ := hx\n  exact h.mp x b\n";
        assert_eq!(
            classify_source(source, "t"),
            Some(Heuristic::SingleApplication)
        );
        // A destructured derived term is derived, and a lemma through dot
        // notation (`.trans`) is not a projection of the hypothesis.
        let source = "theorem t (hA : A) (hB : B) (h : X → Y) : Y := by\n  have p := g hA\n  obtain ⟨x, _⟩ := p\n  exact h x\n";
        assert_eq!(classify_source(source, "t"), None);
        let source = "theorem t (hR : R) (hS : S) : T := by\n  exact hR.trans hS\n";
        assert_eq!(classify_source(source, "t"), None);
    }

    #[test]
    fn helpers_follow_python() {
        assert_eq!(split_top_level("a, (b, c), d", ","), ["a", "(b, c)", "d"]);
        assert_eq!(split_top_level("a ⟩ b", "⟩"), ["a ⟩ b"]);
        assert_eq!(strip_lean_comments("x -- c\ny /- z -/ w"), "x \ny   w");
        assert_eq!(find_identifiers("⟨a, b.1, _⟩"), ["a", "b.1", "_"]);
        assert_eq!(split_lines("a\r\nb\n"), ["a", "b"]);
        assert_eq!(projection_head("h.left.2"), Some("h"));
        assert_eq!(projection_head("h.foo"), None);
    }

    #[test]
    fn warning_heuristics_follow_python() {
        let definitions = Definitions::from_pairs(&[("Bridge", &["P", "Q"], "P → Q")]);
        assert_eq!(unfold_once("Bridge A B", &definitions), "A → B");
        assert_eq!(unfold_once("Bridge A", &definitions), "Bridge A");
        assert_eq!(consequent("∀ x, (P x → Q x)").as_deref(), Some("Q x"));
        assert_eq!(consequent("P"), None);
        let source = "theorem t (A B : Prop) (h : Bridge A B) (a : A) : B := by\n  have x := h a\n  exact x\n  done\n";
        let analysis = analyze_source(source, "t").expect("theorem");
        assert_eq!(analysis.proof_steps, 3);
        let tails = HashMap::from([("STMT-BRIDGE", "Bridge")]);
        let flag =
            flag(analysis, &definitions, &["STMT-BRIDGE"], &tails, "R", "A").expect("flagged");
        assert!(flag.opaque_atoms);
        assert_eq!(flag.goal_consequent_premises[0].hypothesis, "h");
        assert_eq!(
            flag.goal_consequent_premises[0].statement_ids,
            ["STMT-BRIDGE"]
        );
        assert_eq!(
            definition_head("noncomputable def N.x : Prop := True"),
            Some(("N.x", 21))
        );
        assert_eq!(definition_head("definition x := 1"), None);
    }
}
