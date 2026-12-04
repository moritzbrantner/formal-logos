//! `truth senses triage` (#2352, step 1): a proposed fix class for every
//! entry of the legacy sense-index allowlist (one argument, one term).
//!
//! Proposals only: the triage reads records, the committed Lean export
//! (`corpus/sense-inclusions.json`) and Lean source text, and never edits a
//! record. Every proposal lists the evidence it used and a confidence; a
//! class is a starting point for a reviewed per-term decision, not a verdict.
//!
//! The classes, tried in this order (f first, then a to e) (the first that applies is the
//! proposal; `also` lists the other bookkeeping classes that apply):
//!
//! - **a, control** → `sense_mixing_control: true`. Structural signals only:
//!   the argument or one of its results is the subject of a `tests` relation;
//!   a result is the subject of `refutes` or `attacks`; a model record lists
//!   a result's Solution module or evaluates with a result theorem. The flag
//!   requires a premise-free argument, so an argument with premises is never
//!   proposed (the signal is listed as evidence). Words alone (a
//!   premise-free argument whose label or meaning says control, countermodel,
//!   witness, model, satisfiable, consistent) give only a low-confidence
//!   proposal, shown as `a?`.
//! - **f, over-link** (bookkeeping), checked first. The mixing comes from
//!   links the Lean types do not bear out (docs/corpus-model.md, "Which
//!   senses a statement links"): a statement links a sense whose declaration
//!   its type does not state (the fresh `direct` set of
//!   `corpus/sense-inclusions.json`), or the argument record's own
//!   `definition_ids` link a sense none of its statements uses. `direct` is
//!   no inventory outside the export's coverage (`candidate_records`: the
//!   senses of disambiguations of which the statement links two), so a
//!   linked sense outside it is unknown and kept. A dropped link is removable
//!   only when its definition defines nothing else the statement uses: the
//!   definition's other Lean vocabulary (its `lean_declaration`, backticked,
//!   dotted or CamelCase names) is matched against the export's `unfolded`
//!   constants. Proposed only when removing the links leaves one sense: `f`
//!   when every dropped link is verified, **`f?`** when a link's definition
//!   names vocabulary and no inventory exists (an argument-level link whose
//!   statements lack export records), and **m, mixed definition** when a
//!   dropped definition also defines vocabulary the type reaches (split the
//!   sense definition from the vocabulary definition first). Otherwise the
//!   over-links are evidence ("does not clear the entry") and the entry falls
//!   through. Under-links (a type states a sense its statement does not
//!   link) are listed too. Every entry lists the mixed definitions among its
//!   senses; the summary counts them.
//! - **a, control** → `sense_mixing_control: true`. Structural signals only:
//!   the argument or one of its results is the subject of a `tests` relation;
//!   a result is the subject of `refutes` or `attacks`; a model record lists
//!   a result's Solution module or evaluates with a result theorem. The flag
//!   requires a premise-free argument, so an argument with premises is never
//!   proposed (the signal is listed as evidence). Words alone (a
//!   premise-free argument whose label or meaning says control, countermodel,
//!   witness, model, satisfiable, consistent) give only a low-confidence
//!   proposal, shown as `a?`.
//! - **f, over-link** (bookkeeping), checked first. The mixing comes from
//!   links the Lean types do not bear out (docs/corpus-model.md, "Which
//!   senses a statement links"): a statement links a sense whose declaration
//!   its type does not state (the fresh `direct` set of
//!   `corpus/sense-inclusions.json`), or the argument record's own
//!   `definition_ids` link a sense none of its statements uses. Proposed
//!   only when removing those links leaves one sense; otherwise the
//!   over-links are listed as evidence ("does not clear the entry") and the
//!   entry falls through to a–e. An under-link (a type states an entry sense
//!   its statement does not link) is listed too. This is #2262's option (a).
//! - **b, split a compound record** → one disambiguation per word. The
//!   record's `term` names several words (separated by `versus`, `and`,
//!   commas or `or`; a parenthetical is dropped; a term of the form
//!   `word: reading versus reading` names readings of one word and is never
//!   compound, and neither are components that all share a word stem,
//!   `good in being and good in precepts`). Each sense is mapped to the component its definition's
//!   headword (`term`) shares most word stems with, normalised by the
//!   component's size; a tie maps nowhere. The entry is proposed when the
//!   entry's senses map to pairwise different components. The proposed
//!   records group every active sense of the record by component.
//! - **c, sense bridge** → `sense_bridges`. A premise (or the conclusion,
//!   `role: conclusion`) whose Lean type states the declarations of two of
//!   the entry's senses (`direct`), such that these statements connect every
//!   sense the entry mixes. A logical premise (`ExcludedMiddle`, …) and a
//!   statement proved by a definitional term (`Iff.rfl`, `rfl`, `id`, an
//!   identity pair, found in Lean source) are never proposed: they relate
//!   nothing without the premise (#2262, `bridge-names-senses`). Stating
//!   both is occurrence, not relation: direction and non-triviality stay
//!   with review, and a pair of senses one of which is defined from the
//!   other (#2212) lowers the confidence.
//! - **d, per-sense split** → `for_each_sense`. No inference step passes
//!   from one sense to another and no step joins them: each sense's
//!   statements form their own chain, or a step only conjoins its inputs'
//!   senses in its output. Heuristic.
//! - **e, research.** Everything else: a step passes from a statement in one
//!   sense to an output in another with no statement relating them
//!   (`passage`), or both senses feed one step whose output states neither
//!   (`joint`).
//!
//! Which senses a statement uses: the entry's senses its `definition_ids`
//! link; with a fresh `corpus/sense-inclusions.json` record for its
//! declaration, those whose declaration the type states (`direct`), the
//! linked senses the checker's used-sense rule counts as used (#2362:
//! reached, an untagged `Prop` binder, or a tag of the sense on the
//! declaration or a definition it unfolds), and linked senses it cannot
//! judge (no declaration, or outside the export's coverage: unknown, kept).
//! A link the checker counts as a use is never proposed as an over-link. Steps are the
//! argument's inference records (inputs and assumptions to output); an
//! argument without them is one step from its premises and commitments to
//! its conclusion.
//!
//! Deterministic: entries are sorted by term and argument, and every set is
//! ordered.

use crate::{Corpus, type_lints::LOGICAL_PREMISES};
use serde::Serialize;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::Path;

type Obj = Map<String, Value>;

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

/// The Lean facts the triage reads besides the records.
#[derive(Default)]
pub struct LeanFacts {
    /// The checker's sense index with the fresh inclusion data: the used-sense
    /// rule (owner decision 2026-12-03, #2362) is read from it
    /// ([`super::SenseIndex::unreached`]), so a link the checker counts as a
    /// use is never proposed for removal.
    pub(crate) index: super::SenseIndex,
    /// Statement declaration -> (direct, positive) sense declarations its
    /// type states (fresh entries of `corpus/sense-inclusions.json`).
    pub records: HashMap<String, (HashSet<String>, HashSet<String>)>,
    /// `(stronger, weaker)` sense uuids: the stronger declaration is defined
    /// from the weaker (#2212).
    pub includes: HashSet<(String, String)>,
    /// Declaration -> the theorem proving it by a definitional term.
    pub definitional: BTreeMap<String, String>,
    /// Statement declaration -> the project declarations its type unfolds
    /// (the export's `unfolded`) and the sense constants it states or
    /// reaches (`direct`, `reached`): the inventory a definition's vocabulary
    /// is matched against.
    pub unfolded: HashMap<String, HashSet<String>>,
    /// Statement declaration -> the sense declarations the export looked
    /// for (`candidate_records`: senses of disambiguations with at least
    /// two declared senses, one of which a statement with this declaration
    /// links). A linked sense outside
    /// this coverage is unknown, never absent.
    pub coverage: HashMap<String, HashSet<String>>,
    /// Stale entries of the export, ignored.
    pub stale: usize,
}

impl LeanFacts {
    /// The committed export at `root` and a scan of its Lean sources.
    pub fn load(root: &Path, corpus: &Corpus) -> Result<Self, String> {
        let disambiguations = corpus.entries("disambiguations");
        let loaded = super::inclusions::load(root, &disambiguations)?;
        let data = super::inclusions::read(root)?;
        let unfolded = data
            .map(|data| {
                data.records
                    .into_iter()
                    .filter(|(name, _)| loaded.records.contains_key(name))
                    .map(|(name, record)| {
                        // The export's `unfolded` stops at sense constants:
                        // the ones the type states or reaches belong to the
                        // inventory too.
                        let inventory = record
                            .unfolded
                            .into_iter()
                            .chain(record.direct)
                            .chain(record.reached)
                            .collect();
                        (name, inventory)
                    })
                    .collect()
            })
            .unwrap_or_default();
        let statements = corpus.entries("statements");
        let coverage = super::inclusions::candidate_records(&disambiguations, &statements)
            .into_iter()
            .map(|(name, senses)| {
                (
                    name.to_owned(),
                    senses.into_iter().map(str::to_owned).collect(),
                )
            })
            .collect();
        let (index, _) = super::sense_index(disambiguations.iter().copied())?
            .with_inclusions(root, &disambiguations)?;
        Ok(Self {
            records: loaded
                .records
                .into_iter()
                .map(|(name, reach)| (name, (reach.direct, reach.positive)))
                .collect(),
            index,
            includes: loaded.edges,
            definitional: definitional_declarations(&root.join("TruthCore")),
            unfolded,
            coverage,
            stale: loaded.stale.len(),
        })
    }
}

// ---------------------------------------------------------------------------
// Definitional statements in Lean source.

const DEFINITIONAL_TERMS: &[&str] = &["Iff.rfl", "rfl", "id", "Iff.intro", "⟨"];
const PROOF_SYNTAX: &[&str] = &[
    "by",
    "exact",
    "fun",
    "λ",
    "=>",
    "intro",
    "intros",
    "⟨",
    "⟩",
    ",",
    ";",
    "<;>",
    "(",
    ")",
    "_",
    "Iff.rfl",
    "rfl",
    "id",
    "Iff.intro",
];

fn tokens(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut current = String::new();
    for c in text.chars() {
        if c.is_whitespace() || "⟨⟩(),;".contains(c) {
            if !current.is_empty() {
                out.push(std::mem::take(&mut current));
            }
            if !c.is_whitespace() {
                out.push(c.to_string());
            }
        } else {
            current.push(c);
        }
    }
    if !current.is_empty() {
        out.push(current);
    }
    out
}

fn simple_name(token: &str) -> bool {
    let mut chars = token.chars();
    chars.next().is_some_and(|c| c.is_alphabetic() || c == '_')
        && token
            .chars()
            .all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
}

/// Whether a proof body is a definitional term: built only from `rfl`,
/// `Iff.rfl`, `id`, `Iff.intro`, anonymous constructors, `fun`/`intro`
/// binders and the names they bind.
pub fn definitional_body(body: &str) -> bool {
    let tokens = tokens(body);
    let mut bound: HashSet<&str> = HashSet::new();
    let mut binding = false;
    let mut core = false;
    for token in &tokens {
        let token = token.as_str();
        if matches!(token, "fun" | "λ" | "intro" | "intros") {
            binding = true;
            continue;
        }
        if binding && simple_name(token) && !PROOF_SYNTAX.contains(&token) {
            bound.insert(token);
            continue;
        }
        binding = false;
        if DEFINITIONAL_TERMS.contains(&token) {
            core = true;
        }
        if !(PROOF_SYNTAX.contains(&token) || bound.contains(token)) {
            return false;
        }
    }
    core
}

fn depth_step(c: char, depth: &mut i32) {
    match c {
        '(' | '[' | '{' | '⟨' => *depth += 1,
        ')' | ']' | '}' | '⟩' => *depth -= 1,
        _ => {}
    }
}

/// The byte offset of the first top-level occurrence of `needle`.
fn top_level(text: &str, needle: &str) -> Option<usize> {
    let mut depth = 0;
    for (index, c) in text.char_indices() {
        if depth == 0 && text[index..].starts_with(needle) {
            return Some(index);
        }
        depth_step(c, &mut depth);
    }
    None
}

/// The simple names a binder text introduces: in each bracketed group, the
/// names before its `:` (a bare `∀ x y,` binder list counts whole).
fn binder_names(binders: &str) -> HashSet<String> {
    let mut names = HashSet::new();
    let mut depth = 0;
    let mut group = String::new();
    for c in binders.chars() {
        let opens = matches!(c, '(' | '[' | '{' | '⦃');
        let closes = matches!(c, ')' | ']' | '}' | '⦄');
        if opens {
            depth += 1;
            if depth == 1 {
                group.clear();
                continue;
            }
        }
        if closes {
            depth -= 1;
            if depth == 0 {
                let before = group.split(':').next().unwrap_or_default();
                names.extend(
                    before
                        .split_whitespace()
                        .filter(|n| simple_name(n))
                        .map(str::to_owned),
                );
                continue;
            }
        }
        if depth >= 1 {
            group.push(c);
        } else if !c.is_whitespace() && c != ',' {
            // A bare binder outside brackets (`∀ x y, …`).
            group.push(c);
        } else if !group.is_empty() && depth == 0 {
            let before = group.split(':').next().unwrap_or_default().to_owned();
            if simple_name(&before) {
                names.insert(before);
            }
            group.clear();
        }
    }
    if depth == 0 && simple_name(group.trim()) {
        names.insert(group.trim().to_owned());
    }
    names
}

/// The head declaration of a theorem type that is one application of a
/// declaration to bound names only (`Decl a b`, after any `∀ …,` prefix,
/// each argument a name `bound` or the prefix introduces, or `_`), or `None`.
/// A theorem about particular arguments (one model) does not make the
/// declaration definitional.
fn applied_head(statement: &str, bound: &HashSet<String>) -> Option<String> {
    let mut bound = bound.clone();
    let mut rest = statement.trim();
    while let Some(after) = rest.strip_prefix('∀') {
        let comma = top_level(after, ",")?;
        bound.extend(binder_names(&after[..comma]));
        rest = after[comma + 1..].trim();
    }
    for operator in [
        "↔", "→", "∧", "∨", "=", "≠", "<", "≤", "¬", "∃", "×", "∀", "(",
    ] {
        if top_level(rest, operator).is_some() {
            return None;
        }
    }
    let mut words = rest.split_whitespace();
    let head = words.next()?;
    if !head
        .chars()
        .next()
        .is_some_and(|c| c.is_alphabetic() || c == '_')
    {
        return None;
    }
    words
        .all(|word| word == "_" || bound.contains(word))
        .then(|| head.to_owned())
}

/// Declarations under `directory` proved by a definitional term
/// ([`definitional_body`]): for every `theorem`/`lemma` whose type is one
/// application of a declaration, the declaration's possible full names (the
/// enclosing namespaces and opened namespaces as prefixes), mapped to the
/// theorem.
pub fn definitional_declarations(directory: &Path) -> BTreeMap<String, String> {
    let mut files = Vec::new();
    collect_lean(directory, &mut files);
    files.sort();
    let mut found = BTreeMap::new();
    for file in files {
        let Ok(source) = fs::read_to_string(&file) else {
            continue;
        };
        scan_definitional(
            &crate::transcription::strip_lean_comments(&source),
            &mut found,
        );
    }
    found
}

fn collect_lean(directory: &Path, found: &mut Vec<std::path::PathBuf>) {
    let Ok(entries) = fs::read_dir(directory) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_lean(&path, found);
        } else if path.extension().is_some_and(|ext| ext == "lean") {
            found.push(path);
        }
    }
}

/// [`definitional_declarations`] over one comment-free source.
pub fn scan_definitional(source: &str, found: &mut BTreeMap<String, String>) {
    // (is_namespace, name) scopes, and the namespaces opened in the file.
    let mut scopes: Vec<(bool, String)> = Vec::new();
    let mut opened: BTreeSet<String> = BTreeSet::new();
    let lines: Vec<&str> = source.lines().collect();
    let mut index = 0;
    while index < lines.len() {
        let line = lines[index];
        index += 1;
        let trimmed = line.trim();
        let mut words = trimmed.split_whitespace();
        match words.next() {
            Some("namespace") => {
                if let Some(name) = words.next() {
                    scopes.push((true, name.to_owned()));
                }
                continue;
            }
            Some("section") => {
                scopes.push((false, words.next().unwrap_or_default().to_owned()));
                continue;
            }
            Some("end") => {
                scopes.pop();
                continue;
            }
            Some("open") => {
                for name in words.take_while(|word| *word != "in") {
                    opened.insert(name.to_owned());
                }
                continue;
            }
            _ => {}
        }
        if line.starts_with(char::is_whitespace) || trimmed.is_empty() {
            continue;
        }
        let mut rest = trimmed;
        while let Some(after) = rest.strip_prefix("@[") {
            let Some(end) = top_level(after, "]") else {
                break;
            };
            rest = after[end + 1..].trim_start();
        }
        for modifier in ["private ", "protected ", "nonrec "] {
            rest = rest.strip_prefix(modifier).unwrap_or(rest).trim_start();
        }
        let Some(after) = rest
            .strip_prefix("theorem ")
            .or_else(|| rest.strip_prefix("lemma "))
        else {
            continue;
        };
        let mut block = after.to_owned();
        while index < lines.len()
            && (lines[index].starts_with(char::is_whitespace) || lines[index].trim().is_empty())
        {
            block.push('\n');
            block.push_str(lines[index]);
            index += 1;
        }
        let name = block
            .split_whitespace()
            .next()
            .unwrap_or_default()
            .to_owned();
        let signature = &block[name.len()..];
        let Some(assign) = top_level(signature, ":=") else {
            continue;
        };
        let (header, body) = (&signature[..assign], &signature[assign + 2..]);
        let Some(colon) = top_level(header, ":") else {
            continue;
        };
        let Some(head) = applied_head(&header[colon + 1..], &binder_names(&header[..colon])) else {
            continue;
        };
        let head = head.as_str();
        if !definitional_body(body) {
            continue;
        }
        let namespaces: Vec<&str> = scopes
            .iter()
            .filter(|(namespace, _)| *namespace)
            .map(|(_, name)| name.as_str())
            .collect();
        let theorem = namespaces
            .iter()
            .copied()
            .chain(std::iter::once(name.as_str()))
            .collect::<Vec<_>>()
            .join(".");
        let mut prefixes: Vec<String> = (0..=namespaces.len())
            .map(|n| namespaces[..n].join("."))
            .collect();
        prefixes.extend(opened.iter().cloned());
        for prefix in prefixes {
            let full = if prefix.is_empty() {
                head.to_owned()
            } else {
                format!("{prefix}.{head}")
            };
            found.entry(full).or_insert_with(|| theorem.clone());
        }
    }
}

// ---------------------------------------------------------------------------
// Definition vocabulary.

/// Whether `word` names Lean vocabulary: a dotted name whose components are
/// identifiers, one of them capitalised (`Commissioning.Gave`), or a
/// CamelCase word (`NecessaryAt`).
fn lean_name(word: &str) -> bool {
    let parts: Vec<&str> = word.split('.').collect();
    let identifier = |part: &&str| {
        part.chars()
            .next()
            .is_some_and(|c| c.is_alphabetic() || c == '_')
            && part
                .chars()
                .all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
    };
    if !parts.iter().all(identifier) {
        return false;
    }
    let camel = |part: &str| {
        let mut chars = part.chars();
        chars.next().is_some_and(char::is_uppercase)
            && part.chars().any(char::is_lowercase)
            && part.chars().skip(1).any(char::is_uppercase)
    };
    if parts.len() > 1 {
        parts.iter().all(|part| part.len() > 1)
            && parts
                .iter()
                .any(|part| part.chars().next().is_some_and(char::is_uppercase))
    } else {
        camel(word)
    }
}

/// The Lean vocabulary a definition record names besides its sense's own
/// declaration: its `lean_declaration`, and the Lean names (backticked,
/// dotted or CamelCase) in its `term`, `definition` and `note`.
pub fn definition_vocabulary(
    definition: &Obj,
    sense_declaration: Option<&str>,
) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    let own = definition.get("lean_declaration").and_then(Value::as_str);
    names.extend(own.map(str::to_owned));
    for field in ["term", "definition", "note"] {
        for word in text(definition, field)
            .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.' || c == '\''))
        {
            let word = word.trim_matches('.');
            if lean_name(word) {
                names.insert(word.to_owned());
            }
        }
    }
    if let Some(declaration) = sense_declaration {
        let last = declaration.rsplit('.').next().unwrap_or(declaration);
        names.retain(|name| {
            name != declaration && name != last && !declaration.ends_with(&format!(".{name}"))
        });
    }
    names
}

/// Whether vocabulary `name` matches constant `constant`: the same name, a
/// suffix of it (`Commissioning.Gave`), or, for a one-word name, one of its
/// components (a structure whose projection the type reaches).
fn names_constant(name: &str, constant: &str) -> bool {
    constant == name
        || constant.ends_with(&format!(".{name}"))
        || (!name.contains('.') && constant.split('.').any(|part| part == name))
}

// ---------------------------------------------------------------------------
// Compound records.

const STOPWORDS: &[&str] = &[
    "a", "an", "the", "of", "in", "and", "or", "to", "for", "by", "as", "at", "on", "with",
    "versus", "its", "it", "one", "is", "be", "from", "into", "that", "this", "lean", "selected",
    "sense", "reading",
];

fn stems(text: &str) -> BTreeSet<String> {
    text.to_lowercase()
        .split(|c: char| !c.is_alphanumeric())
        .filter(|word| !word.is_empty() && !STOPWORDS.contains(word))
        .map(|word| word.chars().take(5).collect())
        .collect()
}

/// The words a compound disambiguation `term` names, or `None` when it names
/// one word (a parenthetical is dropped; `word: readings` names one word, and
/// so do components that all share a word stem).
pub fn compound_components(term: &str) -> Option<Vec<String>> {
    let mut plain = String::new();
    let mut depth = 0;
    for c in term.chars() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ if depth == 0 => plain.push(c),
            _ => {}
        }
    }
    if plain.contains(':') {
        return None;
    }
    let mut parts = vec![plain];
    for separator in [" versus ", " vs ", ", and ", ", ", " and ", " or ", "/"] {
        parts = parts
            .iter()
            .flat_map(|part| part.split(separator).map(str::to_owned).collect::<Vec<_>>())
            .collect();
    }
    let parts: Vec<String> = parts
        .into_iter()
        .map(|part| part.trim().to_owned())
        .filter(|part| !stems(part).is_empty())
        .collect();
    if parts.len() < 2 {
        return None;
    }
    // Components sharing a word ("good in being and good in precepts",
    // "uniting cause versus efficient cause") are readings of that word.
    let mut shared = stems(&parts[0]);
    for part in &parts[1..] {
        shared = shared.intersection(&stems(part)).cloned().collect();
    }
    shared.is_empty().then_some(parts)
}

/// The component a sense's definition headword belongs to: the unique best
/// share of the component's stems found in the headword.
pub fn component_of(headword: &str, components: &[String]) -> Option<usize> {
    let words = stems(headword);
    let scores: Vec<f64> = components
        .iter()
        .map(|component| {
            let own = stems(component);
            own.intersection(&words).count() as f64 / own.len().max(1) as f64
        })
        .collect();
    let best = scores.iter().copied().fold(0.0, f64::max);
    if best <= 0.0 {
        return None;
    }
    let winners: Vec<usize> = (0..scores.len()).filter(|&i| scores[i] == best).collect();
    (winners.len() == 1).then(|| winners[0])
}

// ---------------------------------------------------------------------------
// The triage.

#[derive(Clone, Debug)]
struct SenseInfo {
    label: String,
    declaration: Option<String>,
    definition: String,
    disambiguation: String,
}

/// One proposed sense bridge.
#[derive(Debug, Serialize, Clone, PartialEq)]
pub struct BridgeCandidate {
    pub statement_id: String,
    pub role: &'static str,
    pub lean_declaration: String,
    /// Sense labels the type states.
    pub states: Vec<String>,
    /// Whether every stated sense occurs outside negative positions.
    pub positive: bool,
}

/// A statement that states two senses but may not be a bridge.
#[derive(Debug, Serialize, Clone, PartialEq)]
pub struct ExcludedBridge {
    pub statement_id: String,
    pub lean_declaration: String,
    pub reason: String,
}

/// The proposed records of a compound split.
#[derive(Debug, Serialize, Clone, PartialEq)]
pub struct Split {
    pub disambiguation_id: String,
    pub term: String,
    /// Component -> sense labels (every active sense of the record).
    pub records: BTreeMap<String, Vec<String>>,
    /// Active senses mapped to no component.
    pub unmapped: Vec<String>,
}

/// One allowlist entry and its proposal.
#[derive(Debug, Serialize, Clone)]
pub struct Proposal {
    pub argument_id: String,
    pub argument_label: String,
    pub term: String,
    pub sense_ids: Vec<String>,
    pub senses: Vec<String>,
    /// `a`, `l`, `b`, `c`, `d` or `e`.
    pub class: &'static str,
    /// A finer kind within the class.
    pub kind: &'static str,
    /// `high`, `medium` or `low`.
    pub confidence: &'static str,
    pub proposal: String,
    pub evidence: Vec<String>,
    /// Other bookkeeping classes whose signals also hold.
    pub also: Vec<&'static str>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub bridges: Vec<BridgeCandidate>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub excluded_bridges: Vec<ExcludedBridge>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub split: Option<Split>,
    /// Definitions of the entry's senses that also define other Lean
    /// vocabulary (candidates for splitting sense from vocabulary).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub mixed_definitions: Vec<String>,
}

impl Proposal {
    /// `a?` for a control proposed from words alone, `f?` for an
    /// unverified over-link.
    pub fn shown_class(&self) -> String {
        if self.class == "f" && self.kind == "unverified" {
            "f?".into()
        } else if self.class == "a" && self.kind == "textual" {
            "a?".into()
        } else {
            self.class.into()
        }
    }
}

/// Per-term counts.
#[derive(Debug, Serialize, Clone)]
pub struct TermSummary {
    pub term: String,
    pub uses: usize,
    pub by_class: BTreeMap<String, usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub split: Option<Split>,
}

/// The whole triage.
#[derive(Debug, Serialize)]
pub struct Triage {
    pub entries: Vec<Proposal>,
    pub terms: Vec<TermSummary>,
    pub totals: BTreeMap<String, usize>,
    /// Classes f, m, a and b: record changes reviewed by Codex and the
    /// coordinator (owner plan, #2352).
    pub bookkeeping: usize,
    /// Classes c, d and e: the full independent semantic challenge.
    pub challenge: usize,
    /// Distinct mixed definitions among the entries' senses.
    pub mixed_definitions: usize,
    /// Sense definitions in the corpus that are mixed.
    pub mixed_definitions_corpus: usize,
    pub fresh_lean_records: usize,
    pub stale_lean_records: usize,
    pub definitional_declarations: usize,
}

struct Context<'a> {
    corpus: &'a Corpus,
    facts: &'a LeanFacts,
    senses: HashMap<String, SenseInfo>,
    /// Definition -> active sense uuids.
    by_definition: HashMap<String, Vec<String>>,
    /// Argument -> its result records.
    results: HashMap<String, Vec<&'a Obj>>,
    /// Subject id -> relation predicates.
    predicates: HashMap<String, BTreeSet<String>>,
    model_modules: HashSet<String>,
    model_theorems: HashSet<String>,
}

impl<'a> Context<'a> {
    fn new(corpus: &'a Corpus, facts: &'a LeanFacts) -> Self {
        let mut senses = HashMap::new();
        let mut by_definition: HashMap<String, Vec<String>> = HashMap::new();
        for (id, record) in corpus.records_by_id("disambiguations") {
            for sense in super::active_senses(&record.fields).filter_map(Value::as_object) {
                let sense_id = text(sense, "id").to_owned();
                let definition = text(sense, "definition_id").to_owned();
                if !senses.contains_key(&sense_id) {
                    by_definition
                        .entry(definition.clone())
                        .or_default()
                        .push(sense_id.clone());
                }
                senses.entry(sense_id).or_insert(SenseInfo {
                    label: text(sense, "label").to_owned(),
                    declaration: Some(text(sense, "lean_declaration"))
                        .filter(|d| !d.is_empty())
                        .map(str::to_owned),
                    definition,
                    disambiguation: id.to_owned(),
                });
            }
        }
        let mut results: HashMap<String, Vec<&Obj>> = HashMap::new();
        for (_, record) in corpus.records_by_id("results") {
            results
                .entry(text(&record.fields, "argument_id").to_owned())
                .or_default()
                .push(&record.fields);
        }
        let mut predicates: HashMap<String, BTreeSet<String>> = HashMap::new();
        for (_, record) in corpus.records_by_id("relations") {
            predicates
                .entry(text(&record.fields, "subject_id").to_owned())
                .or_default()
                .insert(text(&record.fields, "predicate").to_owned());
        }
        let mut model_modules = HashSet::new();
        let mut model_theorems = HashSet::new();
        for (_, record) in corpus.records_by_id("models") {
            model_modules.extend(
                list(&record.fields, "modules")
                    .into_iter()
                    .map(str::to_owned),
            );
            for evaluation in record
                .fields
                .get("evaluations")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .filter_map(Value::as_object)
            {
                model_theorems.insert(text(evaluation, "theorem").to_owned());
            }
        }
        Self {
            corpus,
            facts,
            senses,
            by_definition,
            results,
            predicates,
            model_modules,
            model_theorems,
        }
    }

    fn label(&self, sense: &str) -> String {
        self.senses
            .get(sense)
            .map_or_else(|| sense.to_owned(), |info| info.label.clone())
    }

    fn labels<'s>(&self, senses: impl IntoIterator<Item = &'s String>) -> String {
        let mut labels: Vec<String> = senses.into_iter().map(|s| self.label(s)).collect();
        labels.sort();
        labels.join(", ")
    }

    fn statement(&self, id: &str) -> Option<&'a Obj> {
        self.corpus
            .get("statements", id)
            .map(|record| &record.fields)
    }

    /// The entry senses a record's `definition_ids` link.
    fn linked(&self, record: &Obj, entry: &BTreeSet<String>) -> BTreeSet<String> {
        list(record, "definition_ids")
            .into_iter()
            .flat_map(|definition| self.by_definition.get(definition).into_iter().flatten())
            .filter(|sense| entry.contains(*sense))
            .cloned()
            .collect()
    }

    /// The entry senses a statement uses: its links, or, when the export has
    /// a fresh record for its declaration, the senses its type states plus
    /// the linked senses the used-sense rule counts as used (#2362: reached,
    /// an untagged `Prop` binder, or a tag of the sense on the declaration or
    /// a definition it unfolds; [`super::SenseIndex::unreached`]) and those
    /// it cannot judge (no declaration, or a declaration outside the export's
    /// coverage for this record: unknown, kept). The flag says whether Lean
    /// data was used.
    fn used(&self, statement: &Obj, entry: &BTreeSet<String>) -> (BTreeSet<String>, bool) {
        let linked = self.linked(statement, entry);
        let declaration = text(statement, "lean_declaration");
        let Some((direct, _)) = self.facts.records.get(declaration) else {
            return (linked, false);
        };
        let covered = self.facts.coverage.get(declaration);
        let used = self
            .senses_stated(direct, entry)
            .into_iter()
            .chain(linked.into_iter().filter(|sense| {
                // Used under the checker's rule (#2362): never an over-link.
                !self.facts.index.unreached(sense, Some(declaration))
                    // Unknown, kept: no declaration, or outside what the
                    // export looked for (its `direct` is no inventory there).
                    || self.senses[sense]
                        .declaration
                        .as_ref()
                        .is_none_or(|d| !covered.is_some_and(|covered| covered.contains(d)))
            }))
            .collect();
        (used, true)
    }

    /// The entry senses whose declaration is in `direct`.
    fn senses_stated(&self, direct: &HashSet<String>, entry: &BTreeSet<String>) -> Vec<String> {
        entry
            .iter()
            .filter(|sense| {
                self.senses
                    .get(*sense)
                    .and_then(|info| info.declaration.as_ref())
                    .is_some_and(|declaration| direct.contains(declaration))
            })
            .cloned()
            .collect()
    }

    /// The entry senses a statement's type states (`direct`, `positive`).
    fn stated(&self, declaration: &str, entry: &BTreeSet<String>) -> Option<(Vec<String>, bool)> {
        let (direct, positive) = self.facts.records.get(declaration)?;
        let stated = self.senses_stated(direct, entry);
        let all_positive = stated.iter().all(|sense| {
            self.senses[sense]
                .declaration
                .as_ref()
                .is_some_and(|declaration| positive.contains(declaration))
        });
        Some((stated, all_positive))
    }
}

fn connected(senses: &BTreeSet<String>, edges: &[(String, String)]) -> bool {
    let Some(start) = senses.iter().next() else {
        return true;
    };
    let mut seen: BTreeSet<&str> = BTreeSet::from([start.as_str()]);
    let mut changed = true;
    while changed {
        changed = false;
        for (a, b) in edges {
            if seen.contains(a.as_str()) != seen.contains(b.as_str()) {
                seen.insert(a);
                seen.insert(b);
                changed = true;
            }
        }
    }
    senses.iter().all(|sense| seen.contains(sense.as_str()))
}

const CONTROL_WORDS: &[&str] = &[
    "countermodel",
    "counter-model",
    "control",
    "witness",
    "model",
    "satisfiable",
    "consistent",
    "fails in",
    "compatib",
];

/// Triage every allowlist entry (`{argument: {term: [sense uuids]}}`).
pub fn triage(corpus: &Corpus, allowlist: &Value, facts: &LeanFacts) -> Triage {
    let context = Context::new(corpus, facts);
    let mut entries: Vec<(String, String, Vec<String>)> = Vec::new();
    for (argument, terms) in allowlist
        .get("arguments")
        .and_then(Value::as_object)
        .into_iter()
        .flatten()
    {
        for (term, senses) in terms.as_object().into_iter().flatten() {
            let senses = senses
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(Value::as_str)
                .map(str::to_owned)
                .collect();
            entries.push((term.clone(), argument.clone(), senses));
        }
    }
    entries.sort();
    let proposals: Vec<Proposal> = entries
        .iter()
        .filter_map(|(term, argument, senses)| classify(&context, argument, term, senses))
        .collect();
    let mut result = summarize(proposals, facts);
    result.mixed_definitions_corpus = context
        .senses
        .values()
        .filter_map(|info| {
            let definition = corpus.get("definitions", &info.definition)?;
            (!definition_vocabulary(&definition.fields, info.declaration.as_deref()).is_empty())
                .then_some(info.definition.as_str())
        })
        .collect::<BTreeSet<_>>()
        .len();
    result
}

fn summarize(proposals: Vec<Proposal>, facts: &LeanFacts) -> Triage {
    let mut totals: BTreeMap<String, usize> = BTreeMap::new();
    let mut terms: BTreeMap<String, TermSummary> = BTreeMap::new();
    for proposal in &proposals {
        let class = proposal.shown_class();
        *totals.entry(class.clone()).or_default() += 1;
        let summary = terms
            .entry(proposal.term.clone())
            .or_insert_with(|| TermSummary {
                term: proposal.term.clone(),
                uses: 0,
                by_class: BTreeMap::new(),
                split: None,
            });
        summary.uses += 1;
        *summary.by_class.entry(class).or_default() += 1;
        if summary.split.is_none() {
            summary.split = proposal.split.clone();
        }
    }
    let mut terms: Vec<TermSummary> = terms.into_values().collect();
    terms.sort_by(|a, b| b.uses.cmp(&a.uses).then_with(|| a.term.cmp(&b.term)));
    let bookkeeping = proposals
        .iter()
        .filter(|p| matches!(p.class, "f" | "m" | "a" | "b"))
        .count();
    let mixed_definitions = proposals
        .iter()
        .flat_map(|p| p.mixed_definitions.iter())
        .collect::<BTreeSet<_>>()
        .len();
    Triage {
        mixed_definitions,
        mixed_definitions_corpus: 0,
        challenge: proposals.len() - bookkeeping,
        bookkeeping,
        entries: proposals,
        terms,
        totals,
        fresh_lean_records: facts.records.len(),
        stale_lean_records: facts.stale,
        definitional_declarations: facts.definitional.len(),
    }
}

fn classify(context: &Context, argument_id: &str, term: &str, ids: &[String]) -> Option<Proposal> {
    let argument = &context.corpus.get("arguments", argument_id)?.fields;
    let entry: BTreeSet<String> = ids.iter().cloned().collect();
    let mut proposal = Proposal {
        argument_id: argument_id.to_owned(),
        argument_label: text(argument, "label").to_owned(),
        term: term.to_owned(),
        sense_ids: ids.to_vec(),
        senses: {
            let mut labels: Vec<String> = ids.iter().map(|id| context.label(id)).collect();
            labels.sort();
            labels
        },
        class: "e",
        kind: "",
        confidence: "low",
        proposal: String::new(),
        evidence: Vec::new(),
        also: Vec::new(),
        bridges: Vec::new(),
        excluded_bridges: Vec::new(),
        split: None,
        mixed_definitions: Vec::new(),
    };
    for sense in &entry {
        let Some(info) = context.senses.get(sense) else {
            continue;
        };
        let mixed = context
            .corpus
            .get("definitions", &info.definition)
            .is_some_and(|definition| {
                !definition_vocabulary(&definition.fields, info.declaration.as_deref()).is_empty()
            });
        if mixed {
            proposal.mixed_definitions.push(info.definition.clone());
        }
    }
    proposal.mixed_definitions.sort();
    proposal.mixed_definitions.dedup();
    let premises = list(argument, "premise_statement_ids");
    let conclusion = text(argument, "conclusion_statement_id");
    let statement_ids: Vec<&str> = std::iter::once(conclusion)
        .chain(premises.iter().copied())
        .chain(list(argument, "commitment_statement_ids"))
        .collect();

    // (a) control or countermodel.
    let control = control_signal(context, argument_id, argument);
    let premise_free = premises.is_empty();
    if let Some((kind, _, evidence)) = &control {
        if premise_free {
            proposal.evidence.push(evidence.clone());
        } else if *kind != "textual" {
            proposal.evidence.push(format!(
                "{evidence}, but the argument has {} premise(s) and `sense_mixing_control` requires none",
                premises.len()
            ));
        }
    }
    let control = control.filter(|_| premise_free);
    let textual = control
        .as_ref()
        .is_some_and(|(kind, _, _)| *kind == "textual");
    // Words never outrank structure: a textual control is tried after c.
    let (a, a_textual) = if textual {
        (None, control)
    } else {
        (control, None)
    };

    // (f) over-links. Each dropped link is checked against what its
    // definition defines besides the sense: a definition that also names
    // vocabulary the statement's type reaches is still used (a mixed
    // definition), so its link is not an over-link until it is split.
    let mut statement_linked: BTreeSet<String> = BTreeSet::new();
    let mut statement_used: BTreeSet<String> = BTreeSet::new();
    let mut overlinks: Vec<String> = Vec::new();
    let mut underlinks: Vec<String> = Vec::new();
    let mut used_by: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    let mut lean_backed = 0usize;
    // Per dropped link: verified removable, unverified, or covered.
    let (mut verified, mut unverified, mut covered) = (0usize, 0usize, 0usize);
    let mut inventory: HashSet<String> = HashSet::new();
    let mut inventory_complete = true;
    for &id in &statement_ids {
        let Some(statement) = context.statement(id) else {
            continue;
        };
        let declaration = text(statement, "lean_declaration");
        match context.facts.unfolded.get(declaration) {
            Some(unfolded) => {
                inventory.extend(unfolded.iter().cloned());
                inventory.insert(declaration.to_owned());
            }
            None if !context.linked(statement, &entry).is_empty() || !declaration.is_empty() => {
                inventory_complete = false;
            }
            None => {}
        }
    }
    let mut judge = |sense: &str, reached: Option<HashSet<String>>| -> String {
        let Some(info) = context.senses.get(sense) else {
            unverified += 1;
            return "unverified".into();
        };
        let Some(definition) = context.corpus.get("definitions", &info.definition) else {
            unverified += 1;
            return "unverified".into();
        };
        let vocabulary = definition_vocabulary(&definition.fields, info.declaration.as_deref());
        if vocabulary.is_empty() {
            verified += 1;
            return "its definition defines nothing else".into();
        }
        let Some(reached) = reached else {
            unverified += 1;
            return format!(
                "unverified: its definition also names {} and no full inventory of the constants reached is available",
                vocabulary.iter().cloned().collect::<Vec<_>>().join(", ")
            );
        };
        let matched: Vec<String> = vocabulary
            .iter()
            .filter(|name| {
                reached
                    .iter()
                    .any(|constant| names_constant(name, constant))
            })
            .cloned()
            .collect();
        if matched.is_empty() {
            verified += 1;
            "its definition's other vocabulary is not reached".into()
        } else {
            covered += 1;
            format!(
                "kept: mixed definition {} also defines {}, which the type reaches",
                info.definition,
                matched.join(", ")
            )
        }
    };
    for &id in &statement_ids {
        let Some(statement) = context.statement(id) else {
            continue;
        };
        let linked = context.linked(statement, &entry);
        let (used, lean) = context.used(statement, &entry);
        lean_backed += usize::from(lean && !linked.is_empty());
        let declaration = text(statement, "lean_declaration");
        let over: BTreeSet<String> = linked.difference(&used).cloned().collect();
        let under: BTreeSet<String> = used.difference(&linked).cloned().collect();
        for sense in &over {
            let reached = context.facts.unfolded.get(declaration).map(|unfolded| {
                let mut reached = unfolded.clone();
                reached.insert(declaration.to_owned());
                reached
            });
            let verdict = judge(sense, reached);
            overlinks.push(format!(
                "over-link: statement {id} ({declaration}) links {} but its type states {}; {verdict}",
                context.label(sense),
                if used.is_empty() {
                    "none of the entry's senses".to_owned()
                } else {
                    context.labels(&used)
                }
            ));
        }
        if !under.is_empty() {
            underlinks.push(format!(
                "under-link: statement {id} ({declaration}) states {} but does not link {}",
                context.labels(&under),
                if under.len() == 1 { "it" } else { "them" }
            ));
        }
        statement_linked.extend(linked);
        statement_used.extend(used.iter().cloned());
        used_by.insert(id, used);
    }
    let argument_linked = context.linked(argument, &entry);
    let argument_extra: BTreeSet<String> = argument_linked
        .difference(&statement_used)
        .cloned()
        .collect();
    for sense in &argument_extra {
        let verdict = judge(sense, inventory_complete.then(|| inventory.clone()));
        overlinks.push(format!(
            "over-link: the argument record links {}, which none of its statements uses; {verdict}",
            context.label(sense)
        ));
    }
    let clears = statement_used.len() < 2 && !overlinks.is_empty();
    let f = clears.then(|| {
        let statement_over = statement_linked != statement_used;
        let kind = if covered > 0 {
            "mixed_definition"
        } else if unverified > 0 {
            "unverified"
        } else {
            match (statement_over, argument_extra.is_empty()) {
                (true, true) => "statement",
                (false, _) => "argument",
                (true, false) => "statement_and_argument",
            }
        };
        let remains = if statement_used.is_empty() {
            "no sense of the term".to_owned()
        } else {
            context.labels(&statement_used)
        };
        let (class, confidence, text) = match kind {
            "mixed_definition" => (
                "m",
                if unverified > 0 { "low" } else { "medium" },
                format!(
                    "split each mixed definition into a sense definition and a vocabulary definition, relink the vocabulary, then remove the sense links; {remains} then remains"
                ),
            ),
            "unverified" => (
                "f",
                "low",
                format!(
                    "unverified over-link: check that each dropped definition covers nothing the statement uses before removing it; {remains} then remains"
                ),
            ),
            _ => (
                "f",
                if kind == "argument" { "medium" } else { "high" },
                format!(
                    "remove the over-links (#2262 option a) after checking each statement's meaning; {remains} then remains"
                ),
            ),
        };
        (class, kind, confidence, text)
    });
    let _ = (verified, &statement_linked);
    if !clears {
        for line in &mut overlinks {
            line.push_str(" (removing the over-links does not clear the entry)");
        }
    }

    // (b) compound record split.
    let b = compound_split(context, &entry);

    // (c) sense bridges.
    let mut edges: Vec<(String, String)> = Vec::new();
    let mut weak_bridge = false;
    for &id in &statement_ids {
        let Some(statement) = context.statement(id) else {
            continue;
        };
        let declaration = text(statement, "lean_declaration");
        let Some((stated, positive)) = context.stated(declaration, &entry) else {
            continue;
        };
        if stated.len() < 2 {
            continue;
        }
        if LOGICAL_PREMISES.contains(&declaration) {
            proposal.excluded_bridges.push(ExcludedBridge {
                statement_id: id.to_owned(),
                lean_declaration: declaration.to_owned(),
                reason: "a logical premise relates no senses".into(),
            });
            continue;
        }
        if let Some(theorem) = context.facts.definitional.get(declaration) {
            proposal.excluded_bridges.push(ExcludedBridge {
                statement_id: id.to_owned(),
                lean_declaration: declaration.to_owned(),
                reason: format!(
                    "definitional: `{theorem}` proves it by a definitional term, so it bridges nothing"
                ),
            });
            continue;
        }
        let included = stated.iter().any(|x| {
            stated
                .iter()
                .any(|y| context.facts.includes.contains(&(x.clone(), y.clone())))
        });
        weak_bridge |= !positive || included || id == conclusion;
        for (i, x) in stated.iter().enumerate() {
            for y in &stated[i + 1..] {
                edges.push((x.clone(), y.clone()));
            }
        }
        let mut states: Vec<String> = stated.iter().map(|s| context.label(s)).collect();
        states.sort();
        proposal.bridges.push(BridgeCandidate {
            statement_id: id.to_owned(),
            role: if id == conclusion {
                "conclusion"
            } else {
                "premise"
            },
            lean_declaration: declaration.to_owned(),
            states,
            positive,
        });
        if included {
            proposal.evidence.push(format!(
                "statement {id} states senses one of which is defined from the other (#2212): a bridge must run against the inclusion"
            ));
        }
    }
    let target = if statement_used.len() >= 2 {
        &statement_used
    } else {
        &entry
    };
    let c = !proposal.bridges.is_empty() && connected(target, &edges);
    if !proposal.bridges.is_empty() && !c {
        proposal.evidence.push(format!(
            "partial bridge candidates do not connect every used sense ({})",
            context.labels(target)
        ));
    }

    // (d) / (e) from the inference steps.
    let steps = steps(context, argument, &premises, conclusion);
    let mut passage: Option<String> = None;
    let mut joint: Option<String> = None;
    let mut parallel = false;
    for (inputs, output) in &steps {
        let senses_of = |id: &str| -> BTreeSet<String> {
            used_by.get(id).cloned().unwrap_or_else(|| {
                context
                    .statement(id)
                    .map(|statement| context.used(statement, &entry).0)
                    .unwrap_or_default()
            })
        };
        let out = senses_of(output);
        let mut inward: BTreeSet<String> = BTreeSet::new();
        for input in inputs {
            let senses = senses_of(input);
            for sense in &senses {
                if !out.is_empty() && !out.contains(sense) && passage.is_none() {
                    passage = Some(format!(
                        "statement {input} in {} feeds {output} in {}",
                        context.label(sense),
                        context.labels(&out)
                    ));
                }
            }
            inward.extend(senses);
        }
        if inward.len() >= 2 && out.is_empty() && joint.is_none() {
            joint = Some(format!(
                "inputs in {} jointly feed {output}, which states none of them",
                context.labels(&inward)
            ));
        }
        if inward.len() >= 2 && out.len() >= 2 && inward.is_subset(&out) {
            parallel = true;
        }
    }

    let also = |chosen: &str| -> Vec<&'static str> {
        let mut also = Vec::new();
        if a.is_some() && chosen != "a" {
            also.push("a");
        }
        if b.is_some() && chosen != "b" {
            also.push("b");
        }
        if c && chosen != "c" {
            also.push("c");
        }
        if a_textual.is_some() && chosen != "a" {
            also.push("a?");
        }
        also
    };

    if let Some((class, kind, confidence, text)) = &f {
        proposal.class = class;
        proposal.kind = kind;
        proposal.confidence = confidence;
        proposal.proposal = text.clone();
    } else if let Some((kind, confidence, _)) = a {
        proposal.class = "a";
        proposal.kind = kind;
        proposal.confidence = confidence;
        proposal.proposal =
            "declare `sense_mixing_control: true` (premise-free control or countermodel)".into();
    } else if let Some((split, evidence, confidence)) = &b {
        proposal.class = "b";
        proposal.kind = "split_record";
        proposal.confidence = confidence;
        proposal.proposal = format!(
            "split disambiguation {} into one record per word; a passage between the words then needs an ordinary premise, which the Lean types already require",
            split.disambiguation_id
        );
        proposal.evidence.push(evidence.clone());
    } else if c {
        proposal.class = "c";
        proposal.kind = if proposal.bridges.iter().all(|b| b.role == "conclusion") {
            "conclusion_bridge"
        } else {
            "premise_bridge"
        };
        proposal.confidence = if weak_bridge { "low" } else { "medium" };
        proposal.proposal = format!(
            "declare `sense_bridges` from {} after checking that its content relates the senses in the direction the argument passes and is not provable without it",
            proposal
                .bridges
                .iter()
                .map(|b| format!("{} ({})", b.statement_id, b.role))
                .collect::<Vec<_>>()
                .join(", ")
        );
    } else if let Some((kind, confidence, _)) = a_textual {
        proposal.class = "a";
        proposal.kind = kind;
        proposal.confidence = confidence;
        proposal.proposal = "possibly a control (words only): check the result's purpose before declaring `sense_mixing_control: true`".into();
    } else if let Some(passage) = passage {
        proposal.class = "e";
        proposal.kind = "passage";
        proposal.confidence = if lean_backed > 0 { "medium" } else { "low" };
        proposal.proposal =
            "research: an inference step passes between the senses with no statement relating them"
                .into();
        proposal.evidence.push(passage);
    } else if let Some(joint) = joint {
        proposal.class = "e";
        proposal.kind = "joint";
        proposal.confidence = "low";
        proposal.proposal = "research: both senses feed one step to a conclusion stating neither; decide whether they are one term's senses at all".into();
        proposal.evidence.push(joint);
    } else {
        proposal.class = "d";
        // The statements using several of the entry's senses.
        let multiple: Vec<&str> = used_by
            .iter()
            .filter(|(_, senses)| senses.len() > 1)
            .map(|(id, _)| *id)
            .collect();
        let one_unexported = multiple.len() == 1
            && context.statement(multiple[0]).is_some_and(|statement| {
                !context
                    .facts
                    .records
                    .contains_key(text(statement, "lean_declaration"))
            });
        proposal.kind = if parallel {
            "parallel_conjuncts"
        } else if one_unexported {
            "one_statement"
        } else {
            "disjoint_chains"
        };
        proposal.confidence = if parallel && lean_backed > 0 {
            "medium"
        } else {
            "low"
        };
        proposal.proposal = match proposal.kind {
            "parallel_conjuncts" => "split per sense (`for_each_sense`), or declare the conclusion as its own bridge when each conjunct is derived in its own sense (#1558)".into(),
            "one_statement" => format!(
                "only statement {} links several senses and Lean data is missing: if its type states each in its own conjunct it is its own bridge (#1558) or the argument splits per sense; otherwise correct its links",
                multiple[0]
            ),
            _ => "split per sense (`for_each_sense`): no step passes between the senses".into(),
        };
        proposal.evidence.push(format!(
            "{} step(s); no input in one sense feeds an output in another",
            steps.len()
        ));
    }
    proposal.also = also(proposal.class);
    if let Some((split, evidence, _)) = b {
        if proposal.class != "b" {
            proposal.evidence.push(evidence);
        }
        proposal.split = Some(split);
    }
    proposal.evidence.extend(overlinks);
    proposal.evidence.extend(underlinks);
    if lean_backed == 0 {
        proposal.evidence.push(
            "no fresh Lean export for any statement linking the entry's senses: links only".into(),
        );
    }
    let undeclared: BTreeSet<String> = entry
        .iter()
        .filter(|sense| {
            context
                .senses
                .get(*sense)
                .is_some_and(|info| info.declaration.is_none())
        })
        .cloned()
        .collect();
    if !undeclared.is_empty() {
        proposal.evidence.push(format!(
            "{} ha{} no Lean declaration, so no type can state {}; give each sense its own declaration first (#1233)",
            context.labels(&undeclared),
            if undeclared.len() == 1 { "s" } else { "ve" },
            if undeclared.len() == 1 { "it" } else { "them" }
        ));
    }
    Some(proposal)
}

fn control_signal(
    context: &Context,
    argument_id: &str,
    argument: &Obj,
) -> Option<(&'static str, &'static str, String)> {
    let results = context
        .results
        .get(argument_id)
        .cloned()
        .unwrap_or_default();
    let predicates = |id: &str| context.predicates.get(id).cloned().unwrap_or_default();
    if predicates(argument_id).contains("tests") {
        return Some((
            "tests",
            "high",
            "the argument is the subject of a `tests` relation".into(),
        ));
    }
    for result in &results {
        let id = text(result, "id");
        let found = predicates(id);
        if found.contains("tests") {
            return Some((
                "tests",
                "high",
                format!("result {id} is the subject of a `tests` relation"),
            ));
        }
        if context.model_theorems.contains(text(result, "theorem")) {
            return Some((
                "model_check",
                "high",
                format!("result {id}'s theorem evaluates a model record"),
            ));
        }
        if let Some(predicate) = ["refutes", "attacks"].iter().find(|p| found.contains(**p)) {
            return Some((
                "refutation",
                "medium",
                format!("result {id} is the subject of a `{predicate}` relation"),
            ));
        }
        if context
            .model_modules
            .contains(text(result, "solution_module"))
        {
            return Some((
                "model_module",
                "medium",
                format!("a model record lists result {id}'s Solution module"),
            ));
        }
    }
    let words = format!("{} {}", text(argument, "label"), text(argument, "meaning")).to_lowercase();
    CONTROL_WORDS
        .iter()
        .find(|word| words.contains(**word))
        .map(|word| {
            (
                "textual",
                "low",
                format!("label or meaning says `{word}` (words only)"),
            )
        })
}

/// The inference steps of an argument: (inputs, output).
fn steps(
    context: &Context,
    argument: &Obj,
    premises: &[&str],
    conclusion: &str,
) -> Vec<(Vec<String>, String)> {
    let mut steps = Vec::new();
    for id in list(argument, "inference_ids") {
        let Some(inference) = context.corpus.get("inferences", id) else {
            continue;
        };
        let fields = &inference.fields;
        let inputs = list(fields, "input_statement_ids")
            .into_iter()
            .chain(list(fields, "assumption_statement_ids"))
            .map(str::to_owned)
            .collect();
        steps.push((inputs, text(fields, "output_statement_id").to_owned()));
    }
    if steps.is_empty() {
        steps.push((
            premises
                .iter()
                .copied()
                .chain(list(argument, "commitment_statement_ids"))
                .map(str::to_owned)
                .collect(),
            conclusion.to_owned(),
        ));
    }
    steps
}

fn compound_split(
    context: &Context,
    entry: &BTreeSet<String>,
) -> Option<(Split, String, &'static str)> {
    let first = entry.iter().next()?;
    let info = context.senses.get(first)?;
    if entry.iter().any(|sense| {
        context.senses.get(sense).map(|i| &i.disambiguation) != Some(&info.disambiguation)
    }) {
        return None;
    }
    let record = &context
        .corpus
        .get("disambiguations", &info.disambiguation)?
        .fields;
    let term = text(record, "term");
    let components = compound_components(term)?;
    let headword = |sense: &str| -> String {
        context
            .corpus
            .get("definitions", &context.senses[sense].definition)
            .map(|definition| text(&definition.fields, "term").to_owned())
            .unwrap_or_default()
    };
    let mut records: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut unmapped = Vec::new();
    for sense in super::active_senses(record).filter_map(Value::as_object) {
        let id = text(sense, "id");
        match component_of(&headword(id), &components) {
            Some(index) => records
                .entry(components[index].clone())
                .or_default()
                .push(text(sense, "label").to_owned()),
            None => unmapped.push(text(sense, "label").to_owned()),
        }
    }
    let mut mapped: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for sense in entry {
        let index = component_of(&headword(sense), &components)?;
        mapped.entry(index).or_default().push(context.label(sense));
    }
    if mapped.values().any(|senses| senses.len() > 1) {
        return None;
    }
    let evidence = format!(
        "record term \"{term}\" names {}; headwords: {}",
        components
            .iter()
            .map(|c| format!("\"{c}\""))
            .collect::<Vec<_>>()
            .join(", "),
        entry
            .iter()
            .map(|sense| format!("{} \"{}\"", context.label(sense), headword(sense)))
            .collect::<Vec<_>>()
            .join("; ")
    );
    let confidence = if unmapped.is_empty() { "medium" } else { "low" };
    Some((
        Split {
            disambiguation_id: info.disambiguation.clone(),
            term: term.to_owned(),
            records,
            unmapped,
        },
        evidence,
        confidence,
    ))
}

// ---------------------------------------------------------------------------
// Text output.

const CLASS_ORDER: &[&str] = &["f", "f?", "m", "a", "a?", "b", "c", "d", "e"];

impl Triage {
    /// Only the entries for `term` and/or `argument`, with summaries recomputed.
    pub fn filtered(self, term: Option<&str>, argument: Option<&str>) -> Self {
        if term.is_none() && argument.is_none() {
            return self;
        }
        let facts = LeanFacts {
            stale: self.stale_lean_records,
            ..LeanFacts::default()
        };
        let (fresh, definitional) = (self.fresh_lean_records, self.definitional_declarations);
        let corpus_mixed = self.mixed_definitions_corpus;
        let entries = self
            .entries
            .into_iter()
            .filter(|p| term.is_none_or(|t| p.term == t))
            .filter(|p| argument.is_none_or(|a| p.argument_id == a))
            .collect();
        let mut out = summarize(entries, &facts);
        out.fresh_lean_records = fresh;
        out.definitional_declarations = definitional;
        out.mixed_definitions_corpus = corpus_mixed;
        out
    }

    /// The summary: totals, queues and terms ranked by uses.
    pub fn summary_text(&self, top: usize) -> String {
        let mut lines = vec![format!(
            "sense triage: {} allowlist entr{} ({} fresh Lean record(s), {} stale ignored; {} definitional declaration name(s))",
            self.entries.len(),
            if self.entries.len() == 1 { "y" } else { "ies" },
            self.fresh_lean_records,
            self.stale_lean_records,
            self.definitional_declarations
        )];
        lines.push(format!(
            "classes: {}",
            CLASS_ORDER
                .iter()
                .map(|class| format!("{class} {}", self.totals.get(*class).copied().unwrap_or(0)))
                .collect::<Vec<_>>()
                .join(", ")
        ));
        lines.push(format!(
            "bookkeeping queue (f, f?, m, a, a?, b): {}; challenge queue (c, d, e): {}\nmixed definitions (a sense and other vocabulary in one record): {} among the entries' senses, {} in the corpus",
            self.bookkeeping, self.challenge, self.mixed_definitions, self.mixed_definitions_corpus
        ));
        lines.push(String::new());
        lines.push(format!("| Term | Uses | {} |", CLASS_ORDER.join(" | ")));
        lines.push(format!(
            "| --- | --- |{}",
            " --- |".repeat(CLASS_ORDER.len())
        ));
        for summary in self.terms.iter().take(top) {
            lines.push(format!(
                "| {} | {} | {} |",
                summary.term,
                summary.uses,
                CLASS_ORDER
                    .iter()
                    .map(|class| summary
                        .by_class
                        .get(*class)
                        .copied()
                        .unwrap_or(0)
                        .to_string())
                    .collect::<Vec<_>>()
                    .join(" | ")
            ));
        }
        if self.terms.len() > top {
            lines.push(format!("({} more term(s))", self.terms.len() - top));
        }
        lines.join("\n") + "\n"
    }

    /// One block per entry.
    pub fn entries_text(&self) -> String {
        let mut out = String::new();
        let mut term = "";
        for proposal in &self.entries {
            if proposal.term != term {
                term = &proposal.term;
                out.push_str(&format!("\n## {term}\n"));
                if let Some(split) = self
                    .terms
                    .iter()
                    .find(|summary| summary.term == term)
                    .and_then(|summary| summary.split.as_ref())
                {
                    out.push_str(&format!(
                        "proposed split of {}: {}{}\n",
                        split.disambiguation_id,
                        split
                            .records
                            .iter()
                            .map(|(component, senses)| format!(
                                "\"{component}\" <- {}",
                                senses.join(", ")
                            ))
                            .collect::<Vec<_>>()
                            .join("; "),
                        if split.unmapped.is_empty() {
                            String::new()
                        } else {
                            format!("; unmapped: {}", split.unmapped.join(", "))
                        }
                    ));
                }
            }
            out.push_str(&format!(
                "\n- [{}/{} {}] {} {} ({})\n  proposal: {}\n",
                proposal.shown_class(),
                proposal.kind,
                proposal.confidence,
                proposal.argument_id,
                proposal.senses.join(", "),
                proposal.argument_label,
                proposal.proposal
            ));
            for line in &proposal.evidence {
                out.push_str(&format!("  evidence: {line}\n"));
            }
            for bridge in &proposal.bridges {
                out.push_str(&format!(
                    "  bridge candidate: {} ({}, {}) states {}{}\n",
                    bridge.statement_id,
                    bridge.role,
                    bridge.lean_declaration,
                    bridge.states.join(", "),
                    if bridge.positive {
                        ""
                    } else {
                        " (one only under a negation)"
                    }
                ));
            }
            for excluded in &proposal.excluded_bridges {
                out.push_str(&format!(
                    "  not a bridge: {} ({}): {}\n",
                    excluded.statement_id, excluded.lean_declaration, excluded.reason
                ));
            }
            if !proposal.also.is_empty() {
                out.push_str(&format!("  also: {}\n", proposal.also.join(", ")));
            }
            if !proposal.mixed_definitions.is_empty() {
                out.push_str(&format!(
                    "  mixed definitions: {}\n",
                    proposal.mixed_definitions.join(", ")
                ));
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn definitional_bodies() {
        for body in [
            "Iff.rfl",
            "fun _ _ => Iff.rfl",
            "by intro h; exact Iff.rfl",
            "⟨id, id⟩",
            "fun x => ⟨fun h => h, fun h => h⟩",
            "rfl",
        ] {
            assert!(definitional_body(body), "{body}");
        }
        for body in [
            "h",
            "by simp",
            "fun x => helper x",
            "⟨h1, h2⟩",
            "ExcludedMiddle.em p",
            "trivial",
        ] {
            assert!(!definitional_body(body), "{body}");
        }
    }

    #[test]
    fn scans_theorems_proved_definitionally() {
        let source = "namespace A.B\nopen C\n\ndef Bridge : Prop := ∀ x : Nat, x = x\n\ntheorem bridge_holds : Bridge :=\n  fun _ => rfl\n\ntheorem other (h : P) : Other := h\n\ntheorem iffs : X ↔ Y := Iff.rfl\n\ntheorem general {F : Type} (f : F) (s : S) : General f s :=\n  fun _ _ => Iff.rfl\n\ntheorem forall_general : ∀ (f : F) s, Quantified f s := fun _ _ _ => Iff.rfl\n\n-- One model: the declaration is not definitional in general.\ntheorem oneModel : InModel rivalFrame occurrenceContent :=\n  fun _ _ _ => Iff.rfl\n\nend A.B\n";
        let mut found = BTreeMap::new();
        scan_definitional(source, &mut found);
        assert_eq!(
            found.get("A.B.Bridge").map(String::as_str),
            Some("A.B.bridge_holds")
        );
        assert!(found.contains_key("C.Bridge"));
        assert!(
            !found
                .keys()
                .any(|k| k.ends_with("Other") || k.ends_with('X'))
        );
        assert!(found.contains_key("A.B.General"));
        assert!(found.contains_key("A.B.Quantified"));
        assert!(!found.keys().any(|k| k.ends_with("InModel")));
    }

    #[test]
    fn compound_terms_and_components() {
        assert_eq!(
            compound_components("nonnecessary versus contingent root"),
            Some(vec!["nonnecessary".into(), "contingent root".into()])
        );
        assert_eq!(compound_components("God"), None);
        assert_eq!(
            compound_components("good in being and good in practical precepts"),
            None
        );
        assert_eq!(
            compound_components("uniting cause versus efficient cause versus cause of being"),
            None
        );
        assert_eq!(
            compound_components("necessary (scenario versus worlds)"),
            None
        );
        assert_eq!(
            compound_components("Church: visible society and spiritual community"),
            None
        );
        let components = compound_components("nonnecessary versus contingent root").unwrap();
        assert_eq!(
            component_of("nonnecessary root of the selected relation", &components),
            Some(0)
        );
        assert_eq!(component_of("modal contingency", &components), Some(1));
        assert_eq!(component_of("unrelated", &components), None);
    }

    // -----------------------------------------------------------------
    // A fixture corpus with one argument per class.

    use serde_json::json;

    const T1: &str = "11111111-1111-4111-8111-111111111111";
    const T2: &str = "22222222-2222-4222-8222-222222222222";
    const C1: &str = "33333333-3333-4333-8333-333333333333";
    const C2: &str = "44444444-4444-4444-8444-444444444444";
    const T1_DECL: &str = "TruthCore.Fix.tFirst";
    const M1: &str = "55555555-5555-4555-8555-555555555555";
    const M2: &str = "66666666-6666-4666-8666-666666666666";
    const M1_DECL: &str = "TruthCore.Fix.mFirst";
    const M2_DECL: &str = "TruthCore.Fix.mSecond";
    const T2_DECL: &str = "TruthCore.Fix.tSecond";

    struct Root(std::path::PathBuf);

    impl Drop for Root {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn put(root: &Path, kind: &str, record: Value) {
        let directory = root.join("corpus").join(kind);
        fs::create_dir_all(&directory).unwrap();
        let id = record["id"].as_str().unwrap().to_owned();
        fs::write(directory.join(format!("{id}.json")), record.to_string()).unwrap();
    }

    fn statement(root: &Path, id: &str, definitions: &[&str], declaration: Option<&str>) {
        let mut record = json!({"id": id, "label": id, "paraphrase": id,
                                "definition_ids": definitions});
        if let Some(declaration) = declaration {
            record["lean_declaration"] = json!(declaration);
        }
        put(root, "statements", record);
    }

    fn argument(root: &Path, id: &str, label: &str, premises: &[&str], conclusion: &str) -> Value {
        let inference = format!("inf-{id}");
        put(
            root,
            "inferences",
            json!({"id": inference, "label": "step", "rule": "fixture",
            "meaning": "fixture", "input_statement_ids": premises,
            "output_statement_id": conclusion, "assumption_statement_ids": [],
            "discharged_statement_ids": []}),
        );
        let record = json!({"id": id, "label": label, "meaning": "fixture",
                            "premise_statement_ids": premises,
                            "conclusion_statement_id": conclusion, "inference_ids": [inference]});
        put(root, "arguments", record.clone());
        record
    }

    /// The fixture: a one-word term T (senses T_1, T_2) and a compound term
    /// C, "apple versus pear" (senses C_1, C_2), with one argument per class.
    fn fixture(name: &str) -> (Root, Corpus, Value, LeanFacts) {
        let root = std::env::temp_dir().join(format!("truth-triage-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        for (id, term) in [
            ("def-t1", "t, first reading"),
            ("def-t2", "t, second reading"),
            ("def-apple", "apple fruit"),
            ("def-pear", "pear fruit"),
            ("def-m1", "m, first reading"),
            ("def-m2", "m, second reading, with `Commissioning.Gave`"),
        ] {
            put(
                &root,
                "definitions",
                json!({"id": id, "label": id, "term": term,
                                             "definition": term, "basis": "stipulative"}),
            );
        }
        put(
            &root,
            "disambiguations",
            json!({"id": "dis-t", "label": "T", "term": "t",
            "resolution": "fixture", "term_label": "T", "senses": [
                {"id": T1, "label": "T_1", "definition_id": "def-t1", "lean_declaration": T1_DECL},
                {"id": T2, "label": "T_2", "definition_id": "def-t2", "lean_declaration": T2_DECL}]}),
        );
        put(
            &root,
            "disambiguations",
            json!({"id": "dis-c", "label": "C",
            "term": "apple versus pear", "resolution": "fixture", "term_label": "C", "senses": [
                {"id": C1, "label": "C_1", "definition_id": "def-apple", "lean_declaration": "TruthCore.Fix.apple"},
                {"id": C2, "label": "C_2", "definition_id": "def-pear", "lean_declaration": "TruthCore.Fix.pear"}]}),
        );
        put(
            &root,
            "disambiguations",
            json!({"id": "dis-m", "label": "M", "term": "m",
            "resolution": "fixture", "term_label": "M", "senses": [
                {"id": M1, "label": "M_1", "definition_id": "def-m1", "lean_declaration": M1_DECL},
                {"id": M2, "label": "M_2", "definition_id": "def-m2", "lean_declaration": M2_DECL}]}),
        );
        statement(&root, "s-m1", &["def-m1"], None);
        statement(
            &root,
            "s-mixed",
            &["def-m1", "def-m2"],
            Some("TruthCore.Fix.mixedStmt"),
        );
        statement(
            &root,
            "s-mixed-clear",
            &["def-m1", "def-m2"],
            Some("TruthCore.Fix.mixedClear"),
        );
        statement(
            &root,
            "s-uncovered",
            &["def-t1", "def-t2"],
            Some("TruthCore.Fix.uncovered"),
        );
        statement(&root, "s-1", &["def-t1"], None);
        statement(&root, "s-2", &["def-t2"], None);
        statement(&root, "s-12", &["def-t1", "def-t2"], None);
        statement(&root, "s-none", &[], None);
        statement(
            &root,
            "s-over",
            &["def-t1", "def-t2"],
            Some("TruthCore.Fix.over"),
        );
        statement(
            &root,
            "s-bridge",
            &["def-t1", "def-t2"],
            Some("TruthCore.Fix.bridge"),
        );
        statement(
            &root,
            "s-rfl",
            &["def-t1", "def-t2"],
            Some("TruthCore.Fix.rflBridge"),
        );
        statement(
            &root,
            "s-lem",
            &["def-t1", "def-t2"],
            Some(LOGICAL_PREMISES[0]),
        );
        statement(&root, "s-under", &["def-t1"], Some("TruthCore.Fix.under"));
        // Both links reached through a sense constant, neither stated
        // directly (ACTUAL-FULL-FUSION-WITHOUT-NECESSITY under SUM_AND_FUSION).
        statement(
            &root,
            "s-reached",
            &["def-t1", "def-t2"],
            Some("TruthCore.Fix.reached"),
        );
        statement(&root, "s-apple", &["def-apple"], None);
        statement(&root, "s-pear", &["def-pear"], None);
        argument(&root, "arg-tests", "Fixture control", &[], "s-12");
        put(
            &root,
            "results",
            json!({"id": "res-tests", "label": "r", "argument_id": "arg-tests",
            "challenge_module": "M", "solution_module": "M", "theorem": "t",
            "comparator_config": "c", "status": "solution-present"}),
        );
        put(
            &root,
            "relations",
            json!({"id": "rel-1", "label": "r", "subject_kind": "result",
            "subject_id": "res-tests", "predicate": "tests", "object_kind": "statement",
            "object_id": "s-1"}),
        );
        argument(
            &root,
            "arg-words",
            "A countermodel for the fixture",
            &[],
            "s-12",
        );
        // A control signal with premises: never proposed as a control.
        argument(&root, "arg-tests-premised", "Premised", &["s-1"], "s-2");
        put(
            &root,
            "relations",
            json!({"id": "rel-2", "label": "r", "subject_kind": "argument",
            "subject_id": "arg-tests-premised", "predicate": "tests", "object_kind": "statement",
            "object_id": "s-1"}),
        );
        let mut linked = argument(&root, "arg-link", "Argument link", &["s-1"], "s-1");
        linked["definition_ids"] = json!(["def-t2"]);
        put(&root, "arguments", linked);
        argument(&root, "arg-over", "Over-link", &["s-1"], "s-over");
        argument(&root, "arg-reached", "Reached links", &[], "s-reached");
        argument(&root, "arg-compound", "Compound", &["s-apple"], "s-pear");
        argument(&root, "arg-bridge", "Bridge", &["s-1", "s-bridge"], "s-2");
        argument(
            &root,
            "arg-rfl",
            "Definitional bridge",
            &["s-1", "s-rfl"],
            "s-2",
        );
        argument(&root, "arg-lem", "LEM bridge", &["s-1", "s-lem"], "s-2");
        argument(&root, "arg-parallel", "Parallel", &["s-1", "s-2"], "s-12");
        argument(&root, "arg-passage", "Passage", &["s-1"], "s-2");
        argument(&root, "arg-joint", "Joint", &["s-1", "s-2"], "s-none");
        argument(&root, "arg-under", "Under-link", &["s-under"], "s-1");
        argument(&root, "arg-uncovered", "Uncovered", &["s-1"], "s-uncovered");
        argument(&root, "arg-mixed", "Mixed", &["s-m1"], "s-mixed");
        argument(
            &root,
            "arg-mixed-clear",
            "Mixed clear",
            &["s-m1"],
            "s-mixed-clear",
        );
        let mut unverified = argument(&root, "arg-unverified", "Unverified", &["s-m1"], "s-m1");
        unverified["definition_ids"] = json!(["def-m2"]);
        put(&root, "arguments", unverified);
        let corpus = Corpus::load(&root).unwrap();
        let mut arguments = serde_json::Map::new();
        for id in [
            "arg-tests",
            "arg-words",
            "arg-tests-premised",
            "arg-link",
            "arg-over",
            "arg-reached",
            "arg-bridge",
            "arg-rfl",
            "arg-lem",
            "arg-parallel",
            "arg-passage",
            "arg-joint",
            "arg-under",
            "arg-uncovered",
        ] {
            arguments.insert(id.into(), json!({"T": [T1, T2]}));
        }
        for id in ["arg-mixed", "arg-mixed-clear", "arg-unverified"] {
            arguments.insert(id.into(), json!({"M": [M1, M2]}));
        }
        arguments.insert("arg-compound".into(), json!({"C": [C1, C2]}));
        let allowlist = json!({"arguments": arguments});
        let set =
            |names: &[&str]| -> HashSet<String> { names.iter().map(|n| (*n).to_owned()).collect() };
        let mut facts = LeanFacts::default();
        facts.records.insert(
            "TruthCore.Fix.over".into(),
            (set(&[T1_DECL]), set(&[T1_DECL])),
        );
        facts.records.insert(
            "TruthCore.Fix.under".into(),
            (set(&[T1_DECL, T2_DECL]), set(&[T1_DECL, T2_DECL])),
        );
        for declaration in [
            "TruthCore.Fix.bridge",
            "TruthCore.Fix.rflBridge",
            LOGICAL_PREMISES[0],
        ] {
            facts.records.insert(
                declaration.into(),
                (set(&[T1_DECL, T2_DECL]), set(&[T1_DECL, T2_DECL])),
            );
        }
        // The export looked only for T_1 here: T_2 is unknown, not absent.
        facts.records.insert(
            "TruthCore.Fix.uncovered".into(),
            (set(&[T1_DECL]), set(&[T1_DECL])),
        );
        facts
            .coverage
            .insert("TruthCore.Fix.uncovered".into(), set(&[T1_DECL]));
        for declaration in ["TruthCore.Fix.mixedStmt", "TruthCore.Fix.mixedClear"] {
            facts
                .records
                .insert(declaration.into(), (set(&[M1_DECL]), set(&[M1_DECL])));
            facts
                .coverage
                .insert(declaration.into(), set(&[M1_DECL, M2_DECL]));
        }
        facts.unfolded.insert(
            "TruthCore.Fix.mixedStmt".into(),
            set(&["TruthCore.Fix.Commissioning.Gave"]),
        );
        facts.unfolded.insert(
            "TruthCore.Fix.mixedClear".into(),
            set(&["TruthCore.Fix.Other"]),
        );
        for declaration in [
            "TruthCore.Fix.over",
            "TruthCore.Fix.bridge",
            "TruthCore.Fix.rflBridge",
            "TruthCore.Fix.under",
            LOGICAL_PREMISES[0],
        ] {
            facts
                .coverage
                .insert(declaration.into(), set(&[T1_DECL, T2_DECL]));
        }
        // What the Lean scan reports for `theorem rflBridgeHolds : rflBridge := Iff.rfl`.
        let mut scanned = BTreeMap::new();
        scan_definitional(
            "namespace TruthCore.Fix\n\ntheorem rflBridgeHolds : rflBridge :=\n  fun _ => Iff.rfl\n\nend TruthCore.Fix\n",
            &mut scanned,
        );
        facts.definitional = scanned;
        facts
            .records
            .insert("TruthCore.Fix.reached".into(), (set(&[]), set(&[])));
        facts
            .coverage
            .insert("TruthCore.Fix.reached".into(), set(&[T1_DECL, T2_DECL]));
        index_facts(&mut facts, &corpus);
        facts
            .index
            .record_reach
            .get_mut("TruthCore.Fix.reached")
            .unwrap()
            .reached = set(&[T1_DECL, T2_DECL]);
        (Root(root), corpus, allowlist, facts)
    }

    /// The checker's index for the fixture: each record reaches exactly what
    /// it states (`direct`), with no binders and no tags, unless a test says
    /// otherwise.
    fn index_facts(facts: &mut LeanFacts, corpus: &Corpus) {
        let disambiguations = corpus.entries("disambiguations");
        let mut index = crate::senses::sense_index(disambiguations.iter().copied()).unwrap();
        for disambiguation in &disambiguations {
            for sense in disambiguation.fields["senses"]
                .as_array()
                .into_iter()
                .flatten()
            {
                index.declarations.insert(
                    sense["id"].as_str().unwrap().to_owned(),
                    sense["lean_declaration"].as_str().unwrap().to_owned(),
                );
            }
        }
        for (declaration, (direct, positive)) in &facts.records {
            let mut unfolded = facts.unfolded.get(declaration).cloned().unwrap_or_default();
            unfolded.insert(declaration.clone());
            index.record_reach.insert(
                declaration.clone(),
                crate::senses::inclusions::Reach {
                    direct: direct.clone(),
                    positive: positive.clone(),
                    reached: direct.clone(),
                    binders: HashSet::new(),
                    unfolded,
                },
            );
        }
        facts.index = index;
    }

    fn proposal<'t>(triage: &'t Triage, argument: &str) -> &'t Proposal {
        triage
            .entries
            .iter()
            .find(|p| p.argument_id == argument)
            .unwrap()
    }

    #[test]
    fn one_argument_per_class() {
        let (_root, corpus, allowlist, facts) = fixture("classes");
        let result = triage(&corpus, &allowlist, &facts);
        let class = |argument: &str| {
            let p = proposal(&result, argument);
            (p.shown_class(), p.kind, p.confidence)
        };
        assert_eq!(class("arg-tests"), ("a".into(), "tests", "high"));
        assert_eq!(class("arg-words"), ("a?".into(), "textual", "low"));
        assert_eq!(class("arg-link"), ("f".into(), "argument", "medium"));
        assert_eq!(class("arg-over"), ("f".into(), "statement", "high"));
        assert_eq!(
            class("arg-compound"),
            ("b".into(), "split_record", "medium")
        );
        assert_eq!(
            class("arg-bridge"),
            ("c".into(), "premise_bridge", "medium")
        );
        assert_eq!(
            class("arg-parallel"),
            ("d".into(), "parallel_conjuncts", "low")
        );
        assert_eq!(class("arg-passage"), ("e".into(), "passage", "low"));
        assert_eq!(class("arg-joint"), ("e".into(), "joint", "low"));
        // A tested argument with premises is not proposed as a control.
        let premised = proposal(&result, "arg-tests-premised");
        assert_eq!(premised.class, "e");
        assert!(
            premised
                .evidence
                .iter()
                .any(|e| e.contains("requires none"))
        );
        // The split groups every sense of the compound record by word.
        let split = proposal(&result, "arg-compound").split.clone().unwrap();
        assert_eq!(split.records["apple"], vec!["C_1"]);
        assert_eq!(split.records["pear"], vec!["C_2"]);
        // The bridge names its statement and the senses its type states.
        let bridge = &proposal(&result, "arg-bridge").bridges[0];
        assert_eq!(
            (bridge.statement_id.as_str(), bridge.role),
            ("s-bridge", "premise")
        );
        assert_eq!(bridge.states, vec!["T_1", "T_2"]);
        // An under-link: the type states T_2, which the statement does not
        // link; removing links cannot clear the entry.
        let under = proposal(&result, "arg-under");
        assert_ne!(under.class, "f");
        assert!(
            under
                .evidence
                .iter()
                .any(|e| e.starts_with("under-link: statement s-under"))
        );
        assert_eq!(result.terms[0].term, "T");
        assert_eq!(result.terms[0].uses, 14);
    }

    #[test]
    fn links_the_used_sense_rule_counts_are_never_over_links() {
        // Both senses reached (not stated directly): both are used under the
        // checker's rule (#2362), so no link is proposed for removal.
        let (_root, corpus, allowlist, facts) = fixture("reached");
        let result = triage(&corpus, &allowlist, &facts);
        let p = proposal(&result, "arg-reached");
        assert!(!["f", "m"].contains(&p.class), "{p:?}");
        assert!(
            !p.evidence.iter().any(|e| e.starts_with("over-link")),
            "{:?}",
            p.evidence
        );
        // An untagged Prop binder keeps every link used too.
        let (_root, corpus, allowlist, mut facts) = fixture("binder");
        facts
            .index
            .record_reach
            .get_mut("TruthCore.Fix.over")
            .unwrap()
            .binders
            .insert("P".into());
        let result = triage(&corpus, &allowlist, &facts);
        assert_ne!(proposal(&result, "arg-over").class, "f");
        // Without data in the index, every link is a use.
        let (_root, corpus, allowlist, mut facts) = fixture("nodata");
        facts.index.record_reach.remove("TruthCore.Fix.over");
        let result = triage(&corpus, &allowlist, &facts);
        assert_ne!(proposal(&result, "arg-over").class, "f");
    }

    #[test]
    fn a_sense_outside_the_exports_coverage_is_unknown() {
        let (_root, corpus, allowlist, facts) = fixture("coverage");
        let result = triage(&corpus, &allowlist, &facts);
        let p = proposal(&result, "arg-uncovered");
        assert_ne!(p.class, "f");
        assert!(
            !p.evidence.iter().any(|e| e.starts_with("over-link")),
            "{:?}",
            p.evidence
        );
    }

    #[test]
    fn mixed_definitions_and_unverified_over_links() {
        let (_root, corpus, allowlist, facts) = fixture("mixed");
        let result = triage(&corpus, &allowlist, &facts);
        // def-m2 also names `Commissioning.Gave`, which the type reaches.
        let mixed = proposal(&result, "arg-mixed");
        assert_eq!(
            (mixed.shown_class(), mixed.kind),
            ("m".into(), "mixed_definition")
        );
        assert!(
            mixed
                .evidence
                .iter()
                .any(|e| e.contains("Commissioning.Gave"))
        );
        assert_eq!(mixed.mixed_definitions, vec!["def-m2"]);
        // The same definition, its vocabulary not reached: a verified over-link.
        let clear = proposal(&result, "arg-mixed-clear");
        assert_eq!((clear.shown_class(), clear.kind), ("f".into(), "statement"));
        // An argument-level link whose definition names vocabulary, with no
        // inventory of what the statements reach: unverified.
        let unverified = proposal(&result, "arg-unverified");
        assert_eq!(unverified.shown_class(), "f?");
        assert_eq!(result.mixed_definitions, 1);
        assert_eq!(result.mixed_definitions_corpus, 1);
        assert!(result.summary_text(10).contains("mixed definitions"));
    }

    #[test]
    fn definition_vocabulary_names() {
        let definition = json!({"term": "commission event (`Commissioning.Gave`)",
            "definition": "Power.Governing and NecessaryAt; see ST I q.13 a.8 and GOD_4",
            "lean_declaration": "TruthCore.X.NecessaryAt"});
        let names = definition_vocabulary(
            definition.as_object().unwrap(),
            Some("TruthCore.X.NecessaryAt"),
        );
        let expected: BTreeSet<String> = ["Commissioning.Gave", "Power.Governing"]
            .map(String::from)
            .into();
        assert_eq!(names, expected);
        assert!(names_constant(
            "Commissioning.Gave",
            "TruthCore.Case.Commissioning.Gave"
        ));
        assert!(names_constant(
            "Commissioning",
            "TruthCore.Case.Commissioning.Gave"
        ));
        assert!(!names_constant("Gave", "TruthCore.Case.Gaveling"));
    }

    #[test]
    fn definitional_and_logical_statements_are_never_bridges() {
        let (_root, corpus, allowlist, facts) = fixture("forbidden");
        let result = triage(&corpus, &allowlist, &facts);
        for argument in ["arg-rfl", "arg-lem"] {
            let p = proposal(&result, argument);
            assert!(p.bridges.is_empty(), "{argument}");
            assert_ne!(p.class, "c", "{argument}");
            assert_eq!(p.excluded_bridges.len(), 1, "{argument}");
        }
        assert!(
            proposal(&result, "arg-rfl").excluded_bridges[0]
                .reason
                .contains("TruthCore.Fix.rflBridgeHolds")
        );
        assert!(
            proposal(&result, "arg-lem").excluded_bridges[0]
                .reason
                .contains("logical premise")
        );
    }

    #[test]
    fn deterministic_and_filterable() {
        let (_root, corpus, allowlist, facts) = fixture("deterministic");
        let first = serde_json::to_string(&triage(&corpus, &allowlist, &facts)).unwrap();
        let second = serde_json::to_string(&triage(&corpus, &allowlist, &facts)).unwrap();
        assert_eq!(first, second);
        let only = triage(&corpus, &allowlist, &facts).filtered(Some("C"), None);
        assert_eq!(only.entries.len(), 1);
        assert_eq!(only.totals.get("b"), Some(&1));
        let one = triage(&corpus, &allowlist, &facts).filtered(None, Some("arg-joint"));
        assert_eq!(one.entries.len(), 1);
        assert!(one.entries_text().contains("[e/joint low] arg-joint"));
    }
}
