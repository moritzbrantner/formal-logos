//! The lexicon (#1652): every word of corpus prose traced to an entry of
//! `corpus/lexicon/`, and every use of a multi-sense technical word in a
//! record that links one of its senses.
//!
//! An entry classifies one lemma as `technical` (definition and
//! disambiguation records), `ordinary` (an authored gloss), `function` (the
//! reviewed closed-class list) or `name`. A gloss explains how the corpus uses
//! a word; it is not evidence, and lexicon status never affects proof or
//! frontier closure. The legacy backlog lives in the shrink-only allowlist
//! `corpus/lexicon-allowlist.json`; a new or changed prose field must be fully
//! traced. See `docs/lexicon.md`.

pub mod bootstrap;
pub mod tokenize;

use crate::{Corpus, identity};
use serde_json::{Map, Value, json};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fs,
    path::Path,
};
use tokenize::{Token, candidates, key};

pub const DIRECTORY: &str = "corpus/lexicon";
pub const ALLOWLIST: &str = "corpus/lexicon-allowlist.json";
pub const CONFIG: &str = "corpus/lexicon-config.json";

/// The enforcement switch (owner decision on #1652, "warn now, strict
/// later"): while `strict` is false, untraced words and unlinked senses in
/// new or changed prose fields are warnings; once token coverage reaches
/// `strict_token_coverage`, the owner's plan is to set `strict` and make
/// them errors. `strict_scope` says what strict enforces: [`Scope::All`]
/// makes every finding outside the allowlist a `truth check` error;
/// [`Scope::Changed`] makes it an error only in a prose field new or changed
/// since a base revision (`truth lexicon check --base REV`, the PR gate),
/// and `truth check` keeps warning about the rest. Schema errors and the
/// shrink-only allowlist are enforced either way. Without the file: warn
/// mode at the default threshold.
#[derive(Clone, Debug, PartialEq)]
pub struct Config {
    pub strict: bool,
    pub strict_token_coverage: f64,
    pub scope: Scope,
}

/// What `strict` enforces (`strict_scope` in the config).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Scope {
    /// Every non-allowlisted field with a finding fails `truth check`.
    #[default]
    All,
    /// Only fields new or changed since the base fail, in
    /// `truth lexicon check --base REV`; `truth check` warns.
    Changed,
}

impl Scope {
    pub fn name(self) -> &'static str {
        match self {
            Scope::All => "all",
            Scope::Changed => "changed",
        }
    }
}

pub const DEFAULT_THRESHOLD: f64 = 0.95;

impl Default for Config {
    fn default() -> Self {
        Self {
            strict: false,
            strict_token_coverage: DEFAULT_THRESHOLD,
            scope: Scope::All,
        }
    }
}

impl Config {
    /// Whether `truth check` fails on findings outside the allowlist.
    pub fn strict_everywhere(&self) -> bool {
        self.strict && self.scope == Scope::All
    }
}

pub fn read_config(root: &Path) -> Result<Config, String> {
    let source = match fs::read_to_string(root.join(CONFIG)) {
        Ok(source) => source,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(Config::default()),
        Err(error) => return Err(format!("{CONFIG}: {error}")),
    };
    let value: Obj = serde_json::from_str(&source)
        .map_err(|error| format!("{CONFIG}: invalid JSON object: {error}"))?;
    if let Some(field) = value.keys().find(|field| {
        ![
            "schema_version",
            "strict",
            "strict_token_coverage",
            "strict_scope",
            "note",
        ]
        .contains(&field.as_str())
    }) {
        return Err(format!("{CONFIG}: unknown field {field}"));
    }
    let strict = value
        .get("strict")
        .and_then(Value::as_bool)
        .ok_or_else(|| format!("{CONFIG}: strict must be true or false"))?;
    let threshold = value
        .get("strict_token_coverage")
        .and_then(Value::as_f64)
        .filter(|x| *x > 0.0 && *x <= 1.0)
        .ok_or_else(|| format!("{CONFIG}: strict_token_coverage must be a number in (0, 1]"))?;
    let scope = match value.get("strict_scope") {
        None => Scope::All,
        Some(scope) => match scope.as_str() {
            Some("all") => Scope::All,
            Some("changed") => Scope::Changed,
            _ => {
                return Err(format!(
                    "{CONFIG}: strict_scope must be \"all\" or \"changed\""
                ));
            }
        },
    };
    Ok(Config {
        strict,
        strict_token_coverage: threshold,
        scope,
    })
}

/// (traced tokens, tokens) over every scanned field.
pub fn token_counts(scans: &[FieldScan]) -> (usize, usize) {
    let mut traced = 0;
    let mut total = 0;
    for scan in scans {
        for (_, trace) in &scan.occurrences {
            total += 1;
            traced += usize::from(*trace != Trace::Untraced);
        }
    }
    (traced, total)
}

/// Token coverage as a fraction (1.0 when there is no prose).
pub fn ratio(traced: usize, total: usize) -> f64 {
    if total == 0 {
        1.0
    } else {
        traced as f64 / total as f64
    }
}

/// The prose fields the check scans, per record kind (#1652).
pub const SCANNED: &[(&str, &[&str])] = &[
    ("statements", &["paraphrase"]),
    ("claims", &["interpretation", "attribution"]),
    ("inferences", &["meaning"]),
    ("arguments", &["meaning"]),
    ("results", &["description"]),
    ("definitions", &["definition", "note"]),
    ("disambiguations", &["resolution"]),
    ("attempts", &["summary", "blocker"]),
];

/// Kinds whose records can link senses (`definition_ids`,
/// `disambiguation_ids`), so the multi-sense rule applies to their prose.
/// Attempts have no such links and are only checked for untraced words.
const LINKING_KINDS: &[&str] = &[
    "statements",
    "claims",
    "inferences",
    "arguments",
    "results",
    "definitions",
    "disambiguations",
];

pub const CLASSES: &[&str] = &["technical", "ordinary", "function", "name"];
pub const CATEGORIES: &[&str] = &[
    "article",
    "determiner",
    "quantifier",
    "pronoun",
    "preposition",
    "conjunction",
    "auxiliary",
    "particle",
    "numeral",
];
const FIELDS: &[&str] = &[
    "id",
    "label",
    "lemma",
    "class",
    "forms",
    "category",
    "definition_ids",
    "disambiguation_ids",
    "gloss",
    "technical_separation",
    "source_ids",
    "note",
];

type Obj = Map<String, Value>;

/// One lexicon entry.
#[derive(Clone, Debug)]
pub struct Entry {
    pub id: String,
    pub label: String,
    pub lemma: String,
    pub class: String,
    pub forms: Vec<String>,
    pub definition_ids: Vec<String>,
    pub disambiguation_ids: Vec<String>,
    pub path: String,
    pub fields: Obj,
    /// The definitions and disambiguations whose link counts as linking one
    /// of this word's senses: its definitions, its disambiguations and their
    /// sense definitions.
    pub senses: HashSet<String>,
}

impl Entry {
    /// A technical entry with more than one sense: several definitions or a
    /// disambiguation.
    pub fn multi_sense(&self) -> bool {
        self.class == "technical"
            && (self.definition_ids.len() > 1 || !self.disambiguation_ids.is_empty())
    }
}

/// The disambiguations and sense tags of the corpus.
pub struct Senses {
    /// Disambiguation id -> its sense definition ids.
    pub definitions: HashMap<String, Vec<String>>,
    /// Sense label (`PRIOR_1`) or term label (`PRIOR`) -> disambiguation ids.
    pub tags: HashMap<String, Vec<String>>,
    /// A tag that is the leading `TAG:` of exactly one definition's label
    /// (`HAS_INTELLECT_1: …`) and no registered sense or term label -> that
    /// definition. The definition names itself so; nothing is guessed from
    /// the tag's head word.
    pub definition_tags: HashMap<String, String>,
}

impl Senses {
    pub fn new(corpus: &Corpus) -> Self {
        let mut definitions = HashMap::new();
        let mut tags: HashMap<String, Vec<String>> = HashMap::new();
        for record in corpus.records("disambiguations") {
            let id = text(record, "id").to_owned();
            definitions.insert(id.clone(), strings(record, "sense_definition_ids"));
            let mut labels: Vec<String> = record
                .get("senses")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .filter_map(|sense| sense.get("label").and_then(Value::as_str))
                .map(str::to_owned)
                .collect();
            if let Some(term) = record.get("term_label").and_then(Value::as_str) {
                labels.push(term.to_owned());
            }
            for label in labels {
                let ids = tags.entry(label).or_default();
                if !ids.contains(&id) {
                    ids.push(id.clone());
                }
            }
        }
        let mut labelled: HashMap<String, Vec<String>> = HashMap::new();
        for record in corpus.records("definitions") {
            if let Some((head, _)) = text(record, "label").split_once(':')
                && let [Token::Tag(tag)] = tokenize::tokenize(head).as_slice()
                && tag == head
            {
                labelled
                    .entry(tag.clone())
                    .or_default()
                    .push(text(record, "id").to_owned());
            }
        }
        let definition_tags = labelled
            .into_iter()
            .filter(|(tag, ids)| ids.len() == 1 && !tags.contains_key(tag))
            .map(|(tag, mut ids)| (tag, ids.remove(0)))
            .collect();
        Self {
            definitions,
            tags,
            definition_tags,
        }
    }

    /// The definitions and disambiguations a sense tag links.
    pub fn tag_links(&self, tag: &str) -> Vec<String> {
        match self.tags.get(tag) {
            Some(ids) => ids.clone(),
            None => self.definition_tags.get(tag).cloned().into_iter().collect(),
        }
    }
}

/// The loaded lexicon with its lookup indexes.
pub struct Lexicon {
    pub entries: Vec<Entry>,
    /// Lowercase single word (lemma or explicit form) -> entries.
    words: HashMap<String, Vec<usize>>,
    /// First word of a multi-word lemma -> (its words, entry), longest first.
    phrases: HashMap<String, Vec<(Vec<String>, usize)>>,
    /// Problems that are reported but do not fail the check.
    pub warnings: Vec<String>,
}

fn text<'a>(record: &'a Obj, field: &str) -> &'a str {
    record
        .get(field)
        .and_then(Value::as_str)
        .unwrap_or_default()
}

fn strings(record: &Obj, field: &str) -> Vec<String> {
    record
        .get(field)
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .map(str::to_owned)
        .collect()
}

fn string_list(record: &Obj, field: &str, path: &str) -> Result<Vec<String>, String> {
    let Some(value) = record.get(field) else {
        return Ok(Vec::new());
    };
    let items = value
        .as_array()
        .filter(|items| {
            items
                .iter()
                .all(|item| item.as_str().is_some_and(|s| !s.is_empty()))
        })
        .ok_or_else(|| format!("{path}: {field} must be a list of non-empty strings"))?;
    let items: Vec<String> = items
        .iter()
        .filter_map(Value::as_str)
        .map(str::to_owned)
        .collect();
    if items.iter().collect::<HashSet<_>>().len() != items.len() {
        return Err(format!("{path}: {field} must not repeat an item"));
    }
    Ok(items)
}

fn nonempty(record: &Obj, field: &str, path: &str) -> Result<String, String> {
    record
        .get(field)
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|value| !value.is_empty())
        .map(str::to_owned)
        .ok_or_else(|| format!("{path}: {field} must be a non-empty string"))
}

fn is_uuid4(text: &str) -> bool {
    let bytes = text.as_bytes();
    bytes.len() == 36
        && bytes.iter().enumerate().all(|(i, &b)| match i {
            8 | 13 | 18 | 23 => b == b'-',
            14 => b == b'4',
            19 => matches!(b, b'8' | b'9' | b'a' | b'b'),
            _ => b.is_ascii_digit() || (b'a'..=b'f').contains(&b),
        })
}

/// The lowercase words of a lemma.
pub fn lemma_words(lemma: &str) -> Vec<String> {
    key(lemma).split_whitespace().map(str::to_owned).collect()
}

impl Lexicon {
    /// Reads and validates `corpus/lexicon/`; `None` when the directory does
    /// not exist (the check is then off).
    pub fn load(root: &Path, corpus: &Corpus, senses: &Senses) -> Result<Option<Self>, String> {
        let directory = root.join(DIRECTORY);
        let listing = match fs::read_dir(&directory) {
            Ok(listing) => listing,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(format!("{DIRECTORY}: {error}")),
        };
        let mut paths: Vec<_> = listing
            .filter_map(Result::ok)
            .map(|entry| entry.path())
            .filter(|path| path.extension().is_some_and(|ext| ext == "json"))
            .collect();
        paths.sort();
        let mut records = Vec::new();
        for path in paths {
            let name = path
                .file_name()
                .and_then(|n| n.to_str())
                .unwrap_or_default()
                .to_owned();
            let shown = format!("{DIRECTORY}/{name}");
            let bytes = fs::read(&path).map_err(|error| format!("{shown}: {error}"))?;
            let fields: Obj = serde_json::from_slice(&bytes)
                .map_err(|error| format!("{shown}: invalid JSON object: {error}"))?;
            records.push((shown, name, fields));
        }
        Self::from_records(records, corpus, senses).map(Some)
    }

    /// Validates entries given as (shown path, file name, fields).
    pub fn from_records(
        records: Vec<(String, String, Obj)>,
        corpus: &Corpus,
        senses: &Senses,
    ) -> Result<Self, String> {
        let definitions: HashSet<&str> = corpus
            .records("definitions")
            .into_iter()
            .map(|record| text(record, "id"))
            .collect();
        let sources: HashSet<&str> = corpus
            .records("sources")
            .into_iter()
            .map(|record| text(record, "id"))
            .collect();
        let mut entries: Vec<Entry> = Vec::new();
        let mut labels: HashMap<String, String> = HashMap::new();
        let mut ids: HashSet<String> = HashSet::new();
        let mut lemmas: HashMap<(String, String), String> = HashMap::new();
        for (path, name, fields) in records {
            if let Some(field) = fields
                .keys()
                .find(|field| !FIELDS.contains(&field.as_str()))
            {
                return Err(format!("{path}: unknown lexicon field {field}"));
            }
            let id = nonempty(&fields, "id", &path)?;
            if !is_uuid4(&id) {
                return Err(format!(
                    "{path}: id must be a lowercase uuid4 (python3 scripts/new_id.py)"
                ));
            }
            if name != format!("{id}.json") {
                return Err(format!("{path}: file name must be <id>.json"));
            }
            if !ids.insert(id.clone()) {
                return Err(format!("{path}: duplicate lexicon id {id}"));
            }
            let label = nonempty(&fields, "label", &path)?;
            if label.chars().count() > 100 {
                return Err(format!("{path}: label must be at most 100 characters"));
            }
            if let Some(idlike) = identity::idlike_text(&label).first() {
                return Err(format!("{path}: label contains id-like text {idlike}"));
            }
            if let Some(first) = labels.insert(label.clone(), path.clone()) {
                return Err(format!("{path}: label {label:?} is also used by {first}"));
            }
            let class = nonempty(&fields, "class", &path)?;
            if !CLASSES.contains(&class.as_str()) {
                return Err(format!(
                    "{path}: class must be one of {}",
                    CLASSES.join(", ")
                ));
            }
            let lemma = nonempty(&fields, "lemma", &path)?;
            let normal = lemma_words(&lemma).join(" ");
            if lemma != normal
                && (class != "name"
                    || lemma.split_whitespace().collect::<Vec<_>>().join(" ") != lemma)
            {
                return Err(format!(
                    "{path}: lemma must be lowercase words separated by single spaces (a name keeps its case)"
                ));
            }
            if let Some(first) = lemmas.insert((class.clone(), normal.clone()), path.clone()) {
                return Err(format!(
                    "{path}: {class} lemma {lemma:?} is also an entry in {first}"
                ));
            }
            let forms = string_list(&fields, "forms", &path)?;
            for form in &forms {
                if *form != key(form) || form.split_whitespace().count() != 1 || *form == normal {
                    return Err(format!(
                        "{path}: form {form:?} must be one lowercase word other than the lemma"
                    ));
                }
            }
            let definition_ids = string_list(&fields, "definition_ids", &path)?;
            let disambiguation_ids = string_list(&fields, "disambiguation_ids", &path)?;
            let allowed: &[&str] = match class.as_str() {
                "technical" => &["definition_ids", "disambiguation_ids"],
                "ordinary" => &["gloss", "technical_separation"],
                "function" => &["category", "technical_separation"],
                _ => &["gloss", "source_ids"],
            };
            for field in [
                "category",
                "definition_ids",
                "disambiguation_ids",
                "gloss",
                "technical_separation",
                "source_ids",
            ] {
                if fields.contains_key(field) && !allowed.contains(&field) {
                    return Err(format!("{path}: a {class} entry has no {field}"));
                }
            }
            let mut sense_set: HashSet<String> = HashSet::new();
            match class.as_str() {
                "technical" => {
                    if definition_ids.is_empty() {
                        return Err(format!("{path}: a technical entry needs definition_ids"));
                    }
                    for id in &definition_ids {
                        if !definitions.contains(id.as_str()) {
                            return Err(format!("{path}: unknown definition id {id}"));
                        }
                    }
                    for id in &disambiguation_ids {
                        let Some(sense_ids) = senses.definitions.get(id) else {
                            return Err(format!("{path}: unknown disambiguation id {id}"));
                        };
                        if !sense_ids.iter().any(|sense| definition_ids.contains(sense)) {
                            return Err(format!(
                                "{path}: disambiguation {id} has none of the entry's definition_ids as a sense"
                            ));
                        }
                        sense_set.extend(sense_ids.iter().cloned());
                    }
                    sense_set.extend(definition_ids.iter().cloned());
                    sense_set.extend(disambiguation_ids.iter().cloned());
                }
                "ordinary" => {
                    nonempty(&fields, "gloss", &path)?;
                }
                "function" => {
                    let category = nonempty(&fields, "category", &path)?;
                    if !CATEGORIES.contains(&category.as_str()) {
                        return Err(format!(
                            "{path}: category must be one of {}",
                            CATEGORIES.join(", ")
                        ));
                    }
                }
                _ => {
                    nonempty(&fields, "gloss", &path)?;
                    for id in string_list(&fields, "source_ids", &path)? {
                        if !sources.contains(id.as_str()) {
                            return Err(format!("{path}: unknown source id {id}"));
                        }
                    }
                }
            }
            if fields.contains_key("technical_separation") {
                nonempty(&fields, "technical_separation", &path)?;
            }
            if fields.contains_key("note") {
                nonempty(&fields, "note", &path)?;
            }
            entries.push(Entry {
                id,
                label,
                lemma: normal,
                class,
                forms,
                definition_ids,
                disambiguation_ids,
                path,
                fields,
                senses: sense_set,
            });
        }
        // An ordinary or function entry for a word that also has a technical
        // entry records how its use differs (`technical_separation`).
        let technical: HashSet<&str> = entries
            .iter()
            .filter(|entry| entry.class == "technical")
            .map(|entry| entry.lemma.as_str())
            .collect();
        for entry in &entries {
            if !matches!(entry.class.as_str(), "ordinary" | "function") {
                continue;
            }
            let has = entry.fields.contains_key("technical_separation");
            let needs = technical.contains(entry.lemma.as_str());
            if needs && !has {
                return Err(format!(
                    "{}: '{}' also has a technical entry; state technical_separation",
                    entry.path, entry.lemma
                ));
            }
            if has && !needs {
                return Err(format!(
                    "{}: technical_separation given but '{}' has no technical entry",
                    entry.path, entry.lemma
                ));
            }
        }
        let mut warnings = Vec::new();
        for entry in entries.iter().filter(|entry| entry.class == "technical") {
            let covered: HashSet<&String> = entry
                .disambiguation_ids
                .iter()
                .flat_map(|id| senses.definitions[id].iter())
                .collect();
            let uncovered = entry
                .definition_ids
                .iter()
                .filter(|id| !covered.contains(id))
                .count();
            if entry.definition_ids.len() > 1 && uncovered > 0 {
                warnings.push(format!(
                    "technical entry '{}' has {uncovered} of {} definitions that no listed disambiguation covers",
                    entry.lemma,
                    entry.definition_ids.len()
                ));
            }
        }
        let mut words: HashMap<String, Vec<usize>> = HashMap::new();
        let mut phrases: HashMap<String, Vec<(Vec<String>, usize)>> = HashMap::new();
        for (index, entry) in entries.iter().enumerate() {
            let lemma = lemma_words(&entry.lemma);
            let single = (lemma.len() == 1).then(|| &lemma[0]);
            if lemma.len() > 1 {
                phrases
                    .entry(lemma[0].clone())
                    .or_default()
                    .push((lemma.clone(), index));
            }
            // Explicit forms are single words, also for a multi-word lemma
            // (`per-se` for `per se`).
            for word in single.into_iter().chain(entry.forms.iter()) {
                let list = words.entry(word.clone()).or_default();
                if !list.contains(&index) {
                    list.push(index);
                }
            }
        }
        for list in phrases.values_mut() {
            list.sort_by(|a, b| b.0.len().cmp(&a.0.len()).then_with(|| a.0.cmp(&b.0)));
        }
        Ok(Self {
            entries,
            words,
            phrases,
            warnings,
        })
    }

    /// The entries a single lowercase word resolves to: an exact lemma or
    /// explicit form first, then the first lemmatizer candidate the lexicon
    /// has. Returns the matched lemma key.
    pub fn resolve_word(&self, word: &str) -> Option<(String, Vec<usize>)> {
        if let Some(found) = self.words.get(word) {
            return Some((word.to_owned(), found.clone()));
        }
        candidates(word).into_iter().find_map(|candidate| {
            self.words
                .get(&candidate)
                .map(|found| (candidate, found.clone()))
        })
    }

    /// A word, or a hyphenated compound all of whose parts resolve.
    /// Returns (token, entries) per traced word: the word itself, or each
    /// part of a hyphenated compound, so that each part's readings are
    /// checked on their own.
    fn resolve_token(&self, word: &str) -> Option<Vec<(String, Vec<usize>)>> {
        if let Some((_, found)) = self.resolve_word(word) {
            return Some(vec![(word.to_owned(), found)]);
        }
        if !word.contains('-') {
            return None;
        }
        let mut parts = Vec::new();
        let variable = |part: &str| {
            let mut chars = part.chars();
            matches!((chars.next(), chars.next()), (Some(c), None) if c.is_alphabetic() && !matches!(c, 'a' | 'A' | 'I'))
        };
        for part in word.split('-').filter(|part| !part.is_empty()) {
            // A single-letter part is a variable (D-directed, R-dep), skipped
            // as a standalone single letter is.
            if variable(part) {
                continue;
            }
            parts.push((part.to_owned(), self.resolve_word(part)?.1));
        }
        (!parts.is_empty()).then_some(parts)
    }

    /// The longest multi-word lemma starting at `words[i]`, as (length, every
    /// entry with that lemma), so an ordinary sibling of a technical phrase is
    /// kept as an alternative reading.
    fn phrase_at(&self, words: &[(String, bool)], i: usize) -> Option<(usize, Vec<usize>)> {
        let list = self.phrases.get(&words[i].0)?;
        let matches = |phrase: &Vec<String>| {
            let n = phrase.len();
            if i + n > words.len() || !(1..n).all(|k| words[i + k].1) {
                return false;
            }
            let inner = (1..n - 1).all(|k| words[i + k].0 == phrase[k]);
            let last = &words[i + n - 1].0;
            inner && (*last == phrase[n - 1] || candidates(last).contains(&phrase[n - 1]))
        };
        let (best, _) = list.iter().find(|(phrase, _)| matches(phrase))?;
        let found = list
            .iter()
            .filter(|(phrase, _)| phrase == best)
            .map(|(_, index)| *index)
            .collect();
        Some((best.len(), found))
    }
}

/// How one token was traced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Trace {
    /// Lexicon entries (indexes into [`Lexicon::entries`]).
    Entries(Vec<usize>),
    /// A sense or term tag, traced to these disambiguations.
    Tag(Vec<String>),
    /// A tag that is the leading `TAG:` of one definition's label, traced to
    /// that definition ([`Senses::definition_tags`]).
    DefinitionTag(String),
    /// No entry.
    Untraced,
}

/// One scanned prose field.
#[derive(Debug)]
pub struct FieldScan {
    pub kind: &'static str,
    pub id: String,
    pub path: String,
    pub field: &'static str,
    pub hash: String,
    /// (lowercase token, trace) in order.
    pub occurrences: Vec<(String, Trace)>,
    /// Untraced tokens (lowercase; a tag as written).
    pub untraced: BTreeSet<String>,
    /// Lemmas of multi-sense technical words whose senses the record links
    /// none of, neither itself nor through a parent ([`parents`]).
    pub unlinked: BTreeSet<String>,
    /// Lemmas of multi-sense technical words that pass only through links
    /// inherited from a parent -> `sense label [id8] (from …)` per such link,
    /// for review: the parent's sense may not be the one this prose uses.
    pub inherited: BTreeMap<String, BTreeSet<String>>,
}

impl FieldScan {
    pub fn key(&self) -> String {
        format!("{}/{}/{}", self.kind, self.id, self.field)
    }
}

/// `fnv1a64:` hash of a field's text: the allowlist's change detector.
pub fn hash(text: &str) -> String {
    let mut value: u64 = 0xcbf29ce484222325;
    for byte in text.bytes() {
        value ^= u64::from(byte);
        value = value.wrapping_mul(0x100000001b3);
    }
    format!("fnv1a64:{value:016x}")
}

/// Traces one text: every token's entries, tag or failure.
pub fn trace_text(lexicon: &Lexicon, senses: &Senses, text: &str) -> Vec<(String, Trace)> {
    let tokens = tokenize::tokenize(text);
    let mut out = Vec::new();
    let mut words: Vec<(String, bool)> = Vec::new();
    let flush = |words: &mut Vec<(String, bool)>, out: &mut Vec<(String, Trace)>| {
        let mut i = 0;
        while i < words.len() {
            if let Some((n, found)) = lexicon.phrase_at(words, i) {
                for (word, _) in &words[i..i + n] {
                    out.push((word.clone(), Trace::Entries(found.clone())));
                }
                i += n;
                continue;
            }
            let word = &words[i].0;
            match lexicon.resolve_token(word) {
                Some(parts) => {
                    for (part, found) in parts {
                        out.push((part, Trace::Entries(found)));
                    }
                }
                None => out.push((word.clone(), Trace::Untraced)),
            }
            i += 1;
        }
        words.clear();
    };
    for token in tokens {
        match token {
            Token::Word { text, joined } => {
                if !joined {
                    flush(&mut words, &mut out);
                }
                words.push((key(&text), joined));
            }
            Token::Tag(tag) => {
                flush(&mut words, &mut out);
                let trace = match (senses.tags.get(&tag), senses.definition_tags.get(&tag)) {
                    (Some(ids), _) => Trace::Tag(ids.clone()),
                    (None, Some(id)) => Trace::DefinitionTag(id.clone()),
                    (None, None) => Trace::Untraced,
                };
                out.push((tag, trace));
            }
        }
    }
    flush(&mut words, &mut out);
    out
}

/// The sense links available to a record's prose for the multi-sense rule.
#[derive(Debug, Default)]
struct Links {
    /// The record's own: its `definition_ids`/`disambiguation_ids`, a
    /// definition or disambiguation itself (with a disambiguation's senses),
    /// and the disambiguations of sense tags in its label or scanned prose.
    own: HashSet<String>,
    /// Inherited from the records whose content its prose describes, link id
    /// -> where from (`conclusion statement 1a2b3c4d`). Only the parents' own
    /// `definition_ids`/`disambiguation_ids` are inherited, never what the
    /// parents inherit themselves.
    inherited: BTreeMap<String, BTreeSet<String>>,
}

/// The records a record's prose inherits sense links from (#1652): a claim
/// reads its statement; an argument relates its premise, commitment and
/// conclusion statements; an inference its input, assumption, discharged
/// and output statements; a result verifies its argument (and so describes
/// that argument's statements). A parent's link says which sense the parent
/// uses; it is made available, not asserted of the child's prose, so the gate
/// lists every use that passes only through an inherited link for review.
fn parents<'a>(corpus: &'a Corpus, kind: &str, record: &'a Obj) -> Vec<(String, &'a Obj)> {
    let statements = |record: &'a Obj, fields: &[(&str, &str)]| -> Vec<(String, &'a Obj)> {
        let mut out = Vec::new();
        for (field, role) in fields {
            let ids = match record.get(*field) {
                Some(Value::String(id)) => vec![id.clone()],
                _ => strings(record, field),
            };
            for id in ids {
                if let Some(statement) = corpus.get("statements", &id) {
                    out.push((
                        format!("{role} statement {}", short(&id)),
                        &statement.fields,
                    ));
                }
            }
        }
        out
    };
    const ARGUMENT: &[(&str, &str)] = &[
        ("conclusion_statement_id", "conclusion"),
        ("premise_statement_ids", "premise"),
        ("commitment_statement_ids", "commitment"),
    ];
    match kind {
        "claims" => statements(record, &[("statement_id", "read")]),
        "arguments" => statements(record, ARGUMENT),
        "inferences" => statements(
            record,
            &[
                ("output_statement_id", "output"),
                ("input_statement_ids", "input"),
                ("assumption_statement_ids", "assumption"),
                ("discharged_statement_ids", "discharged"),
            ],
        ),
        "results" => {
            let id = text(record, "argument_id");
            let Some(argument) = corpus.get("arguments", id) else {
                return Vec::new();
            };
            let mut out = vec![(format!("argument {}", short(id)), &argument.fields)];
            out.extend(
                statements(&argument.fields, ARGUMENT)
                    .into_iter()
                    .map(|(from, fields)| (format!("argument's {from}"), fields)),
            );
            out
        }
        _ => Vec::new(),
    }
}

fn short(id: &str) -> &str {
    &id[..8.min(id.len())]
}

fn record_links(
    corpus: &Corpus,
    senses: &Senses,
    kind: &str,
    record: &Obj,
    fields: &[&str],
) -> Links {
    let mut links = Links::default();
    links.own.extend(strings(record, "definition_ids"));
    links.own.extend(strings(record, "disambiguation_ids"));
    let id = text(record, "id").to_owned();
    match kind {
        "definitions" => {
            links.own.insert(id);
        }
        "disambiguations" => {
            links.own.extend(strings(record, "sense_definition_ids"));
            links.own.insert(id);
        }
        _ => {}
    }
    let prose = std::iter::once("label").chain(fields.iter().copied());
    for field in prose {
        for token in tokenize::tokenize(text(record, field)) {
            if let Token::Tag(tag) = token {
                links.own.extend(senses.tag_links(&tag));
            }
        }
    }
    for (from, parent) in parents(corpus, kind, record) {
        for link in strings(parent, "definition_ids")
            .into_iter()
            .chain(strings(parent, "disambiguation_ids"))
        {
            links
                .inherited
                .entry(link)
                .or_default()
                .insert(from.clone());
        }
    }
    links
}

/// `label [id8]` of a definition or disambiguation, for review lines.
fn link_label(corpus: &Corpus, id: &str) -> String {
    let label = ["definitions", "disambiguations"]
        .iter()
        .find_map(|kind| corpus.get(kind, id))
        .map(|record| text(&record.fields, "label").to_owned())
        .unwrap_or_default();
    format!("{label} [{}]", short(id))
}

/// Scans every prose field of [`SCANNED`].
pub fn scan(corpus: &Corpus, senses: &Senses, lexicon: &Lexicon) -> Vec<FieldScan> {
    scan_fields(corpus, senses, lexicon, None, None)
}

/// [`scan`] restricted to the field keys in `only` (all when `None`), with
/// `swap` = (entry index, entry) read in place of that lexicon entry by
/// rule 2: what the findings would be under another sense list.
fn scan_fields(
    corpus: &Corpus,
    senses: &Senses,
    lexicon: &Lexicon,
    only: Option<&BTreeSet<String>>,
    swap: Option<(usize, &Entry)>,
) -> Vec<FieldScan> {
    let entry_at = |i: usize| match swap {
        Some((j, entry)) if j == i => entry,
        _ => &lexicon.entries[i],
    };
    let mut scans = Vec::new();
    for (kind, fields) in SCANNED {
        for record in corpus.entries(kind) {
            let mut links: Option<Links> = None;
            for field in *fields {
                let Some(prose) = record.fields.get(*field).and_then(Value::as_str) else {
                    continue;
                };
                if let Some(only) = only
                    && !only.contains(&format!("{kind}/{}/{field}", text(&record.fields, "id")))
                {
                    continue;
                }
                let occurrences = trace_text(lexicon, senses, prose);
                let mut untraced = BTreeSet::new();
                let mut unlinked = BTreeSet::new();
                let mut inherited: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
                for (word, trace) in &occurrences {
                    match trace {
                        Trace::Untraced => {
                            untraced.insert(word.clone());
                        }
                        Trace::Entries(found) if LINKING_KINDS.contains(kind) => {
                            let all_technical =
                                found.iter().all(|&i| entry_at(i).class == "technical");
                            if !all_technical {
                                continue;
                            }
                            for &i in found {
                                let entry = entry_at(i);
                                if !entry.multi_sense() {
                                    continue;
                                }
                                let links = links.get_or_insert_with(|| {
                                    record_links(corpus, senses, kind, &record.fields, fields)
                                });
                                if !entry.senses.is_disjoint(&links.own)
                                    || unlinked.contains(&entry.lemma)
                                    || inherited.contains_key(&entry.lemma)
                                {
                                    continue;
                                }
                                let through: Vec<&String> = links
                                    .inherited
                                    .keys()
                                    .filter(|link| entry.senses.contains(*link))
                                    .collect();
                                if through.is_empty() {
                                    unlinked.insert(entry.lemma.clone());
                                } else {
                                    let notes = inherited.entry(entry.lemma.clone()).or_default();
                                    for link in through {
                                        let from: Vec<&str> = links.inherited[link]
                                            .iter()
                                            .map(String::as_str)
                                            .collect();
                                        notes.insert(format!(
                                            "{} (from {})",
                                            link_label(corpus, link),
                                            from.join(", ")
                                        ));
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                scans.push(FieldScan {
                    kind,
                    id: text(&record.fields, "id").to_owned(),
                    path: record.path.clone(),
                    field,
                    hash: hash(prose),
                    occurrences,
                    untraced,
                    unlinked,
                    inherited,
                });
            }
        }
    }
    scans
}

// ---------------------------------------------------------------------------
// The shrink-only allowlist.

/// The allowlist grandfathers whole fields (#1652 L1b): legacy prose field
/// key (`kind/id/field`) -> the `fnv1a64` hash of its text when it was
/// allowlisted. While the text is unchanged, every current finding in it
/// (untraced words, unlinked senses, whatever the current lexicon makes of
/// them) is legacy backlog; a new or changed field must be fully traced.
pub type Allowlist = BTreeMap<String, String>;

/// Reads the allowlist. Schema 2 maps a key to its hash; schema 1 (with
/// per-field word lists) is read for its hashes, so the ratchet can compare
/// against a base that still has it.
pub fn parse_allowlist(source: &str) -> Result<Allowlist, String> {
    let value: Value = serde_json::from_str(source)
        .map_err(|error| format!("{ALLOWLIST}: invalid JSON: {error}"))?;
    let fields = value
        .get("fields")
        .and_then(Value::as_object)
        .ok_or_else(|| format!("{ALLOWLIST}: must be an object with a fields object"))?;
    let mut allowlist = Allowlist::new();
    for (key, entry) in fields {
        let hash = match entry {
            Value::String(hash) => Some(hash.as_str()),
            Value::Object(entry) => entry.get("hash").and_then(Value::as_str),
            _ => None,
        }
        .filter(|hash| hash.starts_with("fnv1a64:"))
        .ok_or_else(|| format!("{ALLOWLIST}: {key} must map to an fnv1a64 hash"))?;
        allowlist.insert(key.clone(), hash.to_owned());
    }
    Ok(allowlist)
}

pub fn read_allowlist(root: &Path) -> Result<Option<Allowlist>, String> {
    match fs::read_to_string(root.join(ALLOWLIST)) {
        Ok(text) => parse_allowlist(&text).map(Some),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(format!("{ALLOWLIST}: {error}")),
    }
}

/// The allowlist file: one field per line, sorted, so diffs show removals.
pub fn render_allowlist(allowlist: &Allowlist) -> String {
    let mut out = String::from("{\n  \"schema_version\": 2,\n  \"fields\": {");
    let mut first = true;
    for (key, hash) in allowlist {
        out.push_str(if first { "\n    " } else { ",\n    " });
        first = false;
        out.push_str(&format!("{}: {}", json!(key), json!(hash)));
    }
    out.push_str(if first { "}\n}\n" } else { "\n  }\n}\n" });
    out
}

fn has_findings(scan: &FieldScan) -> bool {
    !scan.untraced.is_empty() || !scan.unlinked.is_empty()
}

/// Whether `allowlist` grandfathers this field: its key is listed with the
/// field's current hash.
pub fn grandfathered(allowlist: &Allowlist, scan: &FieldScan) -> bool {
    allowlist.get(&scan.key()) == Some(&scan.hash)
}

/// The allowlist the current scan needs: every field with a finding. With
/// `existing`, only its grandfathered fields that still have one:
/// regeneration only shrinks.
pub fn needed_allowlist(scans: &[FieldScan], existing: Option<&Allowlist>) -> Allowlist {
    scans
        .iter()
        .filter(|scan| has_findings(scan))
        .filter(|scan| existing.is_none_or(|existing| grandfathered(existing, scan)))
        .map(|scan| (scan.key(), scan.hash.clone()))
        .collect()
}

/// Entries of `head` that `base` does not grant: a new key or a changed
/// hash. The allowlist may only shrink, field by field.
pub fn ratchet(base: &Allowlist, head: &Allowlist) -> Vec<String> {
    head.iter()
        .filter_map(|(key, hash)| match base.get(key) {
            None => Some(format!("{key}: new allowlist entry")),
            Some(before) if before != hash => {
                Some(format!("{key}: allowlisted again after its prose changed"))
            }
            Some(_) => None,
        })
        .collect()
}

// ---------------------------------------------------------------------------
// The check.

/// The lexicon check's result on a passing corpus.
#[derive(Debug, Default)]
pub struct Report {
    pub entries: usize,
    pub fields: usize,
    pub backlog_fields: usize,
    pub backlog_untraced: usize,
    pub backlog_unlinked: usize,
    pub removable: usize,
    pub warnings: Vec<String>,
    /// Untraced words and unlinked senses in new or changed prose fields,
    /// one line per field and rule: warnings while not strict.
    pub new_violations: Vec<String>,
    pub strict: bool,
    pub scope: Scope,
    pub threshold: f64,
    pub tokens: usize,
    pub tokens_traced: usize,
}

impl Report {
    /// The one summary warning `truth check` prints.
    pub fn summary(&self) -> String {
        let mut text = format!(
            "lexicon: {} entries; {} untraced words and {} unlinked multi-sense words in {} of {} prose fields are allowlisted legacy backlog ({ALLOWLIST}; `truth lexicon untraced`)",
            self.entries,
            self.backlog_untraced,
            self.backlog_unlinked,
            self.backlog_fields,
            self.fields
        );
        if !self.new_violations.is_empty() {
            text.push_str(&format!(
                "; {} prose field problems outside the allowlist ({}, listed above)",
                self.new_violations.len(),
                if self.strict {
                    "warnings here; `truth lexicon check --base REV` fails them in fields new or changed since REV"
                } else {
                    "warnings during the backfill"
                }
            ));
        }
        let coverage = ratio(self.tokens_traced, self.tokens);
        text.push_str(&format!(
            "; token coverage {:.1}% of the {:.1}% strict threshold ({})",
            100.0 * coverage,
            100.0 * self.threshold,
            if self.strict && self.scope == Scope::All {
                "strict: new or changed fields must be fully traced"
            } else if self.strict {
                "strict on changed fields: a field new or changed since the base must be fully traced (`truth lexicon check --base`)"
            } else if coverage >= self.threshold {
                "threshold reached: set strict in corpus/lexicon-config.json"
            } else {
                "warn mode"
            }
        ));
        if self.removable > 0 {
            text.push_str(&format!(
                "; {} allowlist entries can shrink (`truth lexicon allowlist --write`)",
                self.removable
            ));
        }
        if !self.warnings.is_empty() {
            text.push_str(&format!(
                "; {} technical entries have definitions no listed disambiguation covers (`truth lexicon coverage`)",
                self.warnings.len()
            ));
        }
        text
    }
}

/// Everything the commands need: the corpus, its senses, the lexicon and
/// the scan.
pub struct Loaded {
    pub corpus: Corpus,
    pub senses: Senses,
    pub lexicon: Lexicon,
    pub scans: Vec<FieldScan>,
}

pub fn load(root: &Path) -> Result<Option<Loaded>, String> {
    let corpus =
        Corpus::load(root).map_err(|error| format!("{}: {}", error.path, error.message))?;
    let senses = Senses::new(&corpus);
    let Some(lexicon) = Lexicon::load(root, &corpus, &senses)? else {
        return Ok(None);
    };
    let scans = scan(&corpus, &senses, &lexicon);
    Ok(Some(Loaded {
        corpus,
        senses,
        lexicon,
        scans,
    }))
}

/// The findings of new or changed fields (not grandfathered by
/// `allowlist`), one line per field and rule.
pub fn violations(scans: &[FieldScan], allowlist: &Allowlist) -> Vec<String> {
    scans
        .iter()
        .filter(|scan| !grandfathered(allowlist, scan))
        .flat_map(finding_lines)
        .collect()
}

/// One line per rule a field breaks: its untraced words, its unlinked
/// multi-sense lemmas.
fn finding_lines(scan: &FieldScan) -> Vec<String> {
    let mut lines = Vec::new();
    let quoted = |items: &BTreeSet<String>| {
        items
            .iter()
            .map(|w| format!("'{w}'"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let (words, lemmas) = (scan.untraced.len(), scan.unlinked.len());
    if words > 0 {
        // A tag is kept as written (`POTENCY_2`); words are lowercase.
        let tags = scan
            .untraced
            .iter()
            .any(|word| word.contains('_') && !word.chars().any(char::is_lowercase));
        lines.push(format!(
            "{}: {}: {} untraced word{}: {} (add lexicon entries or forms; docs/lexicon.md){}",
            scan.path,
            scan.field,
            words,
            if words == 1 { "" } else { "s" },
            quoted(&scan.untraced),
            if tags {
                "; an unknown sense tag must be replaced by a registered one: a sense label or term_label of a disambiguation, or the leading TAG: of exactly one definition label (`truth lexicon show WORD` lists a word's senses); never guess a sense from the tag's head word"
            } else {
                ""
            }
        ));
    }
    if lemmas > 0 {
        lines.push(format!(
            "{}: {}: {} multi-sense technical word{} with none of {} senses linked: {} (definition_ids, disambiguation_ids or a sense tag such as PRIOR_1)",
            scan.path,
            scan.field,
            lemmas,
            if lemmas == 1 { "" } else { "s" },
            if lemmas == 1 { "its" } else { "their" },
            quoted(&scan.unlinked)
        ));
    }
    lines
}

// ---------------------------------------------------------------------------
// The diff-scoped gate.

/// Field key (`kind/id/field`) -> `fnv1a64` hash of its text, for every
/// scanned prose field of a corpus: what a base revision had.
pub fn field_hashes(corpus: &Corpus) -> BTreeMap<String, String> {
    let mut hashes = BTreeMap::new();
    for (kind, fields) in SCANNED {
        for record in corpus.entries(kind) {
            for field in *fields {
                if let Some(prose) = record.fields.get(*field).and_then(Value::as_str) {
                    hashes.insert(
                        format!("{kind}/{}/{field}", text(&record.fields, "id")),
                        hash(prose),
                    );
                }
            }
        }
    }
    hashes
}

/// The gate's verdict on the prose fields new or changed since a base.
#[derive(Debug, Default)]
pub struct Gate {
    /// Fields absent at the base or whose text changed.
    pub changed: usize,
    /// Of those, the fields with a finding.
    pub failing: usize,
    pub untraced: usize,
    pub unlinked: usize,
    /// One line per failing field and rule.
    pub violations: Vec<String>,
    /// One line per judged field and multi-sense word that passes only
    /// through a link inherited from a parent record: the parent's sense
    /// may not be the one this prose uses, so review reads it.
    pub inherited: Vec<String>,
    /// Whether the violations fail: `strict` is set (either scope).
    pub enforced: bool,
    /// Findings in non-allowlisted fields the base already had with this
    /// text: earlier backlog, never judged here.
    pub earlier_fields: usize,
    /// The scout's rule report (AGENTS.md, owner direction 2026-12-09):
    /// advisory, never part of [`Gate::failed`].
    pub scout: Scout,
    /// Lexicon entries whose sense list changed since the base, with what
    /// that change alone does to rule 2 ([`sense_changes`]); filled by
    /// [`revision_gate`].
    pub sense_changes: Vec<SenseChange>,
    /// Lexicon entries new since the base, or with a lemma or form added,
    /// with the unchanged fields they newly trace ([`trace_changes`]);
    /// filled by [`revision_gate`].
    pub trace_changes: Vec<TraceChange>,
    /// Why [`Gate::sense_changes`] and [`Gate::trace_changes`] could not
    /// be computed, if they could not.
    pub sense_changes_skipped: Option<String>,
}

/// The note marker that records a reviewed widening of `n` unchanged fields.
pub fn review_marker(n: usize) -> String {
    format!("sense review: {n} unchanged fields")
}

/// Whether `entry`'s `note` carries [`review_marker`]`(n)`.
fn review_recorded(entry: &Entry, n: usize) -> bool {
    entry
        .fields
        .get("note")
        .and_then(Value::as_str)
        .is_some_and(|note| note.contains(&review_marker(n)))
}

/// A lexicon entry new since the base, or one whose lemma changed or that
/// gained forms. A new entry or form silently re-traces old prose: in the
/// #2421 challenge a new `timeless` entry (ETERNAL_1) traced 61 legacy
/// fields that mean tenseless, a new ordinary `impersonal` 91 fields that
/// leave the question open, and the form `live` added to *life* 162 fields
/// of the adjective. The count is of the fields unchanged since the base in
/// which a word now traces to this entry and did not before: an untraced
/// word now traced, or a traced word given this entry's reading as well.
#[derive(Debug)]
pub struct TraceChange {
    pub id: String,
    pub lemma: String,
    pub path: String,
    /// What changed: `new technical entry`, `forms added: 'live'`, ….
    pub what: String,
    /// Fields in which a word newly traces to the entry, and how many of
    /// them are unchanged since the base.
    pub fields: usize,
    pub unchanged: usize,
    /// Up to five such unchanged fields with the word (`path: field ('w')`).
    pub examples: Vec<String>,
    /// Whether the entry's `note` contains [`TraceChange::marker`].
    pub recorded: bool,
}

impl TraceChange {
    pub fn marker(&self) -> String {
        review_marker(self.unchanged)
    }

    /// Whether the change fails the gate: it newly traces words in more
    /// than [`SENSE_REVIEW_THRESHOLD`] unchanged fields without a recorded
    /// review.
    pub fn failed(&self) -> bool {
        self.unchanged > SENSE_REVIEW_THRESHOLD && !self.recorded
    }

    fn review_line(&self, base_label: &str) -> String {
        format!(
            "{}: entry '{}' [{}]: {}; words newly trace to it in {} field{} ({} unchanged since {base_label}){}{}",
            self.path,
            self.lemma,
            short(&self.id),
            self.what,
            self.fields,
            if self.fields == 1 { "" } else { "s" },
            self.unchanged,
            if self.examples.is_empty() {
                String::new()
            } else {
                format!("; e.g. {}", self.examples.join(", "))
            },
            if self.recorded {
                format!("; the note records \"{}\"", self.marker())
            } else {
                String::new()
            }
        )
    }

    fn error_line(&self, base_label: &str) -> String {
        format!(
            "{}: entry '{}' [{}]: {}; words newly trace to it in {} prose fields unchanged since {base_label} (more than {SENSE_REVIEW_THRESHOLD}) with no recorded review: check that each use means what the entry says (`truth lexicon show {}`) and record \"{}\" in the entry's note, or narrow the entry or its forms (docs/lexicon.md)",
            self.path,
            self.lemma,
            short(&self.id),
            self.what,
            self.unchanged,
            self.lemma,
            self.marker()
        )
    }
}

/// The lexicon `lexicon` would be with entry `index`'s forms cut to `forms`
/// (the base's): what the head resolves without the added forms.
fn without_forms(loaded: &Loaded, index: usize, forms: &[String]) -> Result<Lexicon, String> {
    let records = loaded
        .lexicon
        .entries
        .iter()
        .enumerate()
        .map(|(i, entry)| {
            let mut fields = entry.fields.clone();
            if i == index {
                fields.insert("forms".into(), json!(forms));
            }
            let name = entry
                .path
                .rsplit_once('/')
                .map_or(entry.path.as_str(), |(_, name)| name)
                .to_owned();
            (entry.path.clone(), name, fields)
        })
        .collect();
    let lexicon = Lexicon::from_records(records, &loaded.corpus, &loaded.senses)?;
    if lexicon.entries.get(index).map(|entry| &entry.id) != Some(&loaded.lexicon.entries[index].id)
    {
        return Err("entry order changed".into());
    }
    Ok(lexicon)
}

/// The lexicon entries new since `base` (by id), or whose lemma changed or
/// that gained forms, each with the fields in which a word newly traces to
/// it. For a new entry or lemma every use is new; for added forms a use is
/// new when the head resolves the word to the entry and the head without
/// those forms does not. `base_hashes` says which fields are unchanged.
pub fn trace_changes(
    loaded: &Loaded,
    base: &Lexicon,
    base_hashes: &BTreeMap<String, String>,
) -> Vec<TraceChange> {
    let previous: HashMap<&str, &Entry> = base
        .entries
        .iter()
        .map(|entry| (entry.id.as_str(), entry))
        .collect();
    let mut changes = Vec::new();
    for (i, entry) in loaded.lexicon.entries.iter().enumerate() {
        let (what, without) = match previous.get(entry.id.as_str()) {
            None => (format!("new {} entry", entry.class), None),
            Some(old) if old.lemma != entry.lemma => {
                (format!("lemma changed from '{}'", old.lemma), None)
            }
            Some(old) => {
                let added: Vec<&String> = entry
                    .forms
                    .iter()
                    .filter(|form| !old.forms.contains(form))
                    .collect();
                if added.is_empty() {
                    continue;
                }
                let kept: Vec<String> = entry
                    .forms
                    .iter()
                    .filter(|form| old.forms.contains(form))
                    .cloned()
                    .collect();
                let quoted = added
                    .iter()
                    .map(|form| format!("'{form}'"))
                    .collect::<Vec<_>>()
                    .join(", ");
                // Should the lexicon without the forms not load, every
                // use counts: over-reporting, never silence.
                (
                    format!("forms added: {quoted}"),
                    without_forms(loaded, i, &kept).ok(),
                )
            }
        };
        let resolves = |lexicon: &Lexicon, word: &str| {
            lexicon
                .resolve_word(word)
                .is_some_and(|(_, found)| found.contains(&i))
        };
        let mut change = TraceChange {
            id: entry.id.clone(),
            lemma: entry.lemma.clone(),
            path: entry.path.clone(),
            what,
            fields: 0,
            unchanged: 0,
            examples: Vec::new(),
            recorded: false,
        };
        for scan in &loaded.scans {
            let newly = scan.occurrences.iter().find(|(word, trace)| {
                matches!(trace, Trace::Entries(found) if found.contains(&i))
                    && without.as_ref().is_none_or(|without| {
                        resolves(&loaded.lexicon, word) && !resolves(without, word)
                    })
            });
            let Some((word, _)) = newly else {
                continue;
            };
            change.fields += 1;
            if base_hashes.get(&scan.key()) == Some(&scan.hash) {
                change.unchanged += 1;
                if change.examples.len() < 5 {
                    change
                        .examples
                        .push(format!("{}: {} ('{word}')", scan.path, scan.field));
                }
            }
        }
        change.recorded = review_recorded(entry, change.unchanged);
        changes.push(change);
    }
    changes
}

/// Unchanged prose fields above which an entry change that clears their
/// rule-2 findings fails the gate, unless the entry's `note` records the
/// reviewed count ([`SenseChange::marker`]).
pub const SENSE_REVIEW_THRESHOLD: usize = 20;

/// A lexicon entry whose sense list changed since the base. Adding a sense
/// to a shared entry makes every record that links that sense pass rule 2
/// for the word, whatever sense its prose uses (#2399 challenge: a bundled
/// definition added to `cause` cleared 395 findings in 316 unrelated
/// fields). The counts compare rule 2 under the base entry's senses with
/// the head entry's, everything else at the head.
#[derive(Debug)]
pub struct SenseChange {
    pub id: String,
    pub lemma: String,
    pub path: String,
    /// `label [id8]` of senses added and removed.
    pub added: Vec<String>,
    pub removed: Vec<String>,
    /// Fields whose unlinked-sense finding for this word the change alone
    /// clears, and how many of them are unchanged since the base.
    pub cleared: usize,
    pub cleared_unchanged: usize,
    /// Fields where the change alone adds that finding.
    pub added_findings: usize,
    /// Up to five unchanged fields it clears (`path: field`).
    pub examples: Vec<String>,
    /// Whether the entry's `note` contains [`SenseChange::marker`].
    pub recorded: bool,
}

impl SenseChange {
    /// What the entry's `note` records once the uses were reviewed.
    pub fn marker(&self) -> String {
        review_marker(self.cleared_unchanged)
    }

    /// Whether the change fails the gate: it clears findings in more than
    /// [`SENSE_REVIEW_THRESHOLD`] unchanged fields without a recorded review.
    pub fn failed(&self) -> bool {
        self.cleared_unchanged > SENSE_REVIEW_THRESHOLD && !self.recorded
    }

    fn review_line(&self, base_label: &str) -> String {
        let list = |items: &[String]| {
            if items.is_empty() {
                "none".to_owned()
            } else {
                items.join("; ")
            }
        };
        format!(
            "{}: entry '{}' [{}]: senses added: {}; removed: {}; this change alone clears the unlinked-sense finding for '{}' in {} field{} ({} unchanged since {base_label}) and adds it in {}{}{}",
            self.path,
            self.lemma,
            short(&self.id),
            list(&self.added),
            list(&self.removed),
            self.lemma,
            self.cleared,
            if self.cleared == 1 { "" } else { "s" },
            self.cleared_unchanged,
            self.added_findings,
            if self.examples.is_empty() {
                String::new()
            } else {
                format!("; e.g. {}", self.examples.join(", "))
            },
            if self.recorded {
                format!("; the note records \"{}\"", self.marker())
            } else {
                String::new()
            }
        )
    }

    fn error_line(&self, base_label: &str) -> String {
        format!(
            "{}: entry '{}' [{}]: an added sense clears unlinked-sense findings in {} prose fields unchanged since {base_label} (more than {SENSE_REVIEW_THRESHOLD}) with no recorded review: check that each use means the added sense (`truth lexicon show {}`) and record \"{}\" in the entry's note, or link the sense on the records whose prose uses it instead of widening a shared entry (docs/lexicon.md)",
            self.path,
            self.lemma,
            short(&self.id),
            self.cleared_unchanged,
            self.lemma,
            self.marker()
        )
    }
}

/// The lexicon entries whose sense list differs from `base`'s entry with
/// the same id, each with what the change alone does to rule 2: the fields
/// that use the word are rescanned with the base entry's senses in place
/// of the head's. `base_hashes` ([`field_hashes`] of the base) says which
/// fields are unchanged.
pub fn sense_changes(
    loaded: &Loaded,
    base: &Lexicon,
    base_hashes: &BTreeMap<String, String>,
) -> Vec<SenseChange> {
    let previous: HashMap<&str, &Entry> = base
        .entries
        .iter()
        .map(|entry| (entry.id.as_str(), entry))
        .collect();
    let mut changes = Vec::new();
    for (i, entry) in loaded.lexicon.entries.iter().enumerate() {
        let Some(old) = previous.get(entry.id.as_str()) else {
            continue;
        };
        if old.senses == entry.senses && old.multi_sense() == entry.multi_sense() {
            continue;
        }
        let mut counterfactual = entry.clone();
        counterfactual.definition_ids = old.definition_ids.clone();
        counterfactual.disambiguation_ids = old.disambiguation_ids.clone();
        counterfactual.senses = old.senses.clone();
        let uses: BTreeSet<String> = loaded
            .scans
            .iter()
            .filter(|scan| {
                scan.occurrences
                    .iter()
                    .any(|(_, trace)| matches!(trace, Trace::Entries(found) if found.contains(&i)))
            })
            .map(FieldScan::key)
            .collect();
        let before: HashMap<String, bool> = scan_fields(
            &loaded.corpus,
            &loaded.senses,
            &loaded.lexicon,
            Some(&uses),
            Some((i, &counterfactual)),
        )
        .into_iter()
        .map(|scan| (scan.key(), scan.unlinked.contains(&entry.lemma)))
        .collect();
        let sorted = |ids: Vec<&String>| {
            let mut ids: Vec<&String> = ids;
            ids.sort();
            ids.into_iter()
                .map(|id| link_label(&loaded.corpus, id))
                .collect::<Vec<_>>()
        };
        let mut change = SenseChange {
            id: entry.id.clone(),
            lemma: entry.lemma.clone(),
            path: entry.path.clone(),
            added: sorted(entry.senses.difference(&old.senses).collect()),
            removed: sorted(old.senses.difference(&entry.senses).collect()),
            cleared: 0,
            cleared_unchanged: 0,
            added_findings: 0,
            examples: Vec::new(),
            recorded: false,
        };
        for scan in &loaded.scans {
            let key = scan.key();
            let Some(&was) = before.get(&key) else {
                continue;
            };
            let now = scan.unlinked.contains(&entry.lemma);
            if was && !now {
                change.cleared += 1;
                if base_hashes.get(&key) == Some(&scan.hash) {
                    change.cleared_unchanged += 1;
                    if change.examples.len() < 5 {
                        change
                            .examples
                            .push(format!("{}: {}", scan.path, scan.field));
                    }
                }
            } else if !was && now {
                change.added_findings += 1;
            }
        }
        change.recorded = review_recorded(entry, change.cleared_unchanged);
        changes.push(change);
    }
    changes
}

/// The scout's rule (owner direction 2026-12-09): a PR that edits a
/// record's prose leaves that record cleaner than it found it. For every
/// record with a scanned prose field new, changed or removed since the
/// base, the findings that remain in its **unchanged** prose fields,
/// allowlisted or not. Advisory: reported, never blocking.
#[derive(Debug, Default)]
pub struct Scout {
    /// Records with a scanned prose field new, changed or removed since the
    /// base (a change to link fields alone does not count).
    pub records: usize,
    /// Of those, the records with a finding in an unchanged field.
    pub records_with_findings: usize,
    /// Unchanged fields of those records with a finding.
    pub fields: usize,
    pub untraced: usize,
    pub unlinked: usize,
    /// One line per such field and rule ([`finding_lines`]).
    pub lines: Vec<String>,
}

/// The record a field key (`kind/id/field`) belongs to: `kind/id`.
fn record_key(key: &str) -> &str {
    key.rsplit_once('/').map_or(key, |(record, _)| record)
}

/// [`Scout`] over `scans` against the base's field hashes.
fn scout(scans: &[FieldScan], base: &BTreeMap<String, String>) -> Scout {
    let keys: Vec<String> = scans.iter().map(FieldScan::key).collect();
    let current: BTreeSet<&str> = keys.iter().map(String::as_str).collect();
    // Records whose prose changed: a field new or with other text, or a
    // field the base had that the record no longer has.
    let mut touched: BTreeSet<&str> = scans
        .iter()
        .zip(&keys)
        .filter(|(scan, key)| base.get(key.as_str()) != Some(&scan.hash))
        .map(|(_, key)| record_key(key))
        .collect();
    touched.extend(
        base.keys()
            .filter(|key| !current.contains(key.as_str()))
            .map(|key| record_key(key)),
    );
    let mut report = Scout {
        records: touched.len(),
        ..Scout::default()
    };
    let mut with_findings = BTreeSet::new();
    for (scan, key) in scans.iter().zip(&keys) {
        let record = record_key(key);
        if !touched.contains(record)
            || base.get(key.as_str()) != Some(&scan.hash)
            || !has_findings(scan)
        {
            continue;
        }
        with_findings.insert(record);
        report.fields += 1;
        report.untraced += scan.untraced.len();
        report.unlinked += scan.unlinked.len();
        report.lines.extend(finding_lines(scan));
    }
    report.records_with_findings = with_findings.len();
    report
}

/// The diff-scoped lexicon gate (#1652): a scanned prose field that is new
/// since the base or whose text changed must be fully traced, with every
/// multi-sense technical word's sense linked. A field whose text the base
/// already had is not judged, nor is one the allowlist grandfathers (a
/// revert to legacy text). `base` is [`field_hashes`] of the base corpus.
/// Findings are not attributed to an author: a lexicon or link change can
/// add findings to unchanged prose, which stays backlog.
pub fn gate(
    scans: &[FieldScan],
    allowlist: &Allowlist,
    base: &BTreeMap<String, String>,
    config: &Config,
) -> Gate {
    let mut gate = Gate {
        enforced: config.strict,
        scout: scout(scans, base),
        ..Gate::default()
    };
    for scan in scans {
        let changed = base.get(&scan.key()) != Some(&scan.hash);
        if !changed {
            if has_findings(scan) && !grandfathered(allowlist, scan) {
                gate.earlier_fields += 1;
            }
            continue;
        }
        gate.changed += 1;
        if grandfathered(allowlist, scan) {
            continue;
        }
        for (lemma, links) in &scan.inherited {
            gate.inherited.push(format!(
                "{}: {}: '{lemma}' is linked only through {}; check that the prose uses that sense, or link the sense it uses",
                scan.path,
                scan.field,
                links.iter().cloned().collect::<Vec<_>>().join("; ")
            ));
        }
        if !has_findings(scan) {
            continue;
        }
        gate.failing += 1;
        gate.untraced += scan.untraced.len();
        gate.unlinked += scan.unlinked.len();
        gate.violations.extend(finding_lines(scan));
    }
    gate
}

impl Gate {
    /// Whether the gate fails: an enforced violation.
    pub fn failed(&self) -> bool {
        self.enforced && self.has_violations()
    }

    /// A finding the gate fails on when enforced: a new or changed field
    /// with a finding, or an unreviewed widening ([`SenseChange::failed`]).
    fn has_violations(&self) -> bool {
        !self.violations.is_empty()
            || self.sense_changes.iter().any(SenseChange::failed)
            || self.trace_changes.iter().any(TraceChange::failed)
    }

    /// The text report against `base_label`.
    pub fn format(&self, base_label: &str) -> String {
        let mut lines = vec![format!(
            "lexicon gate against {base_label}: {} prose field{} new or changed; {} with findings ({} untraced words, {} unlinked multi-sense words){}",
            self.changed,
            if self.changed == 1 { "" } else { "s" },
            self.failing,
            self.untraced,
            self.unlinked,
            match (self.has_violations(), self.enforced) {
                (false, _) => "; passed",
                (true, true) =>
                    "; FAILED: a new or changed prose field must be fully traced, and a widened, new or extended lexicon entry needs a recorded review (docs/lexicon.md)",
                (true, false) => "; warnings only (strict is false in corpus/lexicon-config.json)",
            }
        )];
        let prefix = if self.enforced { "error" } else { "warning" };
        lines.extend(
            self.violations
                .iter()
                .map(|line| format!("{prefix}: lexicon: {line}")),
        );
        lines.extend(
            self.sense_changes
                .iter()
                .filter(|change| change.failed())
                .map(|change| format!("{prefix}: lexicon: {}", change.error_line(base_label))),
        );
        lines.extend(
            self.trace_changes
                .iter()
                .filter(|change| change.failed())
                .map(|change| format!("{prefix}: lexicon: {}", change.error_line(base_label))),
        );
        lines.extend(
            self.sense_changes
                .iter()
                .map(|change| format!("review: lexicon: {}", change.review_line(base_label))),
        );
        lines.extend(
            self.trace_changes
                .iter()
                .map(|change| format!("review: lexicon: {}", change.review_line(base_label))),
        );
        if let Some(reason) = &self.sense_changes_skipped {
            lines.push(format!(
                "lexicon entry sense changes not computed: {reason}"
            ));
        }
        lines.extend(
            self.inherited
                .iter()
                .map(|line| format!("review: lexicon: {line}")),
        );
        let scout = &self.scout;
        lines.extend(
            scout
                .lines
                .iter()
                .map(|line| format!("scout: lexicon: {line}")),
        );
        lines.push(format!(
            "scout (advisory; AGENTS.md scout's rule): {} record{} with prose new or changed since {base_label}; {} still {} findings in unchanged prose fields ({} field{}, {} untraced words, {} unlinked multi-sense words){}",
            scout.records,
            if scout.records == 1 { "" } else { "s" },
            scout.records_with_findings,
            if scout.records_with_findings == 1 { "has" } else { "have" },
            scout.fields,
            if scout.fields == 1 { "" } else { "s" },
            scout.untraced,
            scout.unlinked,
            if scout.lines.is_empty() {
                ""
            } else {
                ": fix those whose sense is clear; name the rest in the PR body (docs/lexicon.md)"
            }
        ));
        lines.push(format!(
            "not judged: {} non-allowlisted prose fields with findings whose text {base_label} already had (backlog; `truth lexicon untraced`)",
            self.earlier_fields
        ));
        lines.join("\n")
    }
}

/// [`gate`] against a Git revision of `checkout`, read from its committed
/// corpus ([`crate::frontier::base_tree`]) under this binary's rules.
pub fn revision_gate(checkout: &Path, loaded: &Loaded, revision: &str) -> Result<Gate, String> {
    let config = read_config(checkout)?;
    let allowlist = read_allowlist(checkout)?.unwrap_or_default();
    let tree = crate::frontier::base_tree(checkout, revision)?;
    let base = Corpus::load(tree.path()).map_err(|error| {
        format!(
            "corpus at {revision} failed: {}: {}",
            error.path, error.message
        )
    })?;
    let hashes = field_hashes(&base);
    let mut result = gate(&loaded.scans, &allowlist, &hashes, &config);
    let base_senses = Senses::new(&base);
    match Lexicon::load(tree.path(), &base, &base_senses) {
        Ok(Some(lexicon)) => {
            result.sense_changes = sense_changes(loaded, &lexicon, &hashes);
            result.trace_changes = trace_changes(loaded, &lexicon, &hashes);
        }
        Ok(None) => {}
        Err(error) => {
            result.sense_changes_skipped =
                Some(format!("the lexicon at {revision} failed: {error}"))
        }
    }
    Ok(result)
}

/// The check `truth check` runs: `Ok(None)` without a lexicon directory;
/// with `strict` over scope `all`, an error listing the first new
/// violations; otherwise the backlog report, the violations as warnings.
pub fn check(root: &Path) -> Result<Option<Report>, String> {
    let Some(loaded) = load(root)? else {
        return Ok(None);
    };
    let config = read_config(root)?;
    let allowlist = read_allowlist(root)?.unwrap_or_default();
    let errors = violations(&loaded.scans, &allowlist);
    if config.strict_everywhere() && !errors.is_empty() {
        const SHOWN: usize = 20;
        let mut message = format!(
            "lexicon: {} new or changed prose field problem{} (a new or changed prose field must be fully traced; {ALLOWLIST} may only shrink):",
            errors.len(),
            if errors.len() == 1 { "" } else { "s" }
        );
        for error in errors.iter().take(SHOWN) {
            message.push_str("\n  ");
            message.push_str(error);
        }
        if errors.len() > SHOWN {
            message.push_str(&format!(
                "\n  … and {} more (`truth lexicon untraced`)",
                errors.len() - SHOWN
            ));
        }
        return Err(message);
    }
    let needed = needed_allowlist(&loaded.scans, Some(&allowlist));
    let removable = allowlist.len() - needed.len();
    let mut report = Report {
        entries: loaded.lexicon.entries.len(),
        fields: loaded.scans.len(),
        removable,
        warnings: loaded.lexicon.warnings.clone(),
        new_violations: errors,
        strict: config.strict,
        scope: config.scope,
        threshold: config.strict_token_coverage,
        ..Report::default()
    };
    (report.tokens_traced, report.tokens) = token_counts(&loaded.scans);
    for scan in loaded
        .scans
        .iter()
        .filter(|scan| needed.contains_key(&scan.key()))
    {
        report.backlog_fields += 1;
        report.backlog_untraced += scan.untraced.len();
        report.backlog_unlinked += scan.unlinked.len();
    }
    Ok(Some(report))
}

// ---------------------------------------------------------------------------
// Reports for the commands.

/// Token and type coverage of the scanned prose.
pub fn coverage(loaded: &Loaded, config: &Config, top: usize) -> Value {
    let mut tokens = 0usize;
    let mut traced = 0usize;
    let mut tags = 0usize;
    let mut by_class: BTreeMap<&str, usize> = BTreeMap::new();
    let mut types: BTreeMap<&str, bool> = BTreeMap::new();
    let mut fields_traced = 0usize;
    for scan in &loaded.scans {
        if scan.untraced.is_empty() && scan.unlinked.is_empty() {
            fields_traced += 1;
        }
        for (word, trace) in &scan.occurrences {
            tokens += 1;
            let ok = !matches!(trace, Trace::Untraced);
            traced += usize::from(ok);
            let known = types.entry(word.as_str()).or_insert(false);
            *known |= ok;
            match trace {
                Trace::Entries(found) => {
                    let class = found
                        .iter()
                        .map(|&i| loaded.lexicon.entries[i].class.as_str())
                        .min_by_key(|class| CLASSES.iter().position(|c| c == class))
                        .unwrap_or("technical");
                    *by_class.entry(class).or_default() += 1;
                }
                Trace::Tag(_) | Trace::DefinitionTag(_) => tags += 1,
                Trace::Untraced => {}
            }
        }
    }
    let mut entries_by_class: BTreeMap<&str, usize> = BTreeMap::new();
    for entry in &loaded.lexicon.entries {
        *entries_by_class.entry(entry.class.as_str()).or_default() += 1;
    }
    let traced_types = types.values().filter(|ok| **ok).count();
    json!({
        "entries": loaded.lexicon.entries.len(),
        "entries_by_class": entries_by_class,
        "fields": loaded.scans.len(),
        "fields_fully_traced": fields_traced,
        "tokens": tokens,
        "tokens_traced": traced,
        "tokens_by_class": by_class,
        "tokens_sense_tags": tags,
        "types": types.len(),
        "types_traced": traced_types,
        "unlinked_multi_sense_uses": loaded.scans.iter().map(|s| s.unlinked.len()).sum::<usize>(),
        "top_untraced": untraced(loaded, top),
        "entry_warnings": loaded.lexicon.warnings,
        "strict": config.strict,
        "strict_scope": config.scope.name(),
        "strict_token_coverage": config.strict_token_coverage,
        "token_coverage": ratio(traced, tokens),
        "tokens_to_threshold": ((config.strict_token_coverage * tokens as f64).ceil() as usize).saturating_sub(traced),
    })
}

/// Untraced words by frequency: (word, occurrences, fields), most frequent
/// first.
pub fn untraced(loaded: &Loaded, limit: usize) -> Vec<Value> {
    let mut counts: HashMap<&str, (usize, usize, &FieldScan)> = HashMap::new();
    for scan in &loaded.scans {
        let mut seen: HashSet<&str> = HashSet::new();
        for (word, trace) in &scan.occurrences {
            if *trace != Trace::Untraced {
                continue;
            }
            let entry = counts.entry(word.as_str()).or_insert((0, 0, scan));
            entry.0 += 1;
            if seen.insert(word.as_str()) {
                entry.1 += 1;
            }
        }
    }
    let mut rows: Vec<_> = counts.into_iter().collect();
    rows.sort_by(|a, b| b.1.0.cmp(&a.1.0).then_with(|| a.0.cmp(b.0)));
    rows.into_iter()
        .take(limit)
        .map(|(word, (count, fields, example))| {
            json!({"word": word, "occurrences": count, "fields": fields, "example": format!("{}: {}", example.path, example.field)})
        })
        .collect()
}

/// `show WORD`: the entries the word resolves to, their senses, and the
/// prose fields that use it.
pub fn show(loaded: &Loaded, word: &str, limit: usize) -> Value {
    let lower = key(word.trim());
    let words = lemma_words(&lower);
    let mut found: Vec<usize> = Vec::new();
    let mut lemma = lower.clone();
    if words.len() > 1 {
        found = loaded
            .lexicon
            .entries
            .iter()
            .enumerate()
            .filter(|(_, entry)| entry.lemma == words.join(" "))
            .map(|(i, _)| i)
            .collect();
    } else if let Some((matched, entries)) = loaded.lexicon.resolve_word(&lower) {
        lemma = matched;
        found = entries;
    }
    let definitions = |ids: &[String]| -> Vec<Value> {
        ids.iter()
            .map(|id| {
                let record = loaded.corpus.get("definitions", id).map(|r| &r.fields);
                json!({
                    "id": id,
                    "label": record.map(|r| text(r, "label")).unwrap_or_default(),
                    "term": record.map(|r| text(r, "term")).unwrap_or_default(),
                })
            })
            .collect()
    };
    let entries: Vec<Value> = found
        .iter()
        .map(|&i| {
            let entry = &loaded.lexicon.entries[i];
            let disambiguations: Vec<Value> = entry
                .disambiguation_ids
                .iter()
                .map(|id| {
                    let record = loaded.corpus.get("disambiguations", id).map(|r| &r.fields);
                    let senses: Vec<Value> = record
                        .and_then(|r| r.get("senses"))
                        .and_then(Value::as_array)
                        .into_iter()
                        .flatten()
                        .map(|sense| {
                            json!({
                                "label": sense.get("label"),
                                "definition_id": sense.get("definition_id"),
                                "retired": crate::senses::is_retired(sense),
                            })
                        })
                        .collect();
                    json!({
                        "id": id,
                        "label": record.map(|r| text(r, "label")).unwrap_or_default(),
                        "senses": senses,
                    })
                })
                .collect();
            json!({
                "id": entry.id,
                "label": entry.label,
                "lemma": entry.lemma,
                "class": entry.class,
                "path": entry.path,
                "forms": entry.forms,
                "category": entry.fields.get("category"),
                "gloss": entry.fields.get("gloss"),
                "technical_separation": entry.fields.get("technical_separation"),
                "definitions": definitions(&entry.definition_ids),
                "disambiguations": disambiguations,
            })
        })
        .collect();
    let mut uses = Vec::new();
    let mut count = 0usize;
    for scan in &loaded.scans {
        let hit = scan.occurrences.iter().any(|(token, trace)| match trace {
            Trace::Entries(entries) if !found.is_empty() => {
                entries.iter().any(|i| found.contains(i))
            }
            _ => *token == lower,
        });
        if hit {
            count += 1;
            if uses.len() < limit {
                let label = loaded
                    .corpus
                    .get(scan.kind, &scan.id)
                    .map(|r| text(&r.fields, "label").to_owned())
                    .unwrap_or_default();
                uses.push(json!({
                    "kind": scan.kind,
                    "id": scan.id,
                    "label": label,
                    "field": scan.field,
                    "unlinked": scan.unlinked.contains(&lemma),
                    "inherited": scan.inherited.get(&lemma),
                }));
            }
        }
    }
    json!({
        "word": word,
        "lemma": lemma,
        "traced": !found.is_empty(),
        "entries": entries,
        "fields_using": count,
        "uses": uses,
    })
}

#[cfg(test)]
mod tests;
