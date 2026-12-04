//! Parameter-level sense tags (#1784).
//!
//! A sense record in `corpus/disambiguations/*.json` may list the Lean
//! parameters that express it:
//!
//! ```json
//! "lean_parameters": [
//!   {"declaration": "TruthCore.Causality.Round2Grounding.EsseEffectDependsOnItsCause",
//!    "parameter": "CausesIn", "arguments": ["_", "_", "esse"]}
//! ]
//! ```
//!
//! In that declaration, that binder (applied to the fixed `arguments`,
//! positionally, `_` leaving a place open) expresses the sense. Tags are
//! authored after reading the declaration's doc comment and the sense's
//! definition; they are never inferred from names. An untagged parameter is
//! **unknown**, not "no sense". A tag is a reading aid for retrieval and
//! composition (the prover of #1784): it proves nothing, identifies no two
//! declarations and changes no closure.
//!
//! [`ParameterTags`] is the reader (sense → tagged parameters, and the
//! reverse); [`validate`] is the offline rule `truth check` applies.
//!
//! A disambiguation may also mark binders that express **no** sense of its
//! term (#2352), each with the reason:
//!
//! ```json
//! "neutral_parameters": [
//!   {"declaration": "TruthCore.Explanation.JointCondition.ContingentMember",
//!    "parameter": "S", "reason": "S is the set of member facts, …"}
//! ]
//! ```
//!
//! [`NeutralParameter`] / [`read_neutral`] read them and
//! [`validate_neutral`] applies the offline rule. A marker is an authored
//! reading like a tag, never inferred from names; it accounts for the
//! binder in the used-sense rule for that term only.

use crate::brief::retrieval::LeanSource;
use serde::Serialize;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, HashMap};
use std::path::Path;

type Obj = Map<String, Value>;

/// A Lean binder of one declaration, applied to optional fixed arguments.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct TaggedParameter {
    pub declaration: String,
    pub parameter: String,
    /// Positional fixed arguments; `_` leaves a place open. Empty: the binder
    /// itself, unapplied.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub arguments: Vec<String>,
}

impl TaggedParameter {
    /// `CausesIn _ _ esse` in `Round2Grounding.EsseEffectDependsOnItsCause`.
    pub fn display(&self) -> String {
        let mut applied = self.parameter.clone();
        for argument in &self.arguments {
            applied.push(' ');
            applied.push_str(argument);
        }
        format!("{applied} in {}", self.declaration)
    }
}

/// One tag: a sense and a parameter that expresses it.
#[derive(Clone, Debug, Serialize)]
pub struct ParameterTag {
    pub sense_id: String,
    pub sense_label: String,
    pub term: String,
    pub definition_id: String,
    pub disambiguation_id: String,
    #[serde(flatten)]
    pub parameter: TaggedParameter,
}

/// Every parameter tag of the corpus, by sense and by parameter.
#[derive(Default)]
pub struct ParameterTags {
    tags: Vec<ParameterTag>,
    by_sense: BTreeMap<String, Vec<usize>>,
    by_parameter: BTreeMap<TaggedParameter, Vec<usize>>,
    by_declaration: BTreeMap<String, Vec<usize>>,
}

fn text<'a>(record: &'a Obj, field: &str) -> &'a str {
    record
        .get(field)
        .and_then(Value::as_str)
        .unwrap_or_default()
}

fn is_ident(word: &str) -> bool {
    let mut chars = word.chars();
    chars.next().is_some_and(|c| c.is_alphabetic() || c == '_')
        && chars.all(|c| c.is_alphanumeric() || c == '_' || c == '\'' || c == '!' || c == '?')
}

/// Parse one `lean_parameters` entry; the error names what is wrong.
fn parse_entry(entry: &Value) -> Result<TaggedParameter, String> {
    let object = entry.as_object().ok_or("each entry must be an object")?;
    if let Some(key) = object
        .keys()
        .find(|key| !matches!(key.as_str(), "declaration" | "parameter" | "arguments"))
    {
        return Err(format!(
            "unknown key {key:?}; an entry is {{declaration, parameter[, arguments]}}"
        ));
    }
    let declaration = object
        .get("declaration")
        .and_then(Value::as_str)
        .filter(|name| name.starts_with("TruthCore.") && name.split('.').all(is_ident))
        .ok_or("declaration must be a fully qualified TruthCore Lean name")?;
    let parameter = object
        .get("parameter")
        .and_then(Value::as_str)
        .filter(|name| is_ident(name))
        .ok_or("parameter must be a binder name")?;
    let arguments = match object.get("arguments") {
        None => Vec::new(),
        Some(Value::Array(items)) => {
            let arguments: Vec<String> = items
                .iter()
                .map(|item| {
                    item.as_str()
                        .map(str::trim)
                        .filter(|argument| !argument.is_empty())
                        .map(str::to_owned)
                        .ok_or("arguments must be non-empty strings")
                })
                .collect::<Result<_, _>>()?;
            if arguments.iter().all(|argument| argument == "_") {
                return Err(
                    "arguments must fix at least one place; omit them to tag the binder itself"
                        .into(),
                );
            }
            arguments
        }
        Some(_) => return Err("arguments must be a list of strings".into()),
    };
    Ok(TaggedParameter {
        declaration: declaration.to_owned(),
        parameter: parameter.to_owned(),
        arguments,
    })
}

impl ParameterTags {
    /// Read the tags of `disambiguations` (path, fields). Fails on a
    /// malformed entry, a duplicate entry within one sense, or one parameter
    /// tagged with two senses of one term.
    pub fn read<'a>(
        disambiguations: impl IntoIterator<Item = (&'a str, &'a Obj)>,
    ) -> Result<Self, String> {
        let mut tags = ParameterTags::default();
        let mut by_term: HashMap<(String, TaggedParameter), (String, String)> = HashMap::new();
        for (path, fields) in disambiguations {
            let term = text(fields, "term_label");
            for sense in crate::senses::active_senses(fields).filter_map(Value::as_object) {
                let Some(entries) = sense.get("lean_parameters") else {
                    continue;
                };
                let label = text(sense, "label");
                let entries = entries
                    .as_array()
                    .filter(|entries| !entries.is_empty())
                    .ok_or_else(|| {
                        format!("{path}: sense {label}: lean_parameters must be a non-empty list")
                    })?;
                let mut seen = Vec::new();
                for entry in entries {
                    let parameter = parse_entry(entry).map_err(|error| {
                        format!("{path}: sense {label}: lean_parameters: {error}")
                    })?;
                    if seen.contains(&parameter) {
                        return Err(format!(
                            "{path}: sense {label}: lean_parameters lists {} twice",
                            parameter.display()
                        ));
                    }
                    seen.push(parameter.clone());
                    let sense_id = text(sense, "id").to_owned();
                    let key = (term.to_owned(), parameter.clone());
                    if let Some((other, other_label)) = by_term.get(&key) {
                        if *other != sense_id {
                            return Err(format!(
                                "{path}: {} is tagged with two senses of {term}: {other_label} and {label}",
                                parameter.display()
                            ));
                        }
                        // The same sense listed in two records: one tag.
                        continue;
                    }
                    by_term.insert(key, (sense_id.clone(), label.to_owned()));
                    tags.push(ParameterTag {
                        sense_id,
                        sense_label: label.to_owned(),
                        term: term.to_owned(),
                        definition_id: text(sense, "definition_id").to_owned(),
                        disambiguation_id: text(fields, "id").to_owned(),
                        parameter,
                    });
                }
            }
        }
        Ok(tags)
    }

    /// The tags of a loaded corpus.
    pub fn from_corpus(corpus: &crate::Corpus) -> Result<Self, String> {
        let records: Vec<(String, &Obj)> = corpus
            .records_by_id("disambiguations")
            .map(|(_, record)| (record.path.clone(), &record.fields))
            .collect();
        Self::read(
            records
                .iter()
                .map(|(path, fields)| (path.as_str(), *fields)),
        )
    }

    fn push(&mut self, tag: ParameterTag) {
        let index = self.tags.len();
        self.by_sense
            .entry(tag.sense_id.clone())
            .or_default()
            .push(index);
        self.by_parameter
            .entry(tag.parameter.clone())
            .or_default()
            .push(index);
        self.by_declaration
            .entry(tag.parameter.declaration.clone())
            .or_default()
            .push(index);
        self.tags.push(tag);
    }

    fn select(&self, indices: Option<&Vec<usize>>) -> Vec<&ParameterTag> {
        indices
            .into_iter()
            .flatten()
            .map(|&index| &self.tags[index])
            .collect()
    }

    /// Every tag, in record order.
    pub fn all(&self) -> &[ParameterTag] {
        &self.tags
    }

    pub fn is_empty(&self) -> bool {
        self.tags.is_empty()
    }

    /// The parameters tagged with sense `sense_id`.
    pub fn parameters_of(&self, sense_id: &str) -> Vec<&ParameterTag> {
        self.select(self.by_sense.get(sense_id))
    }

    /// The senses (at most one per term) tagged on exactly this parameter.
    pub fn senses_of(&self, parameter: &TaggedParameter) -> Vec<&ParameterTag> {
        self.select(self.by_parameter.get(parameter))
    }

    /// Every tag on a parameter of `declaration`.
    pub fn in_declaration(&self, declaration: &str) -> Vec<&ParameterTag> {
        self.select(self.by_declaration.get(declaration))
    }

    /// Sense id → tagged parameters.
    pub fn by_sense(&self) -> BTreeMap<&str, Vec<&TaggedParameter>> {
        let mut map: BTreeMap<&str, Vec<&TaggedParameter>> = BTreeMap::new();
        for tag in &self.tags {
            map.entry(tag.sense_id.as_str())
                .or_default()
                .push(&tag.parameter);
        }
        map
    }

    /// The distinct tagged binders as (declaration, parameter), their
    /// `arguments` patterns dropped: the exporter's `tagged_parameters`
    /// (#2239), whose instantiations `truth type-lints` reads.
    pub fn binders(&self) -> std::collections::BTreeSet<(&str, &str)> {
        self.tags
            .iter()
            .map(|tag| {
                (
                    tag.parameter.declaration.as_str(),
                    tag.parameter.parameter.as_str(),
                )
            })
            .collect()
    }

    /// Tagged parameter → sense ids.
    pub fn by_parameter(&self) -> BTreeMap<&TaggedParameter, Vec<&str>> {
        let mut map: BTreeMap<&TaggedParameter, Vec<&str>> = BTreeMap::new();
        for tag in &self.tags {
            map.entry(&tag.parameter)
                .or_default()
                .push(tag.sense_id.as_str());
        }
        map
    }
}

/// One `neutral_parameters` marker (#2352): in `declaration`, the binder
/// `parameter` expresses no sense of the record's `term`, for `reason`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct NeutralParameter {
    pub term: String,
    pub disambiguation_id: String,
    pub path: String,
    pub declaration: String,
    pub parameter: String,
    pub reason: String,
}

impl NeutralParameter {
    /// `S in TruthCore.Explanation.JointCondition.JointTrue`.
    pub fn display(&self) -> String {
        format!("{} in {}", self.parameter, self.declaration)
    }
}

/// Read the `neutral_parameters` markers of `disambiguations` (path,
/// fields). Fails on a malformed entry (exactly `declaration`, `parameter`
/// and a non-empty `reason`), a marker listed twice for one term (across
/// records), or a binder that a sense of the same term tags (any
/// `arguments`): a binder cannot both express a sense of the term and none.
pub fn read_neutral<'a>(
    disambiguations: impl IntoIterator<Item = (&'a str, &'a Obj)>,
) -> Result<Vec<NeutralParameter>, String> {
    let disambiguations: Vec<(&str, &Obj)> = disambiguations.into_iter().collect();
    let mut tagged: HashMap<(String, String, String), String> = HashMap::new();
    for (_, fields) in &disambiguations {
        let term = text(fields, "term_label");
        for sense in crate::senses::active_senses(fields).filter_map(Value::as_object) {
            for entry in sense
                .get("lean_parameters")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
            {
                let field = |key| entry.get(key).and_then(Value::as_str);
                if let (Some(decl), Some(parameter)) = (field("declaration"), field("parameter")) {
                    tagged.insert(
                        (term.to_owned(), decl.to_owned(), parameter.to_owned()),
                        text(sense, "label").to_owned(),
                    );
                }
            }
        }
    }
    let mut markers: Vec<NeutralParameter> = Vec::new();
    for (path, fields) in disambiguations {
        let Some(entries) = fields.get("neutral_parameters") else {
            continue;
        };
        let term = text(fields, "term_label");
        let entries = entries
            .as_array()
            .filter(|entries| !entries.is_empty())
            .ok_or_else(|| format!("{path}: neutral_parameters must be a non-empty list"))?;
        for entry in entries {
            let marker = parse_neutral(entry)
                .map_err(|error| format!("{path}: neutral_parameters: {error}"))?;
            let (declaration, parameter, reason) = marker;
            let display = format!("{parameter} in {declaration}");
            if markers.iter().any(|known| {
                known.term == term
                    && known.declaration == declaration
                    && known.parameter == parameter
            }) {
                return Err(format!(
                    "{path}: neutral_parameters lists {display} twice for {term}"
                ));
            }
            let key = (term.to_owned(), declaration.clone(), parameter.clone());
            if let Some(label) = tagged.get(&key) {
                return Err(format!(
                    "{path}: {display} is both tagged with {label} and marked neutral for {term}; a binder that expresses a sense of the term is not neutral for it"
                ));
            }
            markers.push(NeutralParameter {
                term: term.to_owned(),
                disambiguation_id: text(fields, "id").to_owned(),
                path: path.to_owned(),
                declaration,
                parameter,
                reason,
            });
        }
    }
    Ok(markers)
}

/// Parse one `neutral_parameters` entry into (declaration, parameter, reason).
fn parse_neutral(entry: &Value) -> Result<(String, String, String), String> {
    let object = entry.as_object().ok_or("each entry must be an object")?;
    if let Some(key) = object
        .keys()
        .find(|key| !matches!(key.as_str(), "declaration" | "parameter" | "reason"))
    {
        return Err(format!(
            "unknown key {key:?}; an entry is {{declaration, parameter, reason}}"
        ));
    }
    let declaration = object
        .get("declaration")
        .and_then(Value::as_str)
        .filter(|name| name.starts_with("TruthCore.") && name.split('.').all(is_ident))
        .ok_or("declaration must be a fully qualified TruthCore Lean name")?;
    let parameter = object
        .get("parameter")
        .and_then(Value::as_str)
        .filter(|name| is_ident(name))
        .ok_or("parameter must be a binder name")?;
    let reason = object
        .get("reason")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|reason| !reason.is_empty())
        .ok_or("reason must be a non-empty string saying why the binder expresses no sense of the term")?;
    Ok((
        declaration.to_owned(),
        parameter.to_owned(),
        reason.to_owned(),
    ))
}

/// The offline rule of `truth check` for neutral markers: they read
/// ([`read_neutral`]); each declaration exists under `TruthCore/` and the
/// binder occurs in its signature; and the fresh entry of the declaration in
/// `corpus/sense-inclusions.json` (`binders`, the statement declaration's
/// explicit `Prop`-valued binders) lists the binder. A marker on a
/// declaration without a fresh entry, or on a binder that is implicit or not
/// `Prop`-valued, would have no effect on the used-sense rule and is refused.
pub fn validate_neutral<'a>(
    root: &Path,
    disambiguations: impl IntoIterator<Item = (&'a str, &'a Obj)>,
    binders: &HashMap<String, crate::senses::inclusions::Reach>,
) -> Result<Vec<NeutralParameter>, String> {
    let markers = read_neutral(disambiguations)?;
    let mut lean = LeanSource::new(root);
    let mut found: HashMap<String, Option<Vec<String>>> = HashMap::new();
    for marker in &markers {
        let path = &marker.path;
        let signature = found.entry(marker.declaration.clone()).or_insert_with(|| {
            lean.qualified_block(&marker.declaration)
                .map(|(_, _, block)| signature_binders(&block))
        });
        let Some(signature) = signature else {
            return Err(format!(
                "{path}: neutral_parameters declaration {} was not found under TruthCore/",
                marker.declaration
            ));
        };
        if !signature.contains(&marker.parameter) {
            return Err(format!(
                "{path}: neutral_parameters: {} is not a binder of the signature of {}",
                marker.parameter, marker.declaration
            ));
        }
        let Some(reach) = binders.get(&marker.declaration) else {
            return Err(format!(
                "{path}: neutral_parameters: {} has no fresh entry in corpus/sense-inclusions.json (only statement declarations linking a sense of a disambiguation with two or more declared senses are exported; run `truth senses inclusions --write`, or remove the marker when the declaration is no longer a statement declaration with a two-sense link), so the marker on {} would have no effect",
                marker.declaration, marker.parameter
            ));
        };
        if !reach.binders.contains(&marker.parameter) {
            return Err(format!(
                "{path}: neutral_parameters: {} is not an explicit Prop-valued binder of {} (corpus/sense-inclusions.json), so the marker would have no effect",
                marker.parameter, marker.declaration
            ));
        }
    }
    Ok(markers)
}

/// The binder names of a declaration's signature: the names before `:` in
/// each top-level `(…)`, `{…}`, `⦃…⦄`, `{{…}}` or `[…]` group that precedes
/// the declaration's own type (`:`) or body (`:=`, `where`, `|`). A lexical
/// reading of the source block, not Lean elaboration; section `variable`s
/// are not part of the signature.
pub fn signature_binders(block: &str) -> Vec<String> {
    let mut binders = Vec::new();
    let mut depth = 0usize;
    let mut group = String::new();
    let mut chars = block.chars().peekable();
    let mut previous = ' ';
    while let Some(c) = chars.next() {
        match c {
            '(' | '{' | '[' | '⦃' => {
                if depth > 0 {
                    group.push(c);
                }
                depth += 1;
            }
            ')' | '}' | ']' | '⦄' if depth > 0 => {
                depth -= 1;
                if depth == 0 {
                    if let Some((names, _)) = split_binder(&group) {
                        binders.extend(names.split_whitespace().map(str::to_owned));
                    }
                    group.clear();
                } else {
                    group.push(c);
                }
            }
            _ if depth > 0 => group.push(c),
            ':' if depth == 0 => break,
            '|' if depth == 0 && previous.is_whitespace() => break,
            'w' if depth == 0 && previous.is_whitespace() => {
                let rest: String = chars.clone().take(5).collect();
                if rest.starts_with("here") && rest[4..].chars().all(char::is_whitespace) {
                    break;
                }
            }
            _ => {}
        }
        previous = c;
    }
    binders
}

/// The field names of a `structure` or `class` block: the names before `:`
/// on each line after `where`, outside comments. Fields are the parameters
/// of the structure's constructor, so a frame field can be tagged as a
/// parameter of the structure. Empty for any other declaration.
pub fn structure_fields(block: &str) -> Vec<String> {
    let head = block.trim_start();
    let head = head
        .strip_prefix("@[")
        .and_then(|rest| rest.split_once(']'))
        .map_or(head, |(_, rest)| rest.trim_start());
    let keyword = head
        .split_whitespace()
        .find(|word| !matches!(*word, "private" | "protected" | "public" | "noncomputable"));
    if !matches!(keyword, Some("structure" | "class")) {
        return Vec::new();
    }
    let Some(start) = block
        .match_indices("where")
        .find(|(index, _)| {
            let before = block[..*index].chars().next_back();
            let after = block[index + 5..].chars().next();
            before.is_none_or(char::is_whitespace) && after.is_none_or(char::is_whitespace)
        })
        .map(|(index, _)| index + 5)
    else {
        return Vec::new();
    };
    let mut fields = Vec::new();
    let mut comment = 0usize;
    for line in block[start..].lines() {
        let mut code = String::new();
        let mut chars = line.chars().peekable();
        while let Some(c) = chars.next() {
            match (c, chars.peek()) {
                ('/', Some('-')) => {
                    chars.next();
                    comment += 1;
                }
                ('-', Some('/')) if comment > 0 => {
                    chars.next();
                    comment -= 1;
                }
                ('-', Some('-')) if comment == 0 => break,
                _ if comment == 0 => code.push(c),
                _ => {}
            }
        }
        if let Some((names, _)) = code.trim().split_once(':')
            && !names.is_empty()
            && names.split_whitespace().all(is_ident)
        {
            fields.extend(names.split_whitespace().map(str::to_owned));
        }
    }
    fields
}

/// `x y : T` → (`x y`, `T`), at the group's top level.
fn split_binder(group: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    for (index, c) in group.char_indices() {
        match c {
            '(' | '{' | '[' | '⦃' => depth += 1,
            ')' | '}' | ']' | '⦄' => depth = depth.saturating_sub(1),
            ':' if depth == 0 && !group[index + 1..].starts_with('=') => {
                let names = &group[..index];
                return names
                    .split_whitespace()
                    .all(is_ident)
                    .then_some((names, &group[index + 1..]));
            }
            _ => {}
        }
    }
    None
}

/// The offline rule of `truth check`: tags are well formed and not
/// conflicting ([`ParameterTags::read`]); each declaration exists under
/// `TruthCore/` (the exact qualified name, through the source locator `brief`
/// and `novelty` use); the binder occurs in its signature; and a fixed
/// argument that is a bare name is also a binder of that signature (a
/// constant is written fully qualified).
pub fn validate<'a>(
    root: &Path,
    disambiguations: impl IntoIterator<Item = (&'a str, &'a Obj)>,
) -> Result<ParameterTags, String> {
    let disambiguations: Vec<(&str, &Obj)> = disambiguations.into_iter().collect();
    let tags = ParameterTags::read(disambiguations.iter().copied())?;
    if tags.is_empty() {
        return Ok(tags);
    }
    let path_of: HashMap<&str, &str> = disambiguations
        .iter()
        .map(|(path, fields)| (text(fields, "id"), *path))
        .collect();
    let mut lean = LeanSource::new(root);
    let mut binders: HashMap<String, Option<Vec<String>>> = HashMap::new();
    for tag in tags.all() {
        let path = path_of
            .get(tag.disambiguation_id.as_str())
            .copied()
            .unwrap_or_default();
        let parameter = &tag.parameter;
        let found = binders
            .entry(parameter.declaration.clone())
            .or_insert_with(|| {
                lean.qualified_block(&parameter.declaration)
                    .map(|(_, _, block)| {
                        let mut found = signature_binders(&block);
                        found.extend(structure_fields(&block));
                        found
                    })
            });
        let Some(found) = found else {
            return Err(format!(
                "{path}: sense {}: lean_parameters declaration {} was not found under TruthCore/",
                tag.sense_label, parameter.declaration
            ));
        };
        if !found.contains(&parameter.parameter) {
            return Err(format!(
                "{path}: sense {}: {} is not a binder of the signature of {}",
                tag.sense_label, parameter.parameter, parameter.declaration
            ));
        }
        for argument in &parameter.arguments {
            if argument != "_" && is_ident(argument) && !found.contains(argument) {
                return Err(format!(
                    "{path}: sense {}: fixed argument {argument} of {} is not a binder of {}; write a constant fully qualified",
                    tag.sense_label, parameter.parameter, parameter.declaration
                ));
            }
        }
    }
    Ok(tags)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn signature_binders_stop_at_the_type_and_body() {
        let block = "def EsseEffectDependsOnItsCause (CausesIn : B → B → R → Prop) (esse : R)\n    (DependsForBeing : B → B → Prop) : Prop :=\n  ∀ c x, c ≠ x → CausesIn c x esse → DependsForBeing x c";
        assert_eq!(
            signature_binders(block),
            ["CausesIn", "esse", "DependsForBeing"]
        );
        let block = "def ConcurrentlyActualized {W B T P : Type} [Preorder T] [inst : Foo T] (h : History W B T) ⦃G : BeingGiving W B T⦄ : Prop :=\n  ∀ (q : B), True";
        assert_eq!(
            signature_binders(block),
            ["W", "B", "T", "P", "inst", "h", "G"]
        );
        let block = "structure Frame (B : Type) where\n  (Moves : B → B → Prop)";
        assert_eq!(signature_binders(block), ["B"]);
        let block = "inductive BroadMotion {B R : Type} (moved : B → R → Prop) (x : B) (r : R) : Prop\n  | intro : moved x r → BroadMotion moved x r";
        assert_eq!(signature_binders(block), ["B", "R", "moved", "x", "r"]);
    }

    #[test]
    fn structure_fields_are_constructor_parameters() {
        let block = "structure CausalityFrame (W B T R : Type) where\n  /-- `CausesIn c x r`: c causes\n  x's being r. -/\n  CausesIn : B → B → R → Prop\n  -- a : comment\n  esse : R\n  PriorSimply DependsForBeing : B → B → Prop";
        assert_eq!(
            structure_fields(block),
            ["CausesIn", "esse", "PriorSimply", "DependsForBeing"]
        );
        assert!(structure_fields("def where_ (x : Nat) : Prop := True").is_empty());
    }

    fn disambiguation(id: &str, term: &str, senses: Value) -> Obj {
        json!({"id": id, "term_label": term, "senses": senses})
            .as_object()
            .cloned()
            .unwrap()
    }

    fn entry(declaration: &str, parameter: &str, arguments: Option<Value>) -> Value {
        let mut value = json!({"declaration": declaration, "parameter": parameter});
        if let Some(arguments) = arguments {
            value["arguments"] = arguments;
        }
        value
    }

    #[test]
    fn reader_maps_senses_and_parameters_both_ways() {
        let d = "TruthCore.A.Dep";
        let first = disambiguation(
            "D1",
            "CAUSE",
            json!([
                {"id": "s1", "label": "CAUSE_1", "definition_id": "d1",
                 "lean_parameters": [entry(d, "CausesIn", None)]},
                {"id": "s2", "label": "CAUSE_2", "definition_id": "d2",
                 "lean_parameters": [entry(d, "CausesIn", Some(json!(["_", "_", "esse"])))]}
            ]),
        );
        let second = disambiguation(
            "D2",
            "DEPENDS",
            json!([{"id": "s3", "label": "DEPENDS_1", "definition_id": "d3",
                     "lean_parameters": [entry(d, "CausesIn", None)]}]),
        );
        let tags = ParameterTags::read([("a.json", &first), ("b.json", &second)]).unwrap();
        assert_eq!(tags.all().len(), 3);
        assert_eq!(
            tags.parameters_of("s2")[0].parameter.arguments,
            ["_", "_", "esse"]
        );
        let bare = TaggedParameter {
            declaration: d.into(),
            parameter: "CausesIn".into(),
            arguments: vec![],
        };
        let senses: Vec<&str> = tags
            .senses_of(&bare)
            .iter()
            .map(|t| t.sense_label.as_str())
            .collect();
        assert_eq!(senses, ["CAUSE_1", "DEPENDS_1"]);
        assert_eq!(tags.in_declaration(d).len(), 3);
        assert_eq!(tags.by_parameter()[&bare], ["s1", "s3"]);
        assert_eq!(bare.display(), "CausesIn in TruthCore.A.Dep");
    }

    #[test]
    fn reader_rejects_conflicts_duplicates_and_bad_shapes() {
        let d = "TruthCore.A.Dep";
        let conflict = disambiguation(
            "D1",
            "CAUSE",
            json!([
                {"id": "s1", "label": "CAUSE_1", "definition_id": "d1",
                 "lean_parameters": [entry(d, "CausesIn", None)]},
                {"id": "s2", "label": "CAUSE_2", "definition_id": "d2",
                 "lean_parameters": [entry(d, "CausesIn", None)]}
            ]),
        );
        let error = ParameterTags::read([("a.json", &conflict)]).err().unwrap();
        assert!(
            error.contains("two senses of CAUSE: CAUSE_1 and CAUSE_2"),
            "{error}"
        );
        // The same term in another record conflicts too.
        let other = disambiguation(
            "D2",
            "CAUSE",
            json!([{"id": "s5", "label": "CAUSE_5", "definition_id": "d5",
                     "lean_parameters": [entry(d, "CausesIn", None)]}]),
        );
        let first = disambiguation(
            "D1",
            "CAUSE",
            json!([{"id": "s1", "label": "CAUSE_1", "definition_id": "d1",
                     "lean_parameters": [entry(d, "CausesIn", None)]}]),
        );
        assert!(ParameterTags::read([("a.json", &first), ("b.json", &other)]).is_err());
        for bad in [
            json!([entry(d, "CausesIn", None), entry(d, "CausesIn", None)]),
            json!([entry("Other.Dep", "CausesIn", None)]),
            json!([entry(d, "Causes In", None)]),
            json!([entry(d, "CausesIn", Some(json!(["_", "_"])))]),
            json!([entry(d, "CausesIn", Some(json!(["", "x"])))]),
            json!([{"declaration": d, "parameter": "C", "sense": "x"}]),
            json!([]),
        ] {
            let record = disambiguation(
                "D1",
                "CAUSE",
                json!([{"id": "s1", "label": "CAUSE_1", "definition_id": "d1",
                         "lean_parameters": bad}]),
            );
            assert!(ParameterTags::read([("a.json", &record)]).is_err());
        }
    }

    #[test]
    fn validate_reads_the_lean_signature() {
        let root =
            std::env::temp_dir().join(format!("truth-parameter-tags-{}", std::process::id()));
        std::fs::create_dir_all(root.join("TruthCore/A")).unwrap();
        std::fs::write(
            root.join("TruthCore/A/B.lean"),
            "module\n\nnamespace TruthCore.A.B\n\n/-- doc -/\ndef Dep (CausesIn : Nat → Nat → Prop) (esse : Nat)\n    (D : Nat → Prop) : Prop :=\n  ∀ x, CausesIn x esse → D x\n\nend TruthCore.A.B\n",
        )
        .unwrap();
        let record = |parameter: Value| {
            disambiguation(
                "D1",
                "CAUSE",
                json!([{"id": "s1", "label": "CAUSE_1", "definition_id": "d1",
                         "lean_parameters": [parameter]}]),
            )
        };
        let ok = record(entry(
            "TruthCore.A.B.Dep",
            "CausesIn",
            Some(json!(["_", "esse"])),
        ));
        assert_eq!(validate(&root, [("a.json", &ok)]).unwrap().all().len(), 1);
        for (bad, message) in [
            (entry("TruthCore.A.Dep", "CausesIn", None), "was not found"),
            (
                entry("TruthCore.A.B.Dep", "Causes", None),
                "is not a binder",
            ),
            (
                entry("TruthCore.A.B.Dep", "CausesIn", Some(json!(["_", "x"]))),
                "fixed argument x",
            ),
        ] {
            let error = validate(&root, [("a.json", &record(bad))]).err().unwrap();
            assert!(error.contains(message), "{error}");
        }
        let constant = record(entry(
            "TruthCore.A.B.Dep",
            "CausesIn",
            Some(json!(["_", "TruthCore.A.B.esse"])),
        ));
        assert!(validate(&root, [("a.json", &constant)]).is_ok());
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn neutral_markers_read_and_refuse_conflicts_and_bad_shapes() {
        let d = "TruthCore.A.Dep";
        let neutral = |entries: Value| {
            json!({"id": "D1", "term_label": "CAUSE", "senses": [
                {"id": "s1", "label": "CAUSE_1", "definition_id": "d1",
                 "lean_parameters": [entry(d, "CausesIn", Some(json!(["_", "esse"])))]}],
                "neutral_parameters": entries})
            .as_object()
            .cloned()
            .unwrap()
        };
        let ok = neutral(json!([{"declaration": d, "parameter": "S", "reason": "member set"}]));
        let read = read_neutral([("a.json", &ok)]).unwrap();
        assert_eq!(read.len(), 1);
        assert_eq!(read[0].term, "CAUSE");
        assert_eq!(read[0].display(), "S in TruthCore.A.Dep");
        // Tagged with a sense of the same term (any arguments) and neutral: error.
        let both = neutral(json!([{"declaration": d, "parameter": "CausesIn", "reason": "x"}]));
        let error = read_neutral([("a.json", &both)]).err().unwrap();
        assert!(error.contains("both tagged with CAUSE_1"), "{error}");
        // A tag of another term does not conflict.
        let other = disambiguation(
            "D2",
            "DEPENDS",
            json!([{"id": "s3", "label": "DEPENDS_1", "definition_id": "d3",
                     "lean_parameters": [entry(d, "S", None)]}]),
        );
        assert!(read_neutral([("a.json", &ok), ("b.json", &other)]).is_ok());
        for bad in [
            json!([]),
            json!([{"declaration": d, "parameter": "S"}]),
            json!([{"declaration": d, "parameter": "S", "reason": "  "}]),
            json!([{"declaration": "Other.Dep", "parameter": "S", "reason": "r"}]),
            json!([{"declaration": d, "parameter": "S", "reason": "r", "sense": "x"}]),
            json!([{"declaration": d, "parameter": "S", "reason": "r"},
                   {"declaration": d, "parameter": "S", "reason": "again"}]),
        ] {
            assert!(read_neutral([("a.json", &neutral(bad))]).is_err());
        }
    }

    #[test]
    fn validate_neutral_needs_an_explicit_prop_binder_with_fresh_data() {
        let root =
            std::env::temp_dir().join(format!("truth-neutral-markers-{}", std::process::id()));
        std::fs::create_dir_all(root.join("TruthCore/A")).unwrap();
        std::fs::write(
            root.join("TruthCore/A/B.lean"),
            "module\n\nnamespace TruthCore.A.B\n\ndef Dep (S : Nat → Prop) (n : Nat) : Prop :=\n  S n\n\nend TruthCore.A.B\n",
        )
        .unwrap();
        let record = |parameter: &str| {
            json!({"id": "D1", "term_label": "CAUSE", "senses": [],
                   "neutral_parameters": [{"declaration": "TruthCore.A.B.Dep",
                                           "parameter": parameter, "reason": "data"}]})
            .as_object()
            .cloned()
            .unwrap()
        };
        let mut reach = crate::senses::inclusions::Reach::default();
        reach.binders.insert("S".into());
        let fresh: HashMap<String, crate::senses::inclusions::Reach> =
            [("TruthCore.A.B.Dep".to_owned(), reach)].into();
        assert!(validate_neutral(&root, [("a.json", &record("S"))], &fresh).is_ok());
        let error = validate_neutral(&root, [("a.json", &record("n"))], &fresh)
            .err()
            .unwrap();
        assert!(
            error.contains("not an explicit Prop-valued binder"),
            "{error}"
        );
        let error = validate_neutral(&root, [("a.json", &record("X"))], &fresh)
            .err()
            .unwrap();
        assert!(error.contains("is not a binder"), "{error}");
        let error = validate_neutral(&root, [("a.json", &record("S"))], &HashMap::new())
            .err()
            .unwrap();
        assert!(error.contains("no fresh entry"), "{error}");
        std::fs::remove_dir_all(&root).unwrap();
    }
}
