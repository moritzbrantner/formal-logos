//! Rivals refuted by definition: a review worklist (owner question on the
//! coherence of the lexicon, definitions and disambiguations).
//!
//! The most damaging incoherence semantic reviews found by hand was a rival
//! defeated *by definition*: in #2350 the Scotist rival's record linked the
//! adopted potency (POTENCY_1, `CanBe ∧ ¬InAct`), under which "in act and in
//! potency in the same respect" is analytically false, while its Lean type
//! took the independent potency (POTENCY_2). This module finds the two
//! mechanical shapes of that defect.
//!
//! **Definitional refutation.** A verified argument's *effective premises* are
//! its premise and commitment statements minus those whose hypothesis the
//! proof term never uses in any of its results (the exemption file of the
//! strict `unused-premises` gate, or a live `UnusedPremises.lean` join). The
//! *analytic closure* is the least set of statements containing the
//! conclusion of every verified, non-superseded argument whose effective
//! premises all lie in the set: what the encoding proves from its Lean
//! definitions alone (laws built into a structure type count as definitions).
//! A `refutes` or `attacks` relation on a rival statement R
//! is a definitional refutation when its subject is such an argument, or a
//! statement in the closure. A claim subject is source evidence and is not
//! examined.
//!
//! **Sense displacement.** For every refutation (definitional or not): a sense
//! declaration that R's record links but R's own Lean type neither states nor
//! reaches (`corpus/sense-inclusions.json`, `candidates` minus `reached`),
//! while a statement of the refuter (the argument's conclusion and effective
//! premises, or the attacking statement and the effective premises of the
//! arguments concluding it) states it. This is the #2350 shape:
//! the refuter fills R's free binder with a sense R's record names.
//!
//! A hit is a prompt for review, never a failure: a genuinely
//! self-contradictory rival is legitimately refuted by definition (strict
//! self-refutation is a recognized comparative test), and a countermodel
//! against a schema that quantifies over every interpretation legitimately
//! refutes it as a logical principle. Each hit carries the annotations a
//! reviewer needs to classify it: R's `alternative_to` targets, whether R
//! reaches the root, registered models that satisfy or violate R, and
//! whether the refuting argument is a `sense_mixing_control`. A model that
//! satisfies R shows that R's own type is consistent in that interpretation,
//! so a premise-free refutation there must fix some of R's parameters: check
//! that the fixed reading is one R's proponents hold.

use crate::pyfmt::text;
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap};

type Record = Map<String, Value>;
/// The refuting arguments, the statements stating the refutation, whether it
/// is definitional, and its basis.
type Refuter<'a> = (Vec<&'a str>, Vec<&'a str>, bool, Value);

/// The record collections the audit reads.
pub struct Inputs<'a> {
    pub statements: Vec<&'a Record>,
    pub arguments: Vec<&'a Record>,
    pub results: Vec<&'a Record>,
    pub relations: Vec<&'a Record>,
    pub models: Vec<&'a Record>,
    /// `corpus/sense-inclusions.json` `records` (declaration → entry), if any.
    pub sense_inclusions: Option<&'a Map<String, Value>>,
    /// `(result_id, statement_id)` pairs whose hypothesis is unused.
    pub unused: &'a BTreeSet<(String, String)>,
    /// Statements on a path to the frontier root.
    pub reaching_root: &'a BTreeSet<String>,
}

fn ids<'a>(record: &'a Record, field: &str) -> impl Iterator<Item = &'a str> {
    record
        .get(field)
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
}

fn field<'a>(record: &'a Record, name: &str) -> &'a str {
    record.get(name).and_then(Value::as_str).unwrap_or_default()
}

fn truthy(record: &Record, name: &str) -> bool {
    crate::pyfmt::truthy(record.get(name))
}

/// The unused `(result, statement)` pairs from the strict gate's exemption
/// file (`unused_premises::load_exemptions`). CI fails on an unexempted
/// finding or a stale exemption, so on a green revision these are exactly
/// the unused premises.
pub fn unused_from_exemptions(
    exemptions: &crate::unused_premises::Exemptions,
) -> BTreeSet<(String, String)> {
    exemptions.keys().cloned().collect()
}

/// The unused pairs of a live `unused_premises::findings` report.
pub fn unused_from_findings(report: &Value) -> BTreeSet<(String, String)> {
    report["findings"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|finding| (text(&finding["result_id"]), text(&finding["statement_id"])))
        .collect()
}

struct Graph<'a> {
    /// Verified, non-superseded arguments by id, with their effective premises.
    effective: BTreeMap<&'a str, BTreeSet<&'a str>>,
    conclusion: HashMap<&'a str, &'a str>,
    arguments: HashMap<&'a str, &'a Record>,
    statements: HashMap<&'a str, &'a Record>,
}

impl<'a> Graph<'a> {
    fn new(inputs: &Inputs<'a>) -> Self {
        let mut results: HashMap<&str, Vec<&str>> = HashMap::new();
        for result in &inputs.results {
            if matches!(field(result, "status"), "solution-present" | "verified") {
                results
                    .entry(field(result, "argument_id"))
                    .or_default()
                    .push(field(result, "id"));
            }
        }
        let mut effective = BTreeMap::new();
        let mut conclusion = HashMap::new();
        let mut arguments = HashMap::new();
        for argument in &inputs.arguments {
            let id = field(argument, "id");
            arguments.insert(id, *argument);
            let Some(result_ids) = results.get(id) else {
                continue;
            };
            if truthy(argument, "superseded") {
                continue;
            }
            let premises: BTreeSet<&str> = ids(argument, "premise_statement_ids")
                .chain(ids(argument, "commitment_statement_ids"))
                .filter(|premise| {
                    // Unused only when no result of the argument uses it.
                    !result_ids.iter().all(|result| {
                        inputs
                            .unused
                            .contains(&((*result).to_owned(), (*premise).to_owned()))
                    })
                })
                .collect();
            effective.insert(id, premises);
            conclusion.insert(id, field(argument, "conclusion_statement_id"));
        }
        let statements = inputs
            .statements
            .iter()
            .map(|statement| (field(statement, "id"), *statement))
            .collect();
        Self {
            effective,
            conclusion,
            arguments,
            statements,
        }
    }

    /// The analytic closure, with for each statement the argument that first
    /// closed it (deterministic: arguments in id order, rounds to a fixpoint).
    fn closure(&self) -> BTreeMap<&'a str, &'a str> {
        let mut closed: BTreeMap<&str, &str> = BTreeMap::new();
        loop {
            let before = closed.len();
            for (argument, premises) in &self.effective {
                let conclusion = self.conclusion[argument];
                if !closed.contains_key(conclusion)
                    && premises.iter().all(|premise| closed.contains_key(premise))
                {
                    closed.insert(conclusion, argument);
                }
            }
            if closed.len() == before {
                return closed;
            }
        }
    }

    fn label(&self, kind: &str, id: &str) -> String {
        let record = match kind {
            "argument" => self.arguments.get(id),
            _ => self.statements.get(id),
        };
        record
            .map(|r| field(r, "label").to_owned())
            .unwrap_or_default()
    }
}

/// Sense constants the statement's type states (`direct`), and the linked
/// ones it neither states nor reaches through a stated sense's definition
/// (`candidates` minus `reached`, or minus `direct` in an export without
/// `reached`), from data `truth check` keeps fresh. A sense reached only
/// through another sense's definition (A ⊑ B) is no displacement.
fn senses(inputs: &Inputs, statement: Option<&Record>) -> (BTreeSet<String>, BTreeSet<String>) {
    let entry = statement
        .map(|s| field(s, "lean_declaration"))
        .filter(|declaration| !declaration.is_empty())
        .and_then(|declaration| inputs.sense_inclusions?.get(declaration));
    let Some(entry) = entry.and_then(Value::as_object) else {
        return (BTreeSet::new(), BTreeSet::new());
    };
    let list = |name: &str| -> BTreeSet<String> { ids(entry, name).map(str::to_owned).collect() };
    let direct = list("direct");
    let reached = if entry.contains_key("reached") {
        list("reached")
    } else {
        direct.clone()
    };
    let unstated = list("candidates")
        .difference(&reached)
        .filter(|sense| !direct.contains(*sense))
        .cloned()
        .collect();
    (direct, unstated)
}

/// Effective premises with the argument that closes each (null when open).
fn premise_entries<'a>(
    graph: &Graph<'a>,
    closure: &BTreeMap<&'a str, &'a str>,
    premises: impl Iterator<Item = &'a str>,
) -> Vec<Value> {
    premises
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|p| {
            json!({
                "statement_id": p,
                "label": graph.label("statement", p),
                "closed_by": closure.get(p),
            })
        })
        .collect()
}

/// Runs the audit; the report is a worklist, never a verdict.
pub fn report(inputs: &Inputs) -> Value {
    let graph = Graph::new(inputs);
    let closure = graph.closure();
    let mut alternatives: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for relation in &inputs.relations {
        if field(relation, "predicate") == "alternative_to" {
            alternatives
                .entry(field(relation, "subject_id"))
                .or_default()
                .insert(field(relation, "object_id"));
        }
    }
    let mut model_values: BTreeMap<&str, BTreeMap<&str, BTreeSet<&str>>> = BTreeMap::new();
    for model in &inputs.models {
        for evaluation in model
            .get("evaluations")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(Value::as_object)
        {
            model_values
                .entry(field(evaluation, "statement_id"))
                .or_default()
                .entry(field(evaluation, "value"))
                .or_default()
                .insert(field(model, "id"));
        }
    }

    let mut hits = Vec::new();
    let mut examined = 0usize;
    let mut claims = 0usize;
    for relation in &inputs.relations {
        let predicate = field(relation, "predicate");
        if !matches!(predicate, "refutes" | "attacks")
            || field(relation, "object_kind") != "statement"
        {
            continue;
        }
        let rival = field(relation, "object_id");
        let subject = field(relation, "subject_id");
        // The refuting arguments and the statements stating the refutation.
        let (refuters, stating, definitional, basis): Refuter = match field(
            relation,
            "subject_kind",
        ) {
            "argument" => {
                let Some(premises) = graph.effective.get(subject) else {
                    continue; // unverified or superseded: no standing
                };
                let analytic = premises.iter().all(|p| closure.contains_key(p));
                let mut stating = vec![graph.conclusion[subject]];
                stating.extend(premises.iter().copied());
                let basis = json!({
                    "effective_premises": premise_entries(&graph, &closure, premises.iter().copied()),
                });
                (vec![subject], stating, analytic, basis)
            }
            "statement" => {
                let concluding: Vec<&str> = graph
                    .effective
                    .keys()
                    .copied()
                    .filter(|a| graph.conclusion[a] == subject)
                    .collect();
                // The statement and the effective premises of every
                // verified argument concluding it, as for an argument.
                let mut stating = vec![subject];
                for argument in &concluding {
                    stating.extend(graph.effective[argument].iter().copied());
                }
                let basis = json!({
                    "closed_by": closure.get(subject),
                    "effective_premises": premise_entries(
                        &graph,
                        &closure,
                        concluding.iter().flat_map(|a| graph.effective[a].iter().copied()),
                    ),
                });
                (concluding, stating, closure.contains_key(subject), basis)
            }
            _ => {
                claims += 1;
                continue;
            }
        };
        examined += 1;
        let (rival_direct, rival_unstated) = senses(inputs, graph.statements.get(rival).copied());
        let mut displaced = BTreeSet::new();
        for statement in &stating {
            let (direct, _) = senses(inputs, graph.statements.get(statement).copied());
            displaced.extend(direct.intersection(&rival_unstated).cloned());
        }
        if !definitional && displaced.is_empty() {
            continue;
        }
        let premise_free = match field(relation, "subject_kind") {
            "argument" => graph.effective[subject].is_empty(),
            // Some verified argument concludes the statement from nothing.
            _ => refuters
                .iter()
                .any(|argument| graph.effective[argument].is_empty()),
        };
        let mut signals = Vec::new();
        if definitional {
            signals.push(if premise_free {
                "premise_free_refutation"
            } else {
                "analytic_premises_refutation"
            });
        }
        if !displaced.is_empty() {
            signals.push("sense_displacement");
        }
        let models = model_values.get(rival);
        let model_ids = |value: &str| -> Vec<&str> {
            models
                .and_then(|m| m.get(value))
                .map(|set| set.iter().copied().collect())
                .unwrap_or_default()
        };
        hits.push(json!({
            "relation_id": field(relation, "id"),
            "predicate": predicate,
            "signals": signals,
            "rival": {
                "statement_id": rival,
                "label": graph.label("statement", rival),
                "lean_declaration": graph.statements.get(rival).map(|s| field(s, "lean_declaration")),
                "reaches_root": inputs.reaching_root.contains(rival),
                "alternative_to": alternatives.get(rival).map(|set| set.iter().collect::<Vec<_>>()).unwrap_or_default(),
                "satisfied_by_models": model_ids("satisfies"),
                "violated_by_models": model_ids("violates"),
                "states_senses": rival_direct,
                "links_unstated_senses": rival_unstated,
            },
            "refuter": {
                "kind": field(relation, "subject_kind"),
                "id": subject,
                "label": graph.label(field(relation, "subject_kind"), subject),
                "arguments": refuters,
                "sense_mixing_control": refuters.iter().any(|a| graph.arguments.get(a).is_some_and(|r| truthy(r, "sense_mixing_control"))),
                "basis": basis,
            },
            "displaced_senses": displaced,
        }));
    }
    hits.sort_by_key(|hit| (text(&hit["rival"]["label"]), text(&hit["relation_id"])));
    let count = |signal: &str| {
        hits.iter()
            .filter(|hit| {
                hit["signals"]
                    .as_array()
                    .is_some_and(|s| s.contains(&json!(signal)))
            })
            .count()
    };
    json!({
        "summary": {
            "refutations_examined": examined,
            "claim_refutations_not_examined": claims,
            "analytic_closure": closure.len(),
            "premise_free_refutation": count("premise_free_refutation"),
            "analytic_premises_refutation": count("analytic_premises_refutation"),
            "sense_displacement": count("sense_displacement"),
        },
        "hits": hits,
        "warnings": if inputs.sense_inclusions.is_none() {
            vec![
                "corpus/sense-inclusions.json is missing or unreadable: sense displacement was not checked",
            ]
        } else {
            vec![]
        },
    })
}

fn short(id: &str) -> &str {
    id.get(..8).unwrap_or(id)
}

/// The text worklist.
pub fn format(report: &Value) -> String {
    let summary = &report["summary"];
    let mut lines = vec![
        format!(
            "definitional-refutations: {} refutes/attacks relations examined ({} claim subjects not examined); \
             analytic closure {} statements",
            summary["refutations_examined"],
            summary["claim_refutations_not_examined"],
            summary["analytic_closure"]
        ),
        format!(
            "  premise-free refutation {}, analytic-premises refutation {}, sense displacement {}",
            summary["premise_free_refutation"],
            summary["analytic_premises_refutation"],
            summary["sense_displacement"]
        ),
        "  A hit is a review prompt, not a defect: classify it as genuine incoherence of the rival, \
         a sense mismatch (strawman encoding) or other (docs: truth/README.md)."
            .to_owned(),
    ];
    for warning in report["warnings"].as_array().into_iter().flatten() {
        lines.push(format!("  warning: {}", text(warning)));
    }
    for hit in report["hits"].as_array().into_iter().flatten() {
        let rival = &hit["rival"];
        let refuter = &hit["refuter"];
        let signals: Vec<String> = hit["signals"]
            .as_array()
            .into_iter()
            .flatten()
            .map(text)
            .collect();
        lines.push(String::new());
        lines.push(format!(
            "- {} [{}] {} {}",
            short(&text(&rival["statement_id"])),
            signals.join(", "),
            hit["predicate"].as_str().unwrap_or_default(),
            text(&rival["label"])
        ));
        lines.push(format!(
            "    by {} {}: {}{}",
            text(&refuter["kind"]),
            short(&text(&refuter["id"])),
            text(&refuter["label"]),
            if refuter["sense_mixing_control"] == true {
                " (sense_mixing_control)"
            } else {
                ""
            }
        ));
        let premises: Vec<String> = refuter["basis"]["effective_premises"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|p| match p["closed_by"].as_str() {
                Some(argument) => format!(
                    "{} (closed by {})",
                    short(&text(&p["statement_id"])),
                    short(argument)
                ),
                None => format!("{} (open)", short(&text(&p["statement_id"]))),
            })
            .collect();
        if !premises.is_empty() {
            lines.push(format!("    effective premises: {}", premises.join(", ")));
        }
        let mut notes = Vec::new();
        if rival["reaches_root"] == true {
            notes.push("reaches root".to_owned());
        }
        for (key, name) in [
            ("satisfied_by_models", "satisfied by model"),
            ("violated_by_models", "violated by model"),
        ] {
            let models: Vec<String> = rival[key]
                .as_array()
                .into_iter()
                .flatten()
                .map(|m| short(&text(m)).to_owned())
                .collect();
            if !models.is_empty() {
                notes.push(format!("{name} {}", models.join(", ")));
            }
        }
        if !notes.is_empty() {
            lines.push(format!("    rival: {}", notes.join("; ")));
        }
        let displaced: Vec<String> = hit["displaced_senses"]
            .as_array()
            .into_iter()
            .flatten()
            .map(text)
            .collect();
        if !displaced.is_empty() {
            lines.push(format!(
                "    linked by the rival, stated by the refuter, not by the rival: {}",
                displaced.join(", ")
            ));
        }
    }
    lines.join("\n") + "\n"
}

#[cfg(test)]
mod tests {
    use super::*;

    fn obj(value: Value) -> Record {
        value.as_object().unwrap().clone()
    }

    /// Statements, arguments, results, relations, models and sense inclusions.
    type Fixture = (
        Vec<Record>,
        Vec<Record>,
        Vec<Record>,
        Vec<Record>,
        Vec<Record>,
        Map<String, Value>,
    );

    fn fixture() -> Fixture {
        let statements = ["R", "S", "C", "D", "P", "Q", "N", "E", "U"]
            .iter()
            .map(|id| obj(json!({"id": id, "label": format!("label {id}"), "lean_declaration": format!("M.{id}")})))
            .collect();
        let argument = |id: &str, premises: Value, conclusion: &str| {
            obj(
                json!({"id": id, "label": id, "premise_statement_ids": premises, "conclusion_statement_id": conclusion}),
            )
        };
        let arguments = vec![
            // D is proved from nothing; C from D (analytic premises).
            argument("aD", json!([]), "D"),
            argument("aC", json!(["D"]), "C"),
            // N needs the open premise P, but P is unused in its result.
            argument("aN", json!(["P"]), "N"),
            // S needs the open premise Q (used).
            argument("aS", json!(["Q"]), "S"),
            // An unverified premise-free argument carries no standing.
            argument("aU", json!([]), "S"),
            // U is concluded from the open premise E, which states Adopted.
            argument("aE", json!(["E"]), "U"),
        ];
        let results = ["aD", "aC", "aN", "aS", "aE"]
            .iter()
            .map(|a| {
                obj(json!({"id": format!("r{a}"), "argument_id": a, "status": "solution-present"}))
            })
            .collect();
        let relation = |id: &str, kind: &str, subject: &str, predicate: &str, object: &str| {
            obj(
                json!({"id": id, "subject_kind": kind, "subject_id": subject, "predicate": predicate,
                       "object_kind": "statement", "object_id": object}),
            )
        };
        let relations = vec![
            relation("1", "argument", "aC", "refutes", "R"),
            relation("2", "argument", "aN", "attacks", "R"),
            relation("3", "argument", "aS", "refutes", "R"),
            relation("4", "statement", "D", "attacks", "R"),
            relation("5", "claim", "k", "attacks", "R"),
            relation("6", "argument", "aU", "refutes", "R"),
            relation("7", "statement", "R", "alternative_to", "T"),
            relation("8", "statement", "U", "attacks", "R"),
        ];
        let models = vec![obj(
            json!({"id": "m", "evaluations": [{"statement_id": "R", "value": "satisfies"}]}),
        )];
        let inclusions = obj(json!({
            "M.R": {"candidates": ["Adopted", "Free", "Base"], "direct": ["Free"], "reached": ["Free", "Base"]},
            "M.S": {"candidates": ["Adopted", "Base"], "direct": ["Adopted", "Base"]},
            "M.E": {"candidates": ["Adopted"], "direct": ["Adopted"]},
        }));
        (
            statements, arguments, results, relations, models, inclusions,
        )
    }

    #[test]
    fn finds_definitional_refutations_and_sense_displacement() {
        let (statements, arguments, results, relations, models, inclusions) = fixture();
        let unused = BTreeSet::from([("raN".to_owned(), "P".to_owned())]);
        let reaching = BTreeSet::from(["R".to_owned()]);
        let inputs = Inputs {
            statements: statements.iter().collect(),
            arguments: arguments.iter().collect(),
            results: results.iter().collect(),
            relations: relations.iter().collect(),
            models: models.iter().collect(),
            sense_inclusions: Some(&inclusions),
            unused: &unused,
            reaching_root: &reaching,
        };
        let report = report(&inputs);
        assert_eq!(report["summary"]["refutations_examined"], 5);
        assert_eq!(report["summary"]["claim_refutations_not_examined"], 1);
        // D, C and N are analytic; S needs Q.
        assert_eq!(report["summary"]["analytic_closure"], 3);
        let by_relation: BTreeMap<String, &Value> = report["hits"]
            .as_array()
            .unwrap()
            .iter()
            .map(|hit| (text(&hit["relation_id"]), hit))
            .collect();
        assert_eq!(
            by_relation.keys().cloned().collect::<Vec<_>>(),
            ["1", "2", "3", "4", "8"]
        );
        assert_eq!(
            by_relation["1"]["signals"],
            json!(["analytic_premises_refutation"])
        );
        assert_eq!(
            by_relation["2"]["signals"],
            json!(["premise_free_refutation"])
        );
        assert_eq!(
            by_relation["4"]["signals"],
            json!(["premise_free_refutation"])
        );
        // aS needs Q, so it is listed only for the displaced sense.
        assert_eq!(by_relation["3"]["signals"], json!(["sense_displacement"]));
        assert_eq!(by_relation["3"]["displaced_senses"], json!(["Adopted"]));
        let rival = &by_relation["1"]["rival"];
        assert_eq!(rival["satisfied_by_models"], json!(["m"]));
        assert_eq!(rival["alternative_to"], json!(["T"]));
        assert_eq!(rival["reaches_root"], true);
        let text = format(&report);
        assert!(text.contains(
            "premise-free refutation 2, analytic-premises refutation 1, sense displacement 2"
        ));
        assert!(
            text.contains("linked by the rival, stated by the refuter, not by the rival: Adopted")
        );
        // Open premises of a non-definitional hit are never called analytic.
        assert!(text.contains("effective premises: Q (open)"));
        assert!(text.contains("effective premises: D (closed by aD)"));
        assert!(!text.contains("analytic premises"));
        // A statement subject reads the premises of the argument concluding it.
        assert_eq!(by_relation["8"]["signals"], json!(["sense_displacement"]));
        assert_eq!(report["warnings"], json!([]));
    }

    #[test]
    fn a_premise_used_by_one_result_stays_effective() {
        let (statements, mut arguments, mut results, relations, models, _inclusions) = fixture();
        arguments.retain(|a| field(a, "id") != "aU");
        results.push(obj(
            json!({"id": "raN2", "argument_id": "aN", "status": "solution-present"}),
        ));
        let unused = BTreeSet::from([("raN".to_owned(), "P".to_owned())]);
        let reaching = BTreeSet::new();
        let inputs = Inputs {
            statements: statements.iter().collect(),
            arguments: arguments.iter().collect(),
            results: results.iter().collect(),
            relations: relations.iter().collect(),
            models: models.iter().collect(),
            sense_inclusions: None,
            unused: &unused,
            reaching_root: &reaching,
        };
        let report = report(&inputs);
        assert_eq!(report["summary"]["analytic_closure"], 2);
        // Without the inclusions file, displacement is reported as unchecked.
        assert_eq!(report["warnings"].as_array().unwrap().len(), 1);
        assert!(format(&report).contains("warning: corpus/sense-inclusions.json"));
        assert!(
            !report["hits"]
                .as_array()
                .unwrap()
                .iter()
                .any(|hit| hit["relation_id"] == "2")
        );
    }
}
