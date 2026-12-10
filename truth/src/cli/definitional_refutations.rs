//! `truth definitional-refutations [--exemptions FILE] [--bind-json FILE
//! --usage-json FILE] [--frontier-root STATEMENT]`: the review worklist of
//! rivals refuted by definition and refutations that displace a rival's
//! linked sense (`truth::definitional_refutations`). Offline by default: the
//! unused premises are those of the strict `unused-premises` gate's
//! exemption file. Given saved `bind-check --json` and
//! `scripts/UnusedPremises.lean` outputs, it joins them live as
//! `unused-premises` does. Always exits 0 on a readable corpus: a hit is a
//! prompt for review, not a failure.

use super::{Accepts, Args, Command, Failure, Output, corpus_error, load, research};
use serde_json::{Value, json};
use std::{
    collections::{BTreeSet, HashSet},
    path::Path,
};
use truth::{definitional_refutations as audit, unused_premises};

pub const COMMAND: Command = Command {
    name: "definitional-refutations",
    run,
};

fn saved(path: &str) -> Result<Value, Failure> {
    let bytes = std::fs::read(path)
        .map_err(|error| corpus_error(format!("cannot read {path}: {error}")))?;
    serde_json::from_slice(&bytes)
        .map_err(|error| corpus_error(format!("{path}: invalid JSON: {error}")))
}

fn run(args: &Args, operands: &[&str]) -> Output {
    let accepts = Accepts {
        frontier_root: true,
        ..Accepts::default()
    };
    args.simple(operands, 0, false, accepts)?;
    let proof = &args.proof;
    proof.only(
        "definitional-refutations",
        &["--exemptions", "--bind-json", "--usage-json"],
    )?;
    let (corpus, aliases, frontier_root) = load(args)?;
    let unused: BTreeSet<(String, String)> = match (&proof.bind_json, &proof.usage_json) {
        (Some(bind), Some(usage)) => {
            let entries = match saved(bind)?.get("results") {
                Some(Value::Array(entries)) => entries.clone(),
                _ => {
                    return Err(corpus_error(format!(
                        "{bind}: a saved `bind-check --json` report needs a `results` list"
                    )));
                }
            };
            let Value::Array(usage) = saved(usage)? else {
                return Err(corpus_error(format!(
                    "{usage}: a saved {} output must be a JSON array",
                    unused_premises::UNUSED_TOOL
                )));
            };
            audit::unused_from_findings(&unused_premises::findings(
                &entries,
                &usage,
                &HashSet::new(),
            ))
        }
        (None, None) => {
            let path = match &proof.exemptions {
                Some(path) => Path::new(path).to_owned(),
                None => args.root.join(unused_premises::EXEMPTIONS),
            };
            audit::unused_from_exemptions(
                &unused_premises::load_exemptions(&path).map_err(corpus_error)?,
            )
        }
        _ => {
            return Err(super::usage(
                "definitional-refutations: --bind-json and --usage-json go together",
            ));
        }
    };
    let view = research::frontier_view(args, &corpus, &frontier_root)?;
    let inclusions = std::fs::read(args.root.join("corpus/sense-inclusions.json"))
        .ok()
        .and_then(|bytes| serde_json::from_slice::<Value>(&bytes).ok());
    let inputs = audit::Inputs {
        statements: corpus.records("statements"),
        arguments: corpus.records("arguments"),
        results: corpus.records("results"),
        relations: corpus.records("relations"),
        models: corpus.records("models"),
        sense_inclusions: inclusions
            .as_ref()
            .and_then(|value| value.get("records"))
            .and_then(Value::as_object),
        unused: &unused,
        reaching_root: &view.reaching_root_statements,
    };
    let mut report = audit::report(&inputs);
    report["frontier_root"] = json!(frontier_root);
    report["input_identity"] = json!(corpus.input_identity());
    // Earlier review findings (docs/reviews) on the listed rivals and
    // relations, so a triage starts from the previous one.
    let mut ids: Vec<String> = Vec::new();
    for hit in report["hits"].as_array().into_iter().flatten() {
        for id in [&hit["rival"]["statement_id"], &hit["relation_id"]] {
            if let Some(id) = id.as_str().filter(|id| !ids.iter().any(|seen| seen == id)) {
                ids.push(id.to_owned());
            }
        }
    }
    let pairs: Vec<(&str, &str)> = ids.iter().map(|id| (id.as_str(), "target")).collect();
    let found = truth::reviews::mentioning(&args.root, &truth::reviews::targets(&corpus, &pairs))
        .map_err(corpus_error)?;
    let mut text = audit::format(&report);
    text.push_str("\n\n");
    text.push_str(truth::reviews::format_mentions(&found, 6, 2).trim_matches('\n'));
    text.push('\n');
    report["review_mentions"] = json!(found);
    let text = aliases.humanize(&text);
    Ok((report, Some(text)))
}
