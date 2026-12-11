//! `truth context TARGET`: Python `corpus.py context`, the bounded pack for
//! an argument or result. `--proof-use` runs `scripts/LeanReuse.lean` on
//! the argument's result theorems (`--proof-use-json FILE` reads a saved
//! output) and classifies their proof-term references, review only. When
//! `truth bind-check` left a fresh elaborated-type cache, each result also
//! shows its elaborated type and hypothesis binding (#960); otherwise one
//! line says why not. Python has no such section.

use super::{
    Args, Command, Output, corpus_error, invalid_target, lean_reuse, load, research, unknown,
    with_identity, with_note_mentions,
};
use serde_json::Value;
use truth::{context, lean_reuse as reuse, related};

pub const COMMAND: Command = Command {
    name: "context",
    run,
};

/// JSON as the Python command prints it (plus `input_identity` and, #952,
/// `note_mentions`) and
/// byte-identical text.
fn run(args: &Args, operands: &[&str]) -> Output {
    let target = research::operand(args, "context", operands, true)?;
    args.proof
        .only("context", &["--proof-use", "--proof-use-json"])?;
    let (corpus, aliases, frontier_root) = load(args)?;
    let kinds = &["arguments", "results", "statements"];
    let target = research::resolve_target(&aliases, target, kinds)?.unwrap_or_default();
    let argument = context::resolve_target(&corpus, &target).map_err(|error| match error {
        context::TargetError::Unknown(message) => unknown(&message),
        context::TargetError::Ambiguous {
            message,
            candidates,
        } => {
            // Exit 2 as before: callers and truth-mcp read it as "choose one".
            let (code, mut failure) = invalid_target(&aliases.humanize(&message));
            failure["candidates"] = serde_json::json!(candidates);
            (code, failure)
        }
    })?;
    let view = research::frontier_view(args, &corpus, &frontier_root)?;
    let count = args.research.related.unwrap_or(context::DEFAULT_RELATED);
    let mut matches = Vec::new();
    if count != 0 {
        let conclusion = corpus
            .get("arguments", &argument)
            .and_then(|record| record.fields.get("conclusion_statement_id"))
            .and_then(Value::as_str)
            .unwrap_or_default();
        match related::related(&corpus, conclusion, count) {
            Ok(report) => matches = report.matches,
            Err(error) => eprintln!("context: related ranking unavailable: {}", error.message()),
        }
    }
    let proof = &args.proof;
    let proof_uses = if proof.proof_use || proof.proof_use_json.is_some() {
        let expected: Vec<String> = corpus
            .records("results")
            .iter()
            .filter(|result| {
                result.get("argument_id").and_then(Value::as_str) == Some(argument.as_str())
            })
            .filter_map(|result| result.get("theorem").and_then(Value::as_str))
            .map(str::to_owned)
            .collect();
        let rows = lean_reuse::exporter_rows(
            &args.root,
            &corpus,
            proof.proof_use_json.as_deref(),
            Some(&expected),
        )?;
        Some(reuse::usage_map(&rows, &expected).map_err(corpus_error)?)
    } else {
        None
    };
    let mut pack = context::context_pack(
        &args.root,
        &corpus,
        &view,
        &argument,
        &matches,
        proof_uses.as_ref(),
    );
    context::attach_bind_types(&args.root, &corpus, &mut pack);
    let limit = args.research.limit.unwrap_or(context::DEFAULT_LIMIT);
    let mut text = context::format_context(&pack, limit);
    let mut value = with_identity(&pack, &corpus);
    // The argument record's repository path, once, under the title line.
    if let Some(record) = corpus.get("arguments", &argument) {
        value["path"] = serde_json::json!(record.path);
        let at = text.find('\n').unwrap_or(text.len());
        text.insert_str(at, &format!("\n  Record: {}", record.path));
    }
    // Notes naming the argument, one of its results or its conclusion.
    let conclusion = corpus
        .get("arguments", &argument)
        .and_then(|record| record.fields.get("conclusion_statement_id"))
        .and_then(Value::as_str);
    let results: Vec<&str> = corpus
        .records("results")
        .into_iter()
        .filter(|result| {
            result.get("argument_id").and_then(Value::as_str) == Some(argument.as_str())
        })
        .filter_map(|result| result.get("id").and_then(Value::as_str))
        .collect();
    let mut ids = vec![argument.as_str()];
    ids.extend(results);
    ids.extend(conclusion);
    let shown = usize::try_from(limit).unwrap_or(usize::MAX).max(1);
    with_note_mentions(args, &corpus, &ids, &mut value, &mut text, shown)?;
    super::with_review_mentions(args, &corpus, &ids, &mut value, &mut text, shown)?;
    value["evidence_graph"] =
        super::evidence::expansion(args, &corpus, std::slice::from_ref(&argument))?;
    text.push_str(&super::evidence::summary(&value["evidence_graph"], 0));
    Ok((value, Some(aliases.humanize(&text))))
}
