//! `truth senses (report | allowlist | ratchet --base REV | parameters) [--write]`: Python
//! `scripts/sense_index.py report|allowlist|ratchet` (#954 B6).
//!
//! - `report [--write]` — the arguments that mix senses of one term without a
//!   sense bridge, as the generated `docs/notes/sense-index-migration.md`
//!   (printed, or written with `--write`); `--json` prints the mixing entries
//!   and the senses without a distinct Lean declaration; `--base REV` adds the
//!   declaration-only re-points since REV (#2297, `repoints` in `--json`) and
//!   fails when a sense uuid changed its definition;
//! - `allowlist [--write]` — regenerate `corpus/sense-index-allowlist.json`,
//!   or fail when it is stale;
//! - `ratchet --base REV` — fail when the allowlist gained an entry since REV
//!   (#1233), or when a sense retired since REV cites no issue or decision
//!   entry (#1376); an entry that only renames a sense retired as
//!   `duplicate_of` to its target is a permitted relabel, listed under the
//!   retirement (#2222); list entries that no longer fail and can be removed;
//!   list each declaration-only re-point since REV with its old and new
//!   declarations and the arguments whose mixing it removes, and fail when a
//!   sense uuid changed its `definition_id` (retire and append, #2297);
//!   list each argument superseded since REV (#2342) with its premise
//!   changes, and fail when its reference is malformed or names a missing
//!   decision entry; an entry that only carries a superseded argument's base
//!   entry over to its successor is a permitted transfer, listed under it;
//! - `parameters` — the authored parameter-level sense tags (#1784,
//!   `truth::parameter_tags`), by sense; `--json` lists every tag;
//! - `neutral` — the `neutral_parameters` markers (#2352: binders that
//!   express no sense of a term) with their reasons, then the candidates:
//!   for each unbridged mixing, the untagged, unmarked `Prop`-valued binders
//!   that alone keep an unreached linked sense used (to tag with the sense
//!   they express, or to mark neutral after reading; nothing is inferred);
//!   `--json` lists both;
//! - `inclusions [--write]` — run `scripts/SenseInclusions.lean` (after
//!   `lake build`) and regenerate `corpus/sense-inclusions.json`, the sense
//!   declarations defined from other senses of their disambiguation (#2212),
//!   or fail when the committed file differs;
//! - `triage [--term LABEL] [--argument ID]` — a proposed fix class for
//!   every allowlist entry (#2352, `truth::senses::triage`): over-link,
//!   control, compound split, sense bridge, per-sense split or research, with evidence and confidence; proposals only, nothing is
//!   written. Text prints the summary (and the entries when filtered);
//!   `--json` prints everything.

use super::{Accepts, Args, Command, Output, corpus_error, load, raw, raw_with_stderr, usage};
use serde_json::{Value, json};
use std::fs;
use truth::parameter_tags::ParameterTags;
use truth::senses::{self, ALLOWLIST, NOTE};

pub const COMMAND: Command = Command {
    name: "senses",
    run,
};

const USAGE: &str = "usage: truth senses (report [--write | --base REV] | allowlist [--write] | ratchet --base REV | parameters | neutral | inclusions [--write] | triage [--term LABEL] [--argument ID])";

fn failure(message: impl Into<String>) -> super::Failure {
    (
        1,
        json!({"code": "senses_error", "message": message.into()}),
    )
}

fn entries_text(entries: &[Vec<String>]) -> Vec<String> {
    entries.iter().map(|entry| entry.join(" / ")).collect()
}

/// `senses parameters`: the authored parameter-level sense tags (#1784),
/// grouped by sense. An untagged parameter is unknown, not "no sense".
fn parameters(args: &Args, corpus: &truth::Corpus) -> Output {
    if args.write {
        return Err(usage("--write does not apply to senses parameters"));
    }
    let tags = ParameterTags::from_corpus(corpus).map_err(failure)?;
    if args.machine {
        return Ok((json!({"schema_version": 1, "tags": tags.all()}), None));
    }
    let mut text = String::new();
    let mut current = "";
    for tag in tags.all() {
        if tag.sense_id != current {
            current = &tag.sense_id;
            text.push_str(&format!(
                "{} [{}]\n",
                tag.sense_label,
                &tag.sense_id[..8.min(tag.sense_id.len())]
            ));
        }
        text.push_str(&format!("  {}\n", tag.parameter.display()));
    }
    text.push_str(&format!(
        "{} parameter tag(s); untagged parameters are unknown\n",
        tags.all().len()
    ));
    Err(raw(0, text))
}

/// `senses neutral`: the neutral markers and the binder candidates (#2352).
fn neutral(args: &Args, corpus: &truth::Corpus) -> Output {
    if args.write {
        return Err(usage("--write does not apply to senses neutral"));
    }
    let disambiguations = corpus.entries("disambiguations");
    let markers = truth::parameter_tags::read_neutral(
        disambiguations
            .iter()
            .map(|record| (record.path.as_str(), &record.fields)),
    )
    .map_err(failure)?;
    let candidates = senses::binder_candidates(&args.root, corpus).map_err(failure)?;
    // The mechanical check of each marker's fillings (#2380).
    let checks = senses::neutral_checks(&args.root, corpus).map_err(failure)?;
    let status = |marker: &truth::parameter_tags::NeutralParameter| {
        checks
            .get(&(
                marker.term.clone(),
                marker.declaration.clone(),
                marker.parameter.clone(),
            ))
            .cloned()
            .unwrap_or_else(|| Err("not checked".to_owned()))
    };
    // Review prompt (#2378 challenge, P2-b): a binder named like one of the
    // term's sense declarations or tagged parameters. A name decides
    // nothing; it only asks the reviewer to read that binder first.
    let mut names: std::collections::HashMap<String, std::collections::BTreeSet<String>> =
        std::collections::HashMap::new();
    for record in &disambiguations {
        let term = record
            .fields
            .get("term_label")
            .and_then(Value::as_str)
            .unwrap_or_default();
        let entry = names.entry(term.to_owned()).or_default();
        for sense in truth::senses::active_senses(&record.fields) {
            if let Some(decl) = sense.get("lean_declaration").and_then(Value::as_str) {
                entry.insert(decl.rsplit('.').next().unwrap_or(decl).to_owned());
            }
            for tag in sense
                .get("lean_parameters")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
            {
                if let Some(parameter) = tag.get("parameter").and_then(Value::as_str) {
                    entry.insert(parameter.to_owned());
                }
            }
        }
    }
    let matches =
        |term: &str, binder: &str| names.get(term).is_some_and(|known| known.contains(binder));
    let prompts: Vec<Value> = markers
        .iter()
        .filter(|marker| matches(&marker.term, &marker.parameter))
        .map(|marker| json!({"term": marker.term, "declaration": marker.declaration, "binder": marker.parameter, "marked": true}))
        .chain(candidates.iter().flat_map(|candidate| {
            candidate
                .binders
                .iter()
                .filter(|binder| matches(&candidate.term, binder))
                .map(|binder| json!({"term": candidate.term, "declaration": candidate.declaration, "binder": binder, "marked": false}))
                .collect::<Vec<_>>()
        }))
        .collect();
    if args.machine {
        let checked: Vec<Value> = markers
            .iter()
            .map(|marker| {
                let outcome = status(marker);
                json!({"term": marker.term, "declaration": marker.declaration,
                       "parameter": marker.parameter, "counts": outcome.is_ok(),
                       "reason": outcome.err()})
            })
            .collect();
        return Ok((
            json!({"schema_version": 1, "markers": markers, "checks": checked,
                   "candidates": candidates, "name_prompts": prompts}),
            None,
        ));
    }
    let mut text = String::new();
    for marker in &markers {
        text.push_str(&format!(
            "{}: {} expresses no sense: {}\n",
            marker.term,
            marker.display(),
            marker.reason
        ));
        match status(marker) {
            Ok(()) => text.push_str(
                "  counts: every filling in the results that bind the declaration is a theorem variable or reaches no sense declaration of the term beyond the declaration's own type\n",
            ),
            Err(reason) => text.push_str(&format!(
                "  does not count (the binder stays open): {reason}\n"
            )),
        }
        if matches(&marker.term, &marker.parameter) {
            text.push_str(&format!(
                "  warning: {} is named like a sense declaration or tagged parameter of {}; read it before keeping the marker\n",
                marker.parameter, marker.term
            ));
        }
    }
    text.push_str(&format!("{} neutral marker(s)\n", markers.len()));
    for candidate in &candidates {
        text.push_str(&format!(
            "candidate: {} / {}: {} keep(s) {} used in {} ({})\n",
            candidate.argument_id,
            candidate.term,
            candidate.binders.join(", "),
            candidate.senses.join(", "),
            candidate.declaration,
            candidate.statement_id
        ));
        let named: Vec<&String> = candidate
            .binders
            .iter()
            .filter(|binder| matches(&candidate.term, binder))
            .collect();
        if !named.is_empty() {
            text.push_str(&format!(
                "  warning: {} named like a sense declaration or tagged parameter of {} (a review prompt, not a reading)\n",
                named.iter().map(|b| b.as_str()).collect::<Vec<_>>().join(", "),
                candidate.term
            ));
        }
    }
    text.push_str(&format!(
        "{} candidate row(s) (argument, term, statement); {} name prompt(s); a binder is tagged with the sense it expresses, or marked neutral only when it expresses no sense of the term under any filling (docs/corpus-model.md)\n",
        candidates.len(),
        prompts.len()
    ));
    Err(raw(0, text))
}

/// `senses inclusions [--write]`: Lean recomputes the definitional
/// inclusions between senses (#2212); the committed file must match.
fn inclusions(args: &Args, corpus: &truth::Corpus) -> Output {
    use truth::senses::inclusions::{self as inc, FILE};
    let disambiguations = corpus.entries("disambiguations");
    let statements = corpus.entries("statements");
    let arguments = corpus.entries("arguments");
    let results = corpus.entries("results");
    inc::build_up_to_date(&args.root).map_err(failure)?;
    let input = inc::tool_input(&disambiguations, &statements, &arguments, &results);
    let described = inc::run_tool(&args.root, &input).map_err(failure)?;
    let computed = inc::build(
        &args.root,
        &disambiguations,
        &statements,
        &arguments,
        &results,
        &described,
    )
    .map_err(failure)?;
    let text = inc::render(&computed);
    let target = args.root.join(FILE);
    let stale = fs::read_to_string(&target).ok().as_deref() != Some(text.as_str());
    if args.write && stale {
        fs::write(&target, &text).map_err(|error| failure(format!("{FILE}: {error}")))?;
    }
    let pairs: usize = computed
        .inclusions
        .values()
        .map(|inclusion| inclusion.reaches.len())
        .sum();
    let mut summary = format!(
        "{} sense declaration(s) reach {pairs} other sense declaration(s) of their disambiguation; {} statement declaration(s) recorded; fillings of {} neutral marker(s)",
        computed.inclusions.len(),
        computed.records.len(),
        computed.neutral.len()
    );
    for (name, inclusion) in &computed.inclusions {
        for reached in &inclusion.reaches {
            summary.push_str(&format!("\n  {name} ⊑ {reached}"));
        }
    }
    if stale && !args.write {
        let message = format!(
            "{FILE} differs from what Lean reports; run `{}`",
            inc::REGENERATE
        );
        return Err(if args.machine {
            (1, json!({"code": "stale_inclusions", "message": message}))
        } else {
            raw_with_stderr(1, summary + "\n", message + "\n")
        });
    }
    Ok((
        json!({"schema_version": 1, "declarations": computed.inclusions.len(), "pairs": pairs,
               "records": computed.records.len(),
               "changed": stale, "written": args.write && stale}),
        Some(summary),
    ))
}

/// `senses triage`: proposals only (#2352).
fn triage(args: &Args, corpus: &truth::Corpus) -> Output {
    use truth::senses::triage::{LeanFacts, triage};
    if args.write {
        return Err(usage("--write does not apply to senses triage"));
    }
    let configuration = &args.configuration;
    if configuration.case.is_some()
        || configuration.seed.is_some()
        || !configuration.premises.is_empty()
        || configuration.registered
        || configuration.check.is_some()
        || configuration.verify
        || configuration.max_atoms.is_some()
    {
        return Err(usage("senses triage takes only --term and --argument"));
    }
    let allowlist = senses::read_allowlist(&args.root).map_err(corpus_error)?;
    let facts = LeanFacts::load(&args.root, corpus).map_err(failure)?;
    let argument = match configuration.argument.as_deref() {
        Some(given) => Some(
            corpus
                .aliases()
                .resolve(given, Some(&["arguments"]))
                .map_err(|_| usage(format!("unknown or ambiguous argument {given}")))?,
        ),
        None => None,
    };
    let filtered = args.term.is_some() || argument.is_some();
    let result =
        triage(corpus, &allowlist, &facts).filtered(args.term.as_deref(), argument.as_deref());
    if args.machine {
        let mut value = serde_json::to_value(&result).unwrap_or(Value::Null);
        value["schema_version"] = json!(1);
        return Ok((value, None));
    }
    let mut text = result.summary_text(if filtered { usize::MAX } else { 30 });
    if filtered {
        text.push_str(&result.entries_text());
    } else {
        text.push_str(
            "filter with --term LABEL or --argument ID for the entries; --json lists all\n",
        );
    }
    Err(raw(0, text))
}

fn run(args: &Args, operands: &[&str]) -> Output {
    let ratchet = operands.first() == Some(&"ratchet");
    let triage_command = operands.first() == Some(&"triage");
    let report_base = operands.first() == Some(&"report");
    args.reject_research()?;
    if operands.len() != 1 || args.bridge_flags {
        return Err(usage(USAGE));
    }
    args.check_options(Accepts {
        revisions: ratchet || report_base,
        term: triage_command,
        configuration: triage_command,
        ..Accepts::default()
    })?;
    if args.frontier.head.is_some() {
        return Err(usage("senses ratchet and report take --base only"));
    }
    if args.write && report_base && args.frontier.base.is_some() {
        return Err(usage(
            "senses report --write writes the base-independent note; list re-points with --base without --write",
        ));
    }
    if args.write && ratchet {
        return Err(usage(
            "--write applies only to senses report, allowlist and inclusions",
        ));
    }
    let (corpus, _, _) = load(args)?;
    if operands[0] == "parameters" {
        return parameters(args, &corpus);
    }
    if operands[0] == "neutral" {
        return neutral(args, &corpus);
    }
    if operands[0] == "inclusions" {
        return inclusions(args, &corpus);
    }
    if triage_command {
        return triage(args, &corpus);
    }
    let report = senses::report(&args.root, &corpus).map_err(corpus_error)?;
    match operands[0] {
        "report" => {
            // `--base REV`: also the declaration-only re-points since REV
            // (#2297), listed, never counted as progress; a redefined sense
            // uuid is refused (exit 1) after the report is printed.
            let repoints = match args.frontier.base.as_deref() {
                Some(base) => Some((
                    base,
                    senses::repoints::since(&args.root, &corpus, &report.mixing, base)
                        .map_err(failure)?,
                )),
                None => None,
            };
            let refused: Vec<String> = repoints
                .iter()
                .flat_map(|(_, found)| found.refused.iter().map(|refused| refused.message()))
                .collect();
            if let Some((base, found)) = &repoints {
                let mut text = report.text();
                text.push_str(&(found.report_lines(base).join("\n") + "\n"));
                if args.machine {
                    let mut value = serde_json::to_value(&report).unwrap_or(Value::Null);
                    value["schema_version"] = json!(1);
                    value["base"] = json!(base);
                    value["repoints"] = json!(found.repoints);
                    value["refused_repoints"] = json!(found.refused);
                    if refused.is_empty() {
                        return Ok((value, None));
                    }
                    value["code"] = json!("sense_redefined");
                    value["message"] = json!(refused.join("\n"));
                    return Err((1, value));
                }
                if refused.is_empty() {
                    return Err(raw(0, text));
                }
                let stderr: String = refused
                    .iter()
                    .map(|message| format!("senses report: {message}\n"))
                    .collect();
                return Err(raw_with_stderr(1, text, stderr));
            }
            if args.write {
                fs::write(args.root.join(NOTE), report.text())
                    .map_err(|error| failure(format!("{NOTE}: {error}")))?;
                Ok((json!({"schema_version": 1, "written": NOTE}), None))
            } else if args.machine {
                let mut value = serde_json::to_value(&report).unwrap_or(Value::Null);
                value["schema_version"] = json!(1);
                Ok((value, None))
            } else {
                Err(raw(0, report.text()))
            }
        }
        "allowlist" => {
            let data = report.allowlist();
            let text = report.allowlist_text();
            let target = args.root.join(ALLOWLIST);
            let stale = fs::read_to_string(&target).ok().as_deref() != Some(text.as_str());
            if args.write {
                fs::write(&target, &text)
                    .map_err(|error| failure(format!("{ALLOWLIST}: {error}")))?;
            } else if stale {
                let message = format!("{ALLOWLIST} is stale; run with --write");
                return Err(if args.machine {
                    (1, json!({"code": "stale_allowlist", "message": message}))
                } else {
                    raw_with_stderr(1, String::new(), message + "\n")
                });
            }
            let summary = format!(
                "{} allowlisted argument(s), {} allowlisted sense(s) without a distinct Lean declaration",
                data["arguments"].as_object().map_or(0, |map| map.len()),
                data["senses_without_lean_declaration"]
                    .as_array()
                    .map_or(0, Vec::len)
            );
            Ok((
                json!({"schema_version": 1, "allowlist": data, "changed": stale, "written": args.write && stale}),
                Some(summary),
            ))
        }
        "ratchet" => {
            let Some(base) = args.frontier.base.as_deref() else {
                return Err(usage("senses ratchet requires --base REV"));
            };
            let head = senses::read_allowlist(&args.root).map_err(corpus_error)?;
            let outcome =
                senses::ratchet(&args.root, &corpus, &report, &head, base).map_err(failure)?;
            let stale = entries_text(&outcome.stale);
            let added = entries_text(&outcome.added);
            let unreferenced: Vec<&senses::NewlyRetired> = outcome
                .newly_retired
                .iter()
                .filter(|retired| retired.problem.is_some())
                .collect();
            let refused = &outcome.repoints.refused;
            let bad_supersessions: Vec<&truth::supersession::Supersession> = outcome
                .superseded
                .iter()
                .filter(|supersession| supersession.problem.is_some())
                .collect();
            let ok = added.is_empty()
                && unreferenced.is_empty()
                && refused.is_empty()
                && bad_supersessions.is_empty();
            let value = json!({"schema_version": 1, "base": base, "ok": ok,
                               "compared": outcome.compared, "stale": outcome.stale,
                               "added": outcome.added,
                               "relabels": outcome.relabels,
                               "newly_retired": outcome.newly_retired,
                               "repoints": outcome.repoints.repoints,
                               "refused_repoints": refused,
                               "superseded": outcome.superseded,
                               "transfers": outcome.transfers,
                               "new_neutral": outcome.new_neutral,
                               "marked_bindings": outcome.marked_bindings});
            // Every retirement since the base is listed: it removes a sense
            // from the mixing rule, so it is reviewed like allowlist growth.
            // A permitted relabel (#2222) is listed under the retirement that
            // allows it, so CI shows it next to that retirement.
            let relabel_line = |relabel: &senses::Relabel| {
                format!(
                    "  permitted relabel under {} [{}] ({}): {} / {}: {} -> {}\n",
                    relabel.retired_label,
                    relabel.from,
                    relabel.reference,
                    relabel.argument,
                    relabel.term,
                    relabel.from,
                    relabel.to
                )
            };
            let mut stdout: String = outcome
                .newly_retired
                .iter()
                .map(|retired| {
                    let relabels: String = outcome
                        .relabels
                        .iter()
                        .filter(|relabel| relabel.from == retired.id)
                        .map(relabel_line)
                        .collect();
                    format!(
                        "newly retired sense: {} [{}] of {} ({}; {}): {}; linked by {} statement(s); would mix without it: {}\n",
                        retired.label,
                        retired.id,
                        retired.term,
                        retired.category,
                        retired.reference,
                        retired.reason.trim_end_matches('.'),
                        retired.linking_statements,
                        if retired.would_mix.is_empty() {
                            "none".to_owned()
                        } else {
                            retired.would_mix.join(", ")
                        }
                    ) + &relabels
                })
                .collect();
            stdout.extend(
                outcome
                    .relabels
                    .iter()
                    .filter(|relabel| {
                        !outcome
                            .newly_retired
                            .iter()
                            .any(|retired| retired.id == relabel.from)
                    })
                    .map(relabel_line),
            );
            // Every declaration-only re-point since the base (#2297) is
            // listed with the mixings it removes, like a retirement; it is
            // reviewed, not counted as progress.
            if !outcome.repoints.repoints.is_empty() {
                stdout.push_str(&outcome.repoints.heading(base));
                stdout.extend(
                    outcome
                        .repoints
                        .repoints
                        .iter()
                        .map(|repoint| repoint.line()),
                );
            }
            // Every neutral marker since the base (#2352) is listed with the
            // entries it clears; it is reviewed like a retirement.
            for marker in &outcome.new_neutral {
                stdout.push_str(&format!(
                    "new neutral marker: {} in {} for {}: {}; clears or narrows: {}\n",
                    marker.parameter,
                    marker.declaration,
                    marker.term,
                    marker.reason.trim_end_matches('.'),
                    if marker.clears.is_empty() {
                        "none".to_owned()
                    } else {
                        marker.clears.join(", ")
                    }
                ));
            }
            // Every result added or changed since the base that binds a
            // marked declaration is listed with its applications (#2352).
            for binding in &outcome.marked_bindings {
                stdout.push_str(&format!(
                    "binding of a marked declaration: result {} (argument {}) binds {} ({}), marked neutral: {}\n",
                    binding.result_id,
                    binding.argument_id,
                    binding.declaration,
                    binding.statement_id,
                    binding.markers.join(", ")
                ));
                for line in &binding.applications {
                    stdout.push_str(&format!("  {line}\n"));
                }
                if binding.applications.is_empty() {
                    stdout.push_str(
                        "  (no Challenge line names the declaration; read the bound type)\n",
                    );
                }
            }
            // Every supersession since the base (#2342) is listed with its
            // premise changes; it removes an argument from every route and
            // from the mixing rule, so it is reviewed, never counted as
            // progress. A permitted allowlist transfer is listed under it.
            for supersession in &outcome.superseded {
                stdout.push_str(&supersession.line());
                for transfer in outcome
                    .transfers
                    .iter()
                    .filter(|transfer| transfer.from == supersession.argument_id)
                {
                    stdout.push_str(&format!(
                        "  permitted transfer under {} ({}): {} / {}: {} -> {}\n",
                        transfer.from,
                        transfer.reference,
                        transfer.term,
                        transfer.senses.join(", "),
                        transfer.from,
                        transfer.to
                    ));
                }
            }
            stdout.extend(
                stale
                    .iter()
                    .map(|entry| format!("no longer needed, remove from {ALLOWLIST}: {entry}\n")),
            );
            if !outcome.compared {
                stdout.push_str(&format!(
                    "sense ratchet: {ALLOWLIST} is new at {base}; nothing to compare\n"
                ));
            } else if ok {
                let count = stale.len();
                stdout.push_str(&format!(
                    "sense ratchet: ok ({count} removable entr{})\n",
                    if count == 1 { "y" } else { "ies" }
                ));
            }
            if ok {
                return if args.machine {
                    Ok((value, None))
                } else {
                    Err(raw(0, stdout))
                };
            }
            let mut stderr: String = added
                .iter()
                .map(|entry| format!("sense ratchet: entry added to {ALLOWLIST}: {entry}\n"))
                .collect();
            if !added.is_empty() {
                stderr.push_str(
                    "sense ratchet: the legacy allowlists may only shrink (#1233); split the argument per sense, \
                     list a sense bridge, or give the sense its own Lean declaration instead\n",
                );
            }
            for redefined in refused {
                stderr.push_str(&format!("sense ratchet: {}\n", redefined.message()));
            }
            for supersession in &bad_supersessions {
                stderr.push_str(&format!(
                    "sense ratchet: supersession of {} is not accepted: {}\n",
                    supersession.argument_id,
                    supersession.problem.as_deref().unwrap_or_default()
                ));
            }
            for retired in &unreferenced {
                stderr.push_str(&format!(
                    "sense ratchet: newly retired sense {} [{}] is not accepted: {}\n",
                    retired.label,
                    retired.id,
                    retired.problem.as_deref().unwrap_or_default()
                ));
            }
            if args.machine {
                let mut error = value;
                error["code"] = json!("sense_ratchet");
                error["message"] = json!(stderr.trim_end());
                Err((1, error))
            } else {
                Err(raw_with_stderr(1, stdout, stderr))
            }
        }
        _ => Err(usage(USAGE)),
    }
}
