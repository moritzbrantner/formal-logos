//! `truth discover (--target STATEMENT | --targets open-root|next-tests)...
//! [--module PREFIX]... [--premise STATEMENT]...
//! [--premise-pool closed|proved|all] [--candidates N]
//! [--limit N] [--heartbeats N] [--batch N] [--jobs N] [--zipperposition PATH]
//! [--write-spec PATH] [--bind-by-name] [--explain-retrieval]`: Duper search for new implications
//! between corpus propositions (docs/discover.md, [`truth::discover`]).
//! Advisory: it writes no corpus record; `--write-spec` writes a spec draft and
//! a Solution draft. `--bind-by-name` is a ceiling measurement (#2344): every
//! goal is marked as such and none is a discovery, certified or drafted.
//! `--explain-retrieval` ranks each target's candidates, prints the score
//! components and searches nothing.

use super::{Args, Command, Failure, Output, input_error, load, resolve_exact, usage};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    time::{SystemTime, UNIX_EPOCH},
};
use truth::{
    discover::{self, Finding, Kind, Options, Pool, Statement},
    frontier,
};

pub const COMMAND: Command = Command {
    name: "discover",
    run,
};

/// `YYYY-MM-DD` (UTC) of the current time.
fn today() -> String {
    let days = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs() / 86_400) as i64;
    // Howard Hinnant's civil_from_days.
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    format!("{year:04}-{month:02}-{day:02}")
}

/// `specs/discover-causality.toml` -> `TruthCore.Results.Discover.DiscoverCausality`.
pub fn batch_module(spec: &Path) -> String {
    let stem = spec.file_stem().and_then(|s| s.to_str()).unwrap_or("Run");
    let camel: String = stem
        .split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|part| !part.is_empty())
        .map(|part| {
            let mut chars = part.chars();
            chars
                .next()
                .map(|c| c.to_ascii_uppercase().to_string() + chars.as_str())
                .unwrap_or_default()
        })
        .collect();
    let camel = if camel
        .chars()
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic())
    {
        camel
    } else {
        format!("Run{camel}")
    };
    format!("TruthCore.Results.Discover.{camel}")
}

fn names(ids: &[String], statements: &BTreeMap<String, Statement>) -> String {
    ids.iter()
        .map(|id| {
            let label = statements.get(id).map_or(id.as_str(), |s| s.label.as_str());
            format!("{label} [{}]", &id[..id.len().min(8)])
        })
        .collect::<Vec<_>>()
        .join("; ")
}

/// A `--target` or `--premise` token as the statement it names: a uuid,
/// legacy id or label, else a unique uuid prefix (`3273cc64`). An unknown or
/// ambiguous token, or a statement without a Lean declaration, is an error
/// naming the token, never a skipped target.
pub fn resolve_discover_statement(
    aliases: &truth::identity::Aliases,
    corpus: &truth::Corpus,
    flag: &str,
    token: &str,
) -> Result<String, Failure> {
    // Exact first: the prefix rule below keeps its own, flag-naming messages.
    let mut id =
        resolve_exact(aliases, token, Some(&["statements"]))?.unwrap_or_else(|| token.to_owned());
    if corpus.get("statements", &id).is_none() {
        match aliases.ids_with_prefix(token, "statements").as_slice() {
            [one] => id = one.clone(),
            [] => {
                return Err(super::unknown(&format!(
                    "{flag} {token}: no statement has this id, label or id prefix"
                )));
            }
            many => {
                return Err(super::unknown(&format!(
                    "{flag} {token}: the prefix names {} statements ({}); pass more of the uuid",
                    many.len(),
                    many.iter()
                        .map(|id| aliases.show(id))
                        .collect::<Vec<_>>()
                        .join(", ")
                )));
            }
        }
    }
    let declared = corpus
        .get("statements", &id)
        .and_then(|record| {
            record
                .fields
                .get("lean_declaration")
                .and_then(Value::as_str)
        })
        .is_some_and(|declaration| !declaration.trim().is_empty());
    if !declared {
        return Err(usage(format!(
            "{flag} {token}: statement {} has no lean_declaration",
            aliases.show(&id)
        )));
    }
    Ok(id)
}

/// The boundary of a `--bind-by-name` report.
const CEILING_BOUNDARY: &str = "Ceiling measurement (--bind-by-name), not evidence: binders of the same name and type were identified across modules without a sense tag or bridge. A goal closed under that binding measures the prover's reach once binding is solved; it is no discovery, no support option and no certificate, and an unresolved goal is not a refutation.";

fn run(args: &Args, operands: &[&str]) -> Output {
    if !operands.is_empty() || args.research.related.is_some() || args.research.frontier.is_some() {
        return Err(usage(super::HELP));
    }
    let bridge = &args.bridge;
    if bridge.constants.is_some() || bridge.queue.is_some() || bridge.limit.is_some() {
        return Err(usage(
            "discover takes --target and --targets open-root|next-tests",
        ));
    }
    let given = &args.discover;
    let exact = !args.configuration.premises.is_empty();
    if exact && (given.pool.is_some() || given.candidates.is_some()) {
        return Err(usage(
            "--premise selects an exact bundle; --premise-pool and --candidates apply only to ranked retrieval",
        ));
    }
    if given.explain_retrieval && (exact || given.write_spec.is_some() || given.bind_by_name) {
        return Err(usage(
            "--explain-retrieval explains ranked retrieval only: it takes no --premise, --write-spec or --bind-by-name",
        ));
    }
    if given.bind_by_name && given.write_spec.is_some() {
        return Err(usage(
            "--bind-by-name is a ceiling measurement, not evidence: it never writes a spec (--write-spec)",
        ));
    }
    if bridge.targets.is_empty() && given.selectors.is_empty() {
        return Err(usage(
            "discover requires --target STATEMENT or --targets open-root|next-tests",
        ));
    }
    let pool = match &given.pool {
        None => Pool::Closed,
        Some(text) => {
            Pool::parse(text).ok_or_else(|| usage("--premise-pool takes closed, proved or all"))?
        }
    };
    let defaults = Options::default();
    let mut options = Options {
        // Missing bridges over name-identified binders would be bridges
        // between relations the measurement equated: none are searched.
        bridges: !given.bind_by_name,
        heartbeats: args
            .sweep
            .heartbeats
            .map_or(defaults.heartbeats, |h| h as u64),
        candidates: given.candidates.unwrap_or(defaults.candidates),
        pool,
        premises: Vec::new(),
        zipperposition: given
            .zipperposition
            .clone()
            .or_else(|| std::env::var("TRUTH_ZIPPERPOSITION").ok())
            .filter(|p| !p.is_empty()),
        jobs: given.jobs.unwrap_or(defaults.jobs),
        batch: args.sweep.batch.unwrap_or(defaults.batch),
        modules: args.modules.clone(),
        bind_by_name: given.bind_by_name,
        explain_retrieval: given.explain_retrieval,
    };
    if let Some(path) = &options.zipperposition
        && !Path::new(path).is_file()
    {
        return Err(usage(format!("--zipperposition: no executable at {path}")));
    }
    let (corpus, aliases, frontier_root) = load(args)?;
    let report = frontier::current_frontier(&args.root, &corpus, &frontier_root, false, true);
    let mut targets = Vec::new();
    for token in &bridge.targets {
        targets.push(resolve_discover_statement(
            &aliases, &corpus, "--target", token,
        )?);
    }
    for selector in &given.selectors {
        targets.extend(discover::selected_targets(&report, selector).map_err(usage)?);
    }
    let mut seen = BTreeSet::new();
    targets.retain(|id| seen.insert(id.clone()));
    for token in &args.configuration.premises {
        if token.trim().is_empty() {
            return Err(usage("--premise requires a non-empty statement"));
        }
        let id = resolve_discover_statement(&aliases, &corpus, "--premise", token)?;
        if targets.contains(&id) {
            return Err(usage(format!("target is also a premise: {token}")));
        }
        if !options.premises.contains(&id) {
            options.premises.push(id);
        }
    }
    eprintln!("discover: building Duper and the library");
    discover::build(&args.root).map_err(|message| input_error("lake", message))?;
    // `--limit` caps the targets after the module filter.
    let statements = discover::statements(&corpus);
    if !options.modules.is_empty() {
        targets.retain(|id| {
            statements.get(id).is_none_or(|s| {
                options
                    .modules
                    .iter()
                    .any(|m| s.declaration.starts_with(m.as_str()))
            })
        });
    }
    if let Some(limit) = args.research.limit {
        targets.truncate(usize::try_from(limit).unwrap_or(0));
    }
    let progress = |message: &str| eprintln!("discover: {message}");
    let (outcome, statements, vocabulary) =
        discover::discover(&args.root, &corpus, &report, &targets, &options, &progress)
            .map_err(|message| input_error("discover", message))?;
    if options.explain_retrieval {
        return Ok(explain(&options, &outcome, &statements));
    }
    let mut spec_written = None;
    if let Some(spec) = &given.write_spec {
        let chosen: Vec<&Finding> = outcome
            .findings
            .iter()
            .filter(|f| f.kind == Kind::Discovery)
            .collect();
        let path = Path::new(spec);
        let batch = batch_module(path);
        let sense_check = discover::SenseCheck::new(&args.root, &corpus)
            .map_err(|message| input_error("corpus/disambiguations", message))?;
        let spec_text = discover::render_spec(&batch, &chosen, &statements, &sense_check, &today());
        let solution = path.with_extension("Solution.lean");
        let solution_text = discover::render_solution(
            &batch,
            &chosen,
            &statements,
            &vocabulary,
            options.heartbeats,
        );
        fs::write(path, spec_text)
            .and_then(|()| fs::write(&solution, solution_text))
            .map_err(|error| input_error(spec, error.to_string()))?;
        spec_written = Some(
            json!({"spec": spec, "solution": solution.display().to_string(),
                                   "results_module": batch, "arguments": chosen.len()}),
        );
    }
    let count = |kind: Kind| outcome.findings.iter().filter(|f| f.kind == kind).count();
    let mut by_filter: BTreeMap<String, usize> = BTreeMap::new();
    for finding in &outcome.findings {
        let mut seen = BTreeSet::new();
        for (filter, _) in &finding.filters {
            if seen.insert(filter) {
                *by_filter.entry(filter.clone()).or_default() += 1;
            }
        }
    }
    let proved = discover::proved_count(&outcome.findings);
    let minimized = outcome
        .findings
        .iter()
        .filter(|f| {
            f.outcome["deletions"]
                .as_array()
                .is_some_and(|d| d.iter().any(|e| e["outcome"] == "dropped"))
                || f.outcome["closed"]["used"]
                    .as_array()
                    .is_some_and(|used| used.len() < f.trial.premises.len())
        })
        .count();
    let bridges = discover::rank_bridges(&outcome.findings);
    let summary = json!({
        "targets": targets.len(),
        "missing_bridges": bridges.len(),
        "skipped": outcome.skipped.len(),
        "goals": outcome.trials,
        "proved": proved,
        "minimized": minimized,
        "discoveries": count(Kind::Discovery),
        "incompatibilities": count(Kind::Incompatibility),
        "vocabulary_theorems": count(Kind::VocabularyTheorem),
        "filtered": count(Kind::Filtered),
        "filtered_by": by_filter,
        "unresolved": count(Kind::Unresolved),
        "errors": count(Kind::Error),
        "seconds": outcome.seconds,
        "ceiling_measurement": options.bind_by_name,
    });
    let value = json!({
        "options": {
            "heartbeats": options.heartbeats,
            "premise_selection": if exact { "exact" } else { "ranked" },
            "premises": options.premises,
            "candidates": (!exact).then_some(options.candidates),
            "premise_pool": (!exact).then_some(options.pool.name()),
            "zipperposition": options.zipperposition,
            "jobs": options.jobs, "batch": options.batch, "modules": options.modules,
            "bind_by_name": options.bind_by_name,
        },
        "ceiling_measurement": options.bind_by_name,
        "summary": summary,
        "skipped": outcome.skipped.iter().map(|(id, why)| json!({"statement_id": id, "reason": why})).collect::<Vec<_>>(),
        "findings": outcome.findings.iter().map(|f| discover::finding_json(f, &statements)).collect::<Vec<_>>(),
        "missing_bridges": bridges.iter().map(discover::bridge_json).collect::<Vec<_>>(),
        "spec": spec_written,
        "boundary": if options.bind_by_name { CEILING_BOUNDARY } else {
            "Advisory search. Every reported proof was kernel-checked; a discovery is a conditional support option for review, not a corpus record, and an unresolved target is not a refutation."
        },
    });
    Ok((
        value.clone(),
        Some(text(&value, &outcome.findings, &bridges, &statements)),
    ))
}

/// The `--explain-retrieval` report: each target's ranked candidates with the
/// components of their scores. No goal is built or searched.
fn explain(
    options: &Options,
    outcome: &discover::Run,
    statements: &BTreeMap<String, Statement>,
) -> (Value, Option<String>) {
    let show = |id: &str| {
        statements.get(id).map_or_else(
            || json!({"statement_id": id}),
            |s| json!({"statement_id": id, "label": s.label, "lean_declaration": s.declaration}),
        )
    };
    let targets: Vec<Value> = outcome
        .retrieval
        .iter()
        .map(|(target, ranked)| {
            json!({
                "target": show(target),
                "candidates": ranked.iter().enumerate().map(|(rank, c)| {
                    let mut row = show(&c.id);
                    row["rank"] = json!(rank + 1);
                    row["score"] = json!(c.score);
                    row["via"] = json!(c.via);
                    row["explain"] = c.explain.clone();
                    row
                }).collect::<Vec<_>>(),
            })
        })
        .collect();
    let value = json!({
        "options": {
            "candidates": options.candidates,
            "premise_pool": options.pool.name(),
            "modules": options.modules,
            "explain_retrieval": true,
        },
        "retrieval": targets,
        "skipped": outcome.skipped.iter().map(|(id, why)| json!({"statement_id": id, "reason": why})).collect::<Vec<_>>(),
        "boundary": "Retrieval explanation only: a ranking of candidate premises by shared vocabulary and parameter fit. No goal was built or searched; a rank is no evidence of entailment.",
    });
    let mut lines = Vec::new();
    for (target, ranked) in &outcome.retrieval {
        lines.push(format!(
            "target {}",
            names(std::slice::from_ref(target), statements)
        ));
        for (rank, c) in ranked.iter().enumerate() {
            lines.push(format!(
                "  {:>2}. {:.3} {}{}",
                rank + 1,
                c.score,
                names(std::slice::from_ref(&c.id), statements),
                c.via
                    .as_ref()
                    .map_or_else(String::new, |v| format!(" (via {})", &v[..v.len().min(8)]))
            ));
            lines.push(format!("      {}", c.explain));
        }
    }
    for (id, why) in &outcome.skipped {
        lines.push(format!("skipped {id}: {why}"));
    }
    (value, Some(lines.join("\n")))
}

fn text(
    value: &Value,
    findings: &[Finding],
    bridges: &[discover::Bridge],
    statements: &BTreeMap<String, Statement>,
) -> String {
    let mut lines = Vec::new();
    let ceiling = value["ceiling_measurement"] == json!(true);
    if ceiling {
        lines.push(format!(
            "CEILING MEASUREMENT (--bind-by-name): {CEILING_BOUNDARY}"
        ));
    }
    if !bridges.is_empty() {
        lines.push(format!(
            "missing bridges ({}), ranked by targets unlocked; candidate propositions, not premises:",
            bridges.len()
        ));
        for (rank, b) in bridges.iter().enumerate() {
            let targets: Vec<String> = b.targets.iter().cloned().collect();
            lines.push(format!(
                "  {}. {}  [{} -> {}]\n     unlocks {} target(s): {}",
                rank + 1,
                b.text,
                b.from,
                b.to,
                b.targets.len(),
                names(&targets, statements)
            ));
            for note in discover::bridge_notes(b) {
                lines.push(format!("     note: {note}"));
            }
            for qualification in discover::bridge_qualifications(b) {
                lines.push(format!("     only if: {qualification}"));
            }
        }
    }
    for kind in [
        Kind::Discovery,
        Kind::Incompatibility,
        Kind::VocabularyTheorem,
    ] {
        let chosen: Vec<&Finding> = findings.iter().filter(|f| f.kind == kind).collect();
        if chosen.is_empty() {
            continue;
        }
        lines.push(format!("{} ({}):", kind.name(), chosen.len()));
        for f in chosen {
            let target = names(std::slice::from_ref(&f.trial.target), statements);
            lines.push(match kind {
                Kind::Incompatibility => {
                    format!("  jointly inconsistent: {}", names(&f.premises, statements))
                }
                Kind::VocabularyTheorem => format!("  {target} follows from its definitions alone"),
                _ => format!("  {target}\n    from {}", names(&f.premises, statements)),
            });
            for (filter, detail) in &f.filters {
                lines.push(format!("    flag {filter}: {detail}"));
            }
        }
    }
    let filtered: Vec<&Finding> = findings
        .iter()
        .filter(|f| f.kind == Kind::Filtered)
        .collect();
    if !filtered.is_empty() {
        lines.push(format!("filtered ({}):", filtered.len()));
        for f in filtered {
            let reasons: Vec<String> = f.filters.iter().map(|(n, d)| format!("{n}: {d}")).collect();
            lines.push(format!(
                "  {} from {}\n    {}",
                names(std::slice::from_ref(&f.trial.target), statements),
                names(&f.premises, statements),
                reasons.join("; ")
            ));
        }
    }
    let s = &value["summary"];
    lines.push(String::new());
    lines.push(format!(
        "{} targets ({} skipped), {} goals: {} proved, {} minimized; {} discoveries, {} incompatibilities, \
         {} vocabulary theorems, {} filtered {}, {} unresolved, {} errors; {}s",
        s["targets"], s["skipped"], s["goals"], s["proved"], s["minimized"], s["discoveries"],
        s["incompatibilities"], s["vocabulary_theorems"], s["filtered"], s["filtered_by"],
        s["unresolved"], s["errors"], s["seconds"]
    ));
    if let Some(spec) = value["spec"].as_object() {
        lines.push(format!(
            "spec draft: {} and {} ({} arguments)",
            spec["spec"].as_str().unwrap_or_default(),
            spec["solution"].as_str().unwrap_or_default(),
            spec["arguments"]
        ));
    }
    if ceiling {
        lines.push(format!(
            "{} goals closed under bind-by-name: a ceiling measurement, not discoveries.",
            s["proved"]
        ));
    } else {
        lines.push(
            "Advisory: kernel-checked proofs of conditional implications; review before recording. \
             Unresolved is not a refutation."
                .to_owned(),
        );
    }
    lines.join("\n")
}
