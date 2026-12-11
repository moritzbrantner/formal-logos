//! Command-line dispatch: one module per subcommand, found through
//! [`COMMANDS`].
//!
//! [`args::parse`] reads every shared option in token order, as before the
//! split, so option errors keep their precedence. The first positional
//! argument names the command; its `run` receives the parsed options and the
//! remaining positional operands, checks which options apply, and returns the
//! JSON value and text that [`main`] prints. Adding a command is one new
//! module plus one [`COMMANDS`] line (see `truth/README.md`).

use serde_json::{Value, json};
use std::{collections::BTreeSet, ffi::OsString, path::Path, process::ExitCode};
use truth::{
    Corpus,
    identity::{Aliases, Unresolved},
};

mod args;
mod attribution_check;
mod bind_check;
mod bottlenecks;
mod bridge_experiments;
mod bridges;
mod brief;
mod check;
mod configuration_report;
mod configurations;
mod connectivity;
mod context;
mod countermodel;
mod currentness;
mod definitional_refutations;
mod definitions;
mod discover;
mod dossier;
mod evidence;
mod frontier;
mod frontier_diff;
mod ids;
mod index;
mod inspect;
mod issues;
mod lean_reuse;
mod lexicon;
mod models;
mod next;
mod next_steps;
mod orphans;
mod prove_sweep;
mod related;
mod research;
mod reuse_claims;
mod reviews;
mod semantics;
mod senses;
mod sort_lists;
mod status;
mod strength;
mod structure;
mod support_graph;
mod synthesis;
mod territory;
mod thickness;
mod tree;
mod type_lints;
mod unused_premises;
mod workers;

pub use args::{Accepts, Args};

pub const HELP: &str = "Usage: truth [--root PATH] [--json] status
       truth [--root PATH] [--json] check
       truth [--root PATH] [--json] inspect ID
       truth [--root PATH] [--json] thickness [--queue | --base REV] [--frontier-root STATEMENT]
       truth [--root PATH] [--json] frontier [--reaching-root] [--routes] [--frontier-root STATEMENT] [--fixture FILE]
       truth [--root PATH] [--json] frontier-diff --base REV [--head REV] [--frontier-root STATEMENT]
       truth [--root PATH] [--json] orphans [--frontier-root STATEMENT] [--by module|family [--all] | --senses | --standings | --base REV [--gate]]
       truth [--root PATH] [--json] connectivity [--frontier-root STATEMENT] [--list-isolated N | --base REV]
       truth [--root PATH] [--json] bridges --constants FILE (--queue-file FILE | --target ID)...
             [--targets N] [--top K] [--pool M]
       truth [--root PATH] [--json] related STATEMENT [--limit N]
       truth [--root PATH] [--json] dossier (STATEMENT | --all) [--frontier-json FILE] [--limit N]
             [--issues-from FILE] [--downstream]
       truth [--root PATH] [--json] context TARGET [--frontier-json FILE] [--limit N] [--related N]
             [--proof-use | --proof-use-json FILE]
       truth [--root PATH] [--json] reviews (check | TARGET...) [--limit N]
       truth [--root PATH] [--json] reuse-claims --base REV [--head REV]
       truth [--root PATH] [--json] evidence TARGET [--issues-from FILE] [--limit N]
       Research retrieval commands accept --full-evidence for complete node content and all edges.
       A record target is a uuid, an unambiguous prefix of one (8 or more hex digits), a legacy id or a label.
       truth [--root PATH] [--json] issues --from FILE [--for ID]
       truth [--root PATH] [--json] brief (TARGET | '#ISSUE' | --question TEXT | --assessments-for ID,ID,...) [--issues-from FILE] [--limit N]
             [--frontier-json FILE] [--frontier-root STATEMENT] [--downstream]
       truth [--root PATH] [--json] novelty (TEXT | --statement STATEMENT) [--issues-from FILE] [--limit N]
             [--frontier-json FILE] [--frontier-root STATEMENT]
       truth [--root PATH] [--json] currentness [--frontier-root STATEMENT] [--limit N]
       truth [--root PATH] [--json] next
       truth [--root PATH] [--json] next-steps [--frontier-root STATEMENT]
       truth [--root PATH] [--json] arguments
       truth [--root PATH] [--json] results
       truth [--root PATH] [--json] synthesis [STATEMENT | ARGUMENT | RESULT | --question TEXT] [--limit N]
             [--without STATEMENT]... [--compare-premises]
       truth [--root PATH] [--json] support-graph [STATEMENT ...]
       truth [--root PATH] [--json] sort-lists
       truth [--root PATH] [--json] lexicon (show WORD | untraced | coverage | check [--base REV] | bootstrap | allowlist | ratchet --base REV) [--limit N] [--write]
       truth [--root PATH] [--json] definitions (status [--limit N] | refresh [--write] [--lean-json FILE]
             [--print-lean-input] | allowlist [--write] | ratchet --base REV)
       truth [--root PATH] [--json] configurations [--registered] [--case ID] [--seed STATEMENT] [--premise STATEMENT]...
       truth [--root PATH] [--json] configuration-report (--output PATH | --check PATH | --build-input)
       truth [--root PATH] [--json] models [--check STATEMENT | --argument ARGUMENT] [--premise STATEMENT]... [--verify]
       truth [--root PATH] [--json] territory [--frontier-root STATEMENT] [--max-atoms N]
       truth [--root PATH] [--json] bind-check [--result RESULT]... [--affected --base REV [--head REV]]
             [--lean-json FILE] [--print-lean-input]
       truth [--root PATH] [--json] structure STATEMENT [--unfold DECLARATION]... [--extractor-json FILE]
       truth [--root PATH] [--json] structure-report [--output FILE] [--build-input | --check-input]
             [--extractor-json FILE]
       truth [--root PATH] [--json] strength-comparisons [COMPARISON] [--registered]
       truth [--root PATH] [--json] strength-report [--output FILE] [--build-input | --check-input]
       truth [--root PATH] [--json] unused-premises [--strict] [--exemptions FILE] [--frontier-root STATEMENT]
             [--bind-json FILE] [--usage-json FILE]
       truth [--root PATH] [--json] definitional-refutations [--exemptions FILE] [--bind-json FILE --usage-json FILE]
             [--frontier-root STATEMENT]
       truth [--root PATH] [--json] type-lints [--base REV]
       truth [--root PATH] [--json] lean-reuse --review [--usage-json FILE]
       truth [--root PATH] [--json] tree STATEMENT [--down N] [--up N] [--budget N]
             [--materialize-edge KEY]
       truth [--root PATH] [--json] tree --out-dir DIR STATEMENT... [--down N] [--up N] [--budget N]
       truth [--root PATH] [--json] attribution-check --base REV [--materialize] [--max-chars N]
       truth [--root PATH] [--json] index (build | search WORDS [--limit N] | show ID | duplicates [notes [check]] | summary
             | parity | export PATH | bundle --case ID [--premise STATEMENT]...
             | compare --case ID [--left STATEMENT]... [--right STATEMENT]...)
       truth [--root PATH] [--json] senses (report [--write] | allowlist [--write] | ratchet --base REV | triage [--term LABEL] [--argument ID])
       truth [--root PATH] [--json] semantics TARGET [--frontier-root STATEMENT] [--limit N]
       truth [--root PATH] [--json] semantics [--premise STATEMENT]... --conclusion STATEMENT
             [--definition DEF]... [--bridge STATEMENT[@SENSE,SENSE]]... [--strict]
       truth [--root PATH] [--json] bridge-experiments RESULT --profile-module MODULE [--limit N]
             [--frontier-root STATEMENT]
       truth [--root PATH] [--json] countermodel THEOREM [--omit HYP]... [--all] [--size N]
             [--module MODULE] [--no-check]
       truth [--root PATH] [--json] prove-sweep [--theorem NAME]... [--module MODULE]... [--heartbeats N]
             [--batch N]
       truth [--root PATH] [--json] discover (--target STATEMENT | --targets open-root|next-tests)...
             [--module PREFIX]... [--premise STATEMENT]... [--limit N]
             [--premise-pool closed|proved|all] [--candidates N]
             [--heartbeats N] [--batch N] [--jobs N] [--zipperposition PATH] [--write-spec PATH]
             [--bind-by-name] [--explain-retrieval]
       truth [--root PATH] [--json] workers [--authored-only-by MODEL] [--open] [--frontier-root STATEMENT]
       truth [--root PATH] [--json] bottlenecks [--stage N]... [--min-arguments N] [--min-routes N] [--limit N]
             [--authored-only-by MODEL] [--frontier-root STATEMENT]

An ID, STATEMENT, TARGET or --target may be a uuid, a legacy id (STMT-...) or a label.
dossier and context compute the frontier in-process, or read it from FILE, written by
`truth --json frontier [--frontier-root STATEMENT]` on the same checkout.
frontier --fixture reads a JSON object of statements, arguments, results, relations, claims,
inferences and transcription_flags (FILE, or - for stdin) instead of the checkout at --root.
issues and dossier --issues-from read an offline `gh issue list --json
number,title,body,url,comments` snapshot; truth never calls GitHub. brief and novelty
--issues-from also take `{\"captured_at\": ISO, \"items\": [...]}` with closed issues and PRs.";

/// An error: exit code and the JSON error object (`code`, `message`, ...).
pub type Failure = (u8, Value);

/// A command's output: the `--json` value and the text printed without
/// `--json` (`None` prints nothing).
pub type Output = Result<(Value, Option<String>), Failure>;

/// One subcommand.
pub struct Command {
    /// The first positional argument that selects it.
    pub name: &'static str,
    /// Runs it with the parsed options and the positional operands after
    /// `name`; it rejects the options that do not apply to it.
    pub run: fn(&Args, &[&str]) -> Output,
}

/// Every subcommand. A new command adds its module and one line here.
pub const COMMANDS: &[Command] = &[
    status::COMMAND,
    check::COMMAND,
    inspect::COMMAND,
    thickness::COMMAND,
    frontier::COMMAND,
    frontier_diff::COMMAND,
    orphans::COMMAND,
    connectivity::COMMAND,
    bridges::COMMAND,
    related::COMMAND,
    dossier::COMMAND,
    context::COMMAND,
    reviews::COMMAND,
    reuse_claims::COMMAND,
    issues::COMMAND,
    evidence::COMMAND,
    brief::BRIEF,
    brief::NOVELTY,
    currentness::COMMAND,
    next::COMMAND,
    next_steps::COMMAND,
    ids::ARGUMENTS,
    ids::RESULTS,
    sort_lists::COMMAND,
    lexicon::COMMAND,
    definitions::COMMAND,
    configurations::COMMAND,
    configuration_report::COMMAND,
    models::COMMAND,
    territory::COMMAND,
    bind_check::COMMAND,
    structure::STRUCTURE,
    structure::REPORT,
    support_graph::COMMAND,
    synthesis::COMMAND,
    strength::COMPARISONS,
    strength::REPORT,
    unused_premises::COMMAND,
    definitional_refutations::COMMAND,
    type_lints::COMMAND,
    lean_reuse::COMMAND,
    attribution_check::COMMAND,
    tree::COMMAND,
    index::COMMAND,
    senses::COMMAND,
    semantics::COMMAND,
    bridge_experiments::COMMAND,
    countermodel::COMMAND,
    prove_sweep::COMMAND,
    discover::COMMAND,
    workers::COMMAND,
    bottlenecks::COMMAND,
];

/// Parses `args` and runs the command it names.
pub fn run(args: &[OsString]) -> Output {
    let args = args::parse(args)?;
    let positional: Vec<&str> = args.positional.iter().map(String::as_str).collect();
    match positional.split_first() {
        Some((name, operands)) => match COMMANDS.iter().find(|command| command.name == *name) {
            Some(command) if args.bind.flags && command.name != "bind-check" => Err(usage(
                "--result, --affected, --lean-json and --print-lean-input apply only to bind-check",
            )),
            Some(command)
                if args.structure.flags
                    && !command.name.starts_with("structure")
                    && command.name != "strength-report"
                    && command.name != "configuration-report" =>
            {
                Err(usage(
                    "--unfold, --output, --build-input, --check-input and --extractor-json apply only to structure, structure-report, strength-report and configuration-report",
                ))
            }
            Some(command)
                if args.recorded_exporters.is_some() && !command.name.starts_with("strength-") =>
            {
                Err(usage(
                    "--recorded-exporters applies only to strength-comparisons and strength-report",
                ))
            }
            Some(command)
                if !args.proof.given().is_empty()
                    && ![
                        "unused-premises",
                        "lean-reuse",
                        "context",
                        "semantics",
                        "definitional-refutations",
                    ]
                    .contains(&command.name) =>
            {
                Err(usage(
                    "--strict, --exemptions, --bind-json, --usage-json, --review, --proof-use and \
                     --proof-use-json apply only to unused-premises, definitional-refutations, lean-reuse, context and semantics (--strict)",
                ))
            }
            Some(command) if args.attribution.flags && command.name != "attribution-check" => Err(
                usage("--materialize and --max-chars apply only to attribution-check"),
            ),
            Some(command) if args.tree.flags && command.name != "tree" => Err(usage(
                "--down, --up, --budget, --out-dir and --materialize-edge apply only to tree",
            )),
            Some(command) if args.index.flags && command.name != "index" => {
                Err(usage("--left and --right apply only to index compare"))
            }
            Some(command)
                if args.brief.flags
                    && !["brief", "novelty", "synthesis"].contains(&command.name) =>
            {
                Err(usage(
                    "--question, --assessments-for and --statement apply only to brief, novelty and synthesis (--question)",
                ))
            }
            Some(command)
                if command.name != "synthesis"
                    && (!args.without.is_empty() || args.compare_premises) =>
            {
                Err(usage(
                    "--without and --compare-premises apply only to synthesis",
                ))
            }
            Some(command)
                if args.workers.flags
                    && !(command.name == "workers"
                        || (command.name == "bottlenecks" && !args.workers.open)) =>
            {
                Err(usage(
                    "--authored-only-by applies only to workers and bottlenecks; --open only to workers",
                ))
            }
            Some(command) if args.list_isolated.is_some() && command.name != "connectivity" => {
                Err(usage("--list-isolated applies only to connectivity"))
            }
            Some(command) if args.gate && command.name != "orphans" => {
                Err(usage("--gate applies only to orphans --base"))
            }
            Some(command) if args.bottlenecks.flags && command.name != "bottlenecks" => Err(usage(
                "--stage, --min-arguments and --min-routes apply only to bottlenecks",
            )),
            Some(command) if args.semantics.flags && command.name != "semantics" => Err(usage(
                "--conclusion, --definition and --bridge apply only to semantics",
            )),
            Some(command)
                if args.profile_module.is_some() && command.name != "bridge-experiments" =>
            {
                Err(usage("--profile-module applies only to bridge-experiments"))
            }
            Some(command) if args.countermodel.flags && command.name != "countermodel" => Err(
                usage("--omit, --size and --no-check apply only to countermodel"),
            ),
            Some(command) if args.discover.flags && command.name != "discover" => Err(usage(
                "--targets SELECTOR, --premise-pool, --candidates, --zipperposition, --jobs, --write-spec, --bind-by-name and --explain-retrieval apply only to discover",
            )),
            Some(command)
                if args.sweep.flags
                    && !(command.name == "prove-sweep"
                        || (command.name == "discover" && args.sweep.theorems.is_empty())) =>
            {
                Err(usage(
                    "--theorem applies only to prove-sweep; --heartbeats and --batch only to prove-sweep and discover",
                ))
            }
            Some(command)
                if !args.modules.is_empty()
                    && !["countermodel", "prove-sweep", "discover"].contains(&command.name) =>
            {
                Err(usage(
                    "--module applies only to countermodel, prove-sweep and discover",
                ))
            }
            Some(command)
                if args.full_evidence
                    && ![
                        "evidence", "brief", "novelty", "context", "dossier", "related",
                    ]
                    .contains(&command.name) =>
            {
                Err(usage(
                    "--full-evidence applies only to research retrieval commands",
                ))
            }
            Some(command) if args.downstream && !["brief", "dossier"].contains(&command.name) => {
                Err(usage("--downstream applies only to dossier and brief"))
            }
            Some(command) => (command.run)(&args, operands),
            None => Err(args.shape_error()),
        },
        None => Err(args.shape_error()),
    }
}

/// The process entry point: `--help`, then the command, printed as JSON on
/// `--json` and as text otherwise; errors go to stderr with their exit code.
pub fn main(args: &[OsString]) -> ExitCode {
    if matches!(args, [arg] if arg == "--help" || arg == "-h") {
        println!("{HELP}");
        return ExitCode::SUCCESS;
    }
    // `truth COMMAND --help`: the usage lines of that command.
    if args.iter().any(|arg| arg == "--help") {
        let command = args
            .iter()
            .filter_map(|arg| arg.to_str())
            .find(|arg| COMMANDS.iter().any(|command| command.name == *arg));
        println!("{}", command.map_or_else(|| HELP.to_owned(), command_help));
        return ExitCode::SUCCESS;
    }
    let machine = args.iter().any(|arg| arg == "--json");
    match run(args) {
        Ok((output, text)) => {
            if machine {
                println!("{output}");
            } else if let Some(text) = text {
                // `check` text: stderr part, then the stdout summary.
                if let Some(rest) = text.strip_prefix('\u{0}') {
                    let (stderr, stdout) = rest.split_once('\u{0}').unwrap_or((rest, ""));
                    if !stderr.is_empty() {
                        eprintln!("{stderr}");
                    }
                    println!("{stdout}");
                } else {
                    println!("{text}");
                }
            }
            ExitCode::SUCCESS
        }
        Err((code, error)) if error["code"] == "raw_output" => {
            print!("{}", error["stdout"].as_str().unwrap_or_default());
            eprint!("{}", error["stderr"].as_str().unwrap_or_default());
            ExitCode::from(code)
        }
        Err((code, error)) => {
            if machine {
                eprintln!("{}", json!({"schema_version":1,"error":error}));
            } else if error["stdout"] == true {
                // A Python report that prints its outcome to stdout and
                // exits nonzero (`next` without candidates).
                println!("{}", error["message"].as_str().unwrap_or_default());
            } else if error["code"] == "corpus_error" {
                eprintln!(
                    "corpus error: {}",
                    error["message"].as_str().unwrap_or_default()
                );
            } else if let Some(path) = error["path"].as_str() {
                eprintln!(
                    "truth: {path}: {}",
                    error["message"].as_str().unwrap_or_default()
                );
            } else {
                eprintln!("truth: {}", error["message"].as_str().unwrap_or_default());
            }
            ExitCode::from(code)
        }
    }
}

/// The [`HELP`] entries of one command (each with its continuation lines),
/// or all of [`HELP`] when none names it.
fn command_help(name: &str) -> String {
    let mut out: Vec<String> = Vec::new();
    let mut keep = false;
    for line in HELP.lines() {
        let body = line.trim_start();
        if body.starts_with("truth ") || body.starts_with("Usage: truth ") {
            keep = body.contains(&format!("[--json] {name} "))
                || body.ends_with(&format!("[--json] {name}"));
            if keep {
                out.push(format!("Usage: {}", body.trim_start_matches("Usage: ")));
            }
        } else if keep && line.starts_with("             ") {
            out.push(line.to_owned());
        }
    }
    if out.is_empty() {
        HELP.to_owned()
    } else {
        out.join("\n")
    }
}

/// A command whose stdout must be byte-identical to Python's in both modes
/// (`bind-check`'s sorted, indented JSON and its text) and whose exit code
/// may be nonzero on success: `main` prints `stdout` exactly and exits `code`.
pub fn raw(code: u8, stdout: String) -> Failure {
    (code, json!({"code": "raw_output", "stdout": stdout}))
}

/// [`raw`] with `stderr` printed exactly after `stdout` (a Python report
/// that prints its findings to stdout and its failures to stderr).
pub fn raw_with_stderr(code: u8, stdout: String, stderr: String) -> Failure {
    (
        code,
        json!({"code": "raw_output", "stdout": stdout, "stderr": stderr}),
    )
}

/// A Python `CorpusError`: `corpus error: …`, exit code 2.
pub fn corpus_error(message: String) -> Failure {
    (2, json!({"code": "corpus_error", "message": message}))
}

pub fn usage(message: impl Into<String>) -> Failure {
    (2, json!({"code":"usage", "message": message.into()}))
}

pub fn unknown(message: &str) -> Failure {
    (3, json!({"code":"unknown_id", "message":message}))
}

pub fn invalid_target(message: &str) -> Failure {
    (2, json!({"code":"invalid_target", "message":message}))
}

pub fn input_error(path: &str, message: String) -> Failure {
    (
        1,
        json!({"code":"invalid_input", "path":path, "message":message}),
    )
}

pub fn read_json(path: &str) -> Result<Value, Failure> {
    let bytes = std::fs::read(path).map_err(|error| {
        (
            1,
            json!({"code":"read_error", "path":path, "message":error.to_string()}),
        )
    })?;
    serde_json::from_slice(&bytes).map_err(|error| {
        (
            1,
            json!({"code":"invalid_json", "path":path, "message":error.to_string()}),
        )
    })
}

/// `value` as a JSON object with the corpus `input_identity` added.
pub fn with_identity(value: impl serde::Serialize, corpus: &Corpus) -> Value {
    let mut value = serde_json::to_value(value).unwrap_or(Value::Null);
    if let Some(object) = value.as_object_mut() {
        object.insert("input_identity".into(), json!(corpus.input_identity()));
    }
    value
}

/// Adds the note sections that explicitly mention one of `ids` (#952) to a
/// research view: `note_mentions` in the JSON and a final text block of at
/// most `limit` entries. Python has no note index, so the field and the
/// block are Rust only (the parity tests remove them).
pub fn with_note_mentions(
    args: &Args,
    corpus: &Corpus,
    ids: &[&str],
    value: &mut Value,
    text: &mut String,
    limit: usize,
) -> Result<(), Failure> {
    let lookup = truth::notes::Lookup::of_corpus(corpus);
    let ids = ids.iter().copied().collect();
    let found = truth::notes::mentioning(&args.root, &lookup, &ids)
        .map_err(|message| input_error(truth::notes::DIRECTORY, message))?;
    let block = truth::notes::format_mentions(&found, limit);
    // Always `TEXT\n\nNotes…`, so the block can be cut off exactly.
    text.push_str("\n\n");
    text.push_str(block.trim_matches('\n'));
    if let Some(object) = value.as_object_mut() {
        object.insert("note_mentions".into(), json!(found));
    }
    Ok(())
}

/// Adds the committed reviews (`docs/reviews/`, owner direction 2026-12-10)
/// that name one of `ids`, a definition or disambiguation those records
/// link, or a definition those definitions link, to a research view (ranked
/// in that order): `review_mentions` in the JSON and a text block
/// after the notes block (both Rust only; the parity tests remove them with
/// the notes block).
pub fn with_review_mentions(
    args: &Args,
    corpus: &Corpus,
    ids: &[&str],
    value: &mut Value,
    text: &mut String,
    limit: usize,
) -> Result<(), Failure> {
    let mut pairs: Vec<(&str, &str)> = ids.iter().map(|id| (*id, "target")).collect();
    let linked = |id: &str, field: &str| -> Vec<&str> {
        truth::all_kinds()
            .iter()
            .find_map(|kind| corpus.get(kind, id))
            .and_then(|record| record.fields.get(field))
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .collect()
    };
    // Depth 1: what the targets link; depth 2: the definitions those linked
    // definitions link (a definition used only through another one).
    let mut first: Vec<&str> = Vec::new();
    for id in ids {
        for (field, role) in [
            ("definition_ids", "linked definition"),
            ("disambiguation_ids", "linked disambiguation"),
        ] {
            for id in linked(id, field) {
                if !pairs.iter().any(|(seen, _)| *seen == id) {
                    pairs.push((id, role));
                    if field == "definition_ids" {
                        first.push(id);
                    }
                }
            }
        }
    }
    for id in first {
        for id in linked(id, "definition_ids") {
            if !pairs.iter().any(|(seen, _)| *seen == id) {
                pairs.push((id, "via linked definition"));
            }
        }
    }
    let targets = truth::reviews::targets(corpus, &pairs);
    let found = truth::reviews::mentioning(&args.root, &targets)
        .map_err(|message| input_error(truth::reviews::DIRECTORY, message))?;
    text.push_str("\n\n");
    text.push_str(
        truth::reviews::format_mentions(&found, limit, truth::reviews::LINES_PER_FILE)
            .trim_matches('\n'),
    );
    if let Some(object) = value.as_object_mut() {
        object.insert("review_mentions".into(), json!(found));
    }
    Ok(())
}

/// The uuid `token` names (uuid, legacy id, label, case-insensitive label,
/// or an unambiguous uuid prefix of eight or more hex digits), `None` when
/// it names no record; naming several records is an error that lists them.
pub fn resolve(
    aliases: &Aliases,
    token: &str,
    kinds: Option<&[&str]>,
) -> Result<Option<String>, Failure> {
    match resolve_exact(aliases, token, kinds)? {
        Some(id) => Ok(Some(id)),
        None => resolve_prefix(aliases, token, kinds),
    }
}

/// [`resolve`] without the uuid-prefix rule, for a command that gives a
/// prefix its own meaning (`reviews` takes every record it matches).
pub fn resolve_exact(
    aliases: &Aliases,
    token: &str,
    kinds: Option<&[&str]>,
) -> Result<Option<String>, Failure> {
    match aliases.resolve(token, kinds) {
        Ok(id) => Ok(Some(id)),
        Err(Unresolved::Unknown) => Ok(None),
        Err(Unresolved::Ambiguous(candidates)) => {
            Err(ambiguous(aliases, token, &candidates, "pass a uuid"))
        }
    }
}

/// The one record of `kinds` whose uuid starts with `token`.
fn resolve_prefix(
    aliases: &Aliases,
    token: &str,
    kinds: Option<&[&str]>,
) -> Result<Option<String>, Failure> {
    let candidates = aliases.prefix_candidates(token, kinds);
    let ids: BTreeSet<&String> = candidates.iter().map(|(_, id)| id).collect();
    match ids.len() {
        0 => Ok(None),
        1 => Ok(ids.into_iter().next().cloned()),
        _ => Err(ambiguous(
            aliases,
            token,
            &candidates,
            "pass more of the uuid",
        )),
    }
}

fn ambiguous(
    aliases: &Aliases,
    token: &str,
    candidates: &[(String, String)],
    advice: &str,
) -> Failure {
    (
        3,
        json!({"code": "unknown_id", "id": token,
               "message": format!("{token:?} names several records: {}; {advice}",
                                  aliases.describe(candidates)),
               "candidates": candidates.iter()
                   .map(|(kind, id)| json!({"kind": kind, "id": id, "label": aliases.label(id)}))
                   .collect::<Vec<_>>()}),
    )
}

/// A command-line token as the uuid it names, trying `kinds` in order
/// (Python `resolve_id`) and then, over all of them, as a uuid prefix; an
/// unknown token stays as given so the command reports it.
pub fn resolve_in(aliases: &Aliases, token: &str, kinds: &[&str]) -> Result<String, Failure> {
    for kind in kinds {
        if let Some(id) = resolve_exact(aliases, token, Some(&[kind]))? {
            return Ok(id);
        }
    }
    Ok(resolve_prefix(aliases, token, Some(kinds))?.unwrap_or_else(|| token.to_owned()))
}

/// A statement token as its uuid; an unknown token stays as given.
pub fn resolve_statement(aliases: &Aliases, token: &str) -> Result<String, Failure> {
    resolve_in(aliases, token, &["statements"])
}

/// The structurally loaded corpus at `--root`, its aliases and the resolved
/// `--frontier-root`.
pub fn load(args: &Args) -> Result<(Corpus, Aliases, String), Failure> {
    let corpus = Corpus::load(&args.root).map_err(|error| {
        (
            1,
            json!({"code":error.code, "path":error.path, "message":error.message}),
        )
    })?;
    let aliases = corpus.aliases();
    // An explicit root must name a statement: an unknown one would otherwise
    // report an empty frontier that reads as "no change" (#1765). A root is
    // named exactly: the uuid-prefix rule is for retrieval targets only.
    let frontier_root = if args.frontier_root_set() {
        resolve_exact(&aliases, &args.frontier_root, Some(&["statements"]))?.ok_or_else(|| {
            (
                3,
                json!({"code": "unknown_id", "id": args.frontier_root,
                       "message": format!("unknown root statement: {}; pass a uuid, legacy id or label",
                                          args.frontier_root)}),
            )
        })?
    } else {
        resolve_statement(&aliases, &args.frontier_root)?
    };
    Ok((corpus, aliases, frontier_root))
}

/// Validate first: runs the full `truth check` validation (Python
/// `validate()`) on the checkout at `root` and fails as Python's
/// `corpus.py` does on a broken corpus, with its first `corpus error: …`
/// and exit code 2, before a ported report command does its own work.
///
/// Python's `bind-check`, `next`, the ID-list commands, `status`,
/// `thickness`, `frontier` and `dossier --all` call `validate()` first; a
/// Rust port of such a command that must keep that behaviour calls this
/// before [`load`]. Warnings are not printed (Python prints them only for
/// `check`). `next`, `next-steps`, `arguments`, `results`, `territory`,
/// `bind-check` and `unused-premises` call it; the earlier ports perform only
/// the structural load.
pub fn validate_first(root: &Path) -> Result<truth::check::Outcome, Failure> {
    truth::check::check(root)
        .map_err(|message| (2, json!({"code": "corpus_error", "message": message})))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn registry_names_are_unique_and_documented() {
        for (index, command) in COMMANDS.iter().enumerate() {
            assert!(
                COMMANDS[..index]
                    .iter()
                    .all(|other| other.name != command.name),
                "{} registered twice",
                command.name
            );
            assert!(
                HELP.contains(&format!("[--json] {}", command.name)),
                "{} missing from HELP",
                command.name
            );
        }
    }

    #[test]
    fn validate_first_fails_like_python_on_a_broken_corpus() {
        let root =
            std::env::temp_dir().join(format!("truth-validate-first-{}", std::process::id()));
        let statements = root.join("corpus").join("statements");
        std::fs::create_dir_all(&statements).unwrap();
        std::fs::write(statements.join("a.json"), "[]").unwrap();
        let Err((code, error)) = validate_first(&root) else {
            panic!("a broken corpus validated")
        };
        std::fs::remove_dir_all(&root).unwrap();
        assert_eq!(code, 2);
        assert_eq!(error["code"], "corpus_error");
    }
}
