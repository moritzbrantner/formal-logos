//! The shared option parser and the option checks commands share.

use super::{Failure, HELP, usage};
use serde_json::json;
use std::{ffi::OsString, path::PathBuf};
use truth::{bridges, orphans, thickness};

#[derive(Default)]
pub struct BridgeArgs {
    pub constants: Option<String>,
    pub queue: Option<String>,
    pub targets: Vec<String>,
    pub limit: Option<usize>,
    pub options: bridges::Options,
}

#[derive(Default)]
pub struct FrontierArgs {
    pub reaching_root: bool,
    pub routes: bool,
    pub base: Option<String>,
    pub head: Option<String>,
    /// `--fixture FILE` (`frontier`): a JSON fixture of records and
    /// transcription flags instead of the checkout at `--root`; `-` is stdin.
    pub fixture: Option<String>,
}

/// The `bind-check` options.
#[derive(Default)]
pub struct BindArgs {
    /// Whether any of them was given.
    pub flags: bool,
    /// `--result ID`, repeatable.
    pub results: Vec<String>,
    /// `--affected`
    pub affected: bool,
    /// `--lean-json FILE`: a saved `scripts/BindTypes.lean` output.
    pub lean_json: Option<String>,
    /// `--print-lean-input`: print the exporter input and stop.
    pub print_input: bool,
}

/// The `structure` and `structure-report` options.
#[derive(Default)]
pub struct StructureArgs {
    /// Whether any of them was given.
    pub flags: bool,
    /// `--unfold DECLARATION`, repeatable (`structure`).
    pub unfold: Vec<String>,
    /// `--output FILE` (`structure-report`).
    pub output: Option<String>,
    /// `--build-input` (`structure-report`, the default action).
    pub build_input: bool,
    /// `--check-input` (`structure-report`).
    pub check_input: bool,
    /// `--extractor-json FILE`: a saved `scripts/PropositionStructure.lean`
    /// output used instead of running Lean.
    pub extractor_json: Option<String>,
}

/// The options of `unused-premises`, `lean-reuse` and `context --proof-use`
/// (the commands that orchestrate the proof-term exporters).
#[derive(Default)]
pub struct ProofArgs {
    /// `--strict` (`unused-premises`)
    pub strict: bool,
    /// `--review` (`lean-reuse`)
    pub review: bool,
    /// `--proof-use` (`context`)
    pub proof_use: bool,
    /// `--exemptions FILE` (`unused-premises`)
    pub exemptions: Option<String>,
    /// `--bind-json FILE`: a saved `bind-check --json` report (`unused-premises`).
    pub bind_json: Option<String>,
    /// `--usage-json FILE`: a saved exporter output (`unused-premises`, `lean-reuse`).
    pub usage_json: Option<String>,
    /// `--proof-use-json FILE`: a saved `scripts/LeanReuse.lean` output (`context`).
    pub proof_use_json: Option<String>,
}

impl ProofArgs {
    /// The options given, by their command-line names.
    pub fn given(&self) -> Vec<&'static str> {
        [
            ("--strict", self.strict),
            ("--review", self.review),
            ("--proof-use", self.proof_use),
            ("--exemptions", self.exemptions.is_some()),
            ("--bind-json", self.bind_json.is_some()),
            ("--usage-json", self.usage_json.is_some()),
            ("--proof-use-json", self.proof_use_json.is_some()),
        ]
        .into_iter()
        .filter_map(|(name, given)| given.then_some(name))
        .collect()
    }

    /// Rejects the options outside `allowed` that apply to `command`'s siblings.
    pub fn only(&self, command: &str, allowed: &[&str]) -> Result<(), Failure> {
        match self
            .given()
            .into_iter()
            .find(|name| !allowed.contains(name))
        {
            Some(name) => Err(usage(format!("{name} does not apply to {command}"))),
            None => Ok(()),
        }
    }
}

/// The `attribution-check` options.
#[derive(Default)]
pub struct AttributionArgs {
    /// Whether any of them was given.
    pub flags: bool,
    /// `--materialize`: acquire each selected passage (Python
    /// `source_evidence.py materialize`).
    pub materialize: bool,
    /// `--max-chars N`: clip each passage text (0 or less: never).
    pub max_chars: Option<i64>,
}

/// The `tree` options: `--down N`, `--up N` (0 allowed), `--budget N` and
/// `--out-dir DIR` (batch mode: one JSON file per statement operand) and
/// `--materialize-edge KEY`.
#[derive(Default)]
pub struct TreeArgs {
    pub flags: bool,
    pub down: Option<usize>,
    pub up: Option<usize>,
    pub budget: Option<usize>,
    pub out_dir: Option<String>,
    pub materialize_edge: Option<String>,
}

/// The `index compare` options.
#[derive(Default)]
pub struct IndexArgs {
    /// Whether any of them was given.
    pub flags: bool,
    /// `--left STATEMENT`, repeatable.
    pub left: Vec<String>,
    /// `--right STATEMENT`, repeatable.
    pub right: Vec<String>,
}

#[derive(Default)]
pub struct ResearchArgs {
    pub flags: bool,
    pub all: bool,
    pub limit: Option<i64>,
    pub related: Option<i64>,
    pub frontier: Option<String>,
}

/// The options of `configurations`, `models` and `territory`.
#[derive(Default)]
pub struct ConfigurationArgs {
    /// Whether any of them was given.
    pub flags: bool,
    pub case: Option<String>,
    pub seed: Option<String>,
    /// `--premise`, also read by `semantics`, `index` and `discover`.
    pub premises: Vec<String>,
    pub registered: bool,
    /// `models --check`, `--argument` and `--verify` (Lean), and
    /// `configuration-report --check PATH`.
    pub check: Option<String>,
    pub argument: Option<String>,
    pub verify: bool,
    pub max_atoms: Option<i64>,
}

/// `issues --from FILE --for ID` and `dossier --issues-from FILE`.
#[derive(Default)]
pub struct IssueArgs {
    /// `--from`
    pub from: Option<String>,
    /// `--for`
    pub for_id: Option<String>,
    /// `--issues-from`
    pub issues_from: Option<String>,
}

impl IssueArgs {
    /// Whether `--from` or `--for` was given.
    pub fn own(&self) -> bool {
        self.from.is_some() || self.for_id.is_some()
    }
}

/// `brief --question TEXT` and `novelty --statement ID`.
#[derive(Default)]
pub struct BriefArgs {
    /// Whether either was given.
    pub flags: bool,
    pub question: Option<String>,
    pub assessments_for: Option<String>,
    pub statement: Option<String>,
}

/// `semantics --conclusion STATEMENT`, `--bridge STATEMENT[@SENSE,SENSE]` and
/// `--definition DEF`
/// (the preflight; `--premise` is shared with `configurations` and `discover`).
#[derive(Default)]
pub struct SemanticsArgs {
    /// Whether either was given.
    pub flags: bool,
    pub conclusion: Option<String>,
    pub bridges: Vec<String>,
    /// `--definition DEF`, repeatable: argument-level `definition_ids`.
    pub definitions: Vec<String>,
}

/// The `workers` options.
#[derive(Default)]
pub struct WorkerArgs {
    /// Whether any of them was given.
    pub flags: bool,
    /// `--authored-only-by MODEL`
    pub authored_only_by: Option<String>,
    /// `--open`
    pub open: bool,
}

/// The `bottlenecks` options (it also reads `--limit` and
/// `--authored-only-by`).
#[derive(Default)]
pub struct BottleneckArgs {
    /// Whether any of them was given.
    pub flags: bool,
    /// `--stage N`, repeatable.
    pub stages: Vec<u64>,
    /// `--min-arguments N`
    pub min_arguments: Option<usize>,
    /// `--min-routes N`
    pub min_routes: Option<usize>,
}

/// Every option of every command, parsed in one pass in token order.
pub struct Args {
    pub machine: bool,
    pub full_evidence: bool,
    /// `dossier`/`brief --downstream`: list every downstream-reassessment
    /// consumer instead of the first few per declared revision.
    pub downstream: bool,
    pub root: PathBuf,
    pub positional: Vec<String>,
    pub bridge: BridgeArgs,
    pub bridge_flags: bool,
    pub queue: bool,
    pub senses: bool,
    /// `--standings` (`orphans`): every verified result's standing.
    pub standings: bool,
    pub group_by: Option<orphans::GroupBy>,
    pub frontier_root: String,
    pub frontier: FrontierArgs,
    pub research: ResearchArgs,
    /// `--write` (lexicon bootstrap and allowlist)
    pub write: bool,
    pub issues: IssueArgs,
    pub configuration: ConfigurationArgs,
    pub bind: BindArgs,
    pub structure: StructureArgs,
    pub proof: ProofArgs,
    /// `--recorded-exporters DIR`: recorded Lean exporter outputs that
    /// `strength-comparisons` and `strength-report` replay (parity only).
    pub recorded_exporters: Option<String>,
    pub attribution: AttributionArgs,
    pub tree: TreeArgs,
    pub index: IndexArgs,
    pub brief: BriefArgs,
    pub semantics: SemanticsArgs,
    /// `--profile-module MODULE` (`bridge-experiments`)
    pub profile_module: Option<String>,
    pub countermodel: CountermodelArgs,
    pub without: Vec<String>,
    pub compare_premises: bool,
    /// `--gate` (`orphans --base REV`): fail on new unplaced results.
    pub gate: bool,
    pub sweep: SweepArgs,
    pub discover: DiscoverArgs,
    /// `--module MODULE`, repeatable (`countermodel` takes one, `prove-sweep`
    /// any number).
    pub modules: Vec<String>,
    pub workers: WorkerArgs,
    pub bottlenecks: BottleneckArgs,
    /// `--list-isolated N` (`connectivity`)
    pub list_isolated: Option<usize>,
    /// `--term LABEL` (`senses triage`)
    pub term: Option<String>,
}

/// The `countermodel` options (`--all` is the shared research flag).
#[derive(Default)]
pub struct CountermodelArgs {
    /// Whether any of them was given.
    pub flags: bool,
    /// `--omit HYP`, repeatable: a binder name or 1-based position.
    pub omit: Vec<String>,
    /// `--size N`: the largest carrier size tried.
    pub size: Option<usize>,
    /// `--no-check`: do not have Lean check the candidates.
    pub no_check: bool,
}

/// The `discover` options (it also reads `--target`, `--premise`, `--module`,
/// `--heartbeats`, `--batch` and `--limit`).
#[derive(Default)]
pub struct DiscoverArgs {
    /// Whether any of them was given.
    pub flags: bool,
    /// `--targets open-root|next-tests`, repeatable.
    pub selectors: Vec<String>,
    /// `--premise-pool closed|proved|all`.
    pub pool: Option<String>,
    /// `--candidates N`: candidate premises per target.
    pub candidates: Option<usize>,
    /// `--zipperposition PATH`.
    pub zipperposition: Option<String>,
    /// `--jobs N`: parallel Lean processes.
    pub jobs: Option<usize>,
    /// `--write-spec PATH`.
    pub write_spec: Option<String>,
    /// `--bind-by-name`: the ceiling measurement (#2344), never evidence.
    pub bind_by_name: bool,
    /// `--explain-retrieval`: rank and explain candidates, search nothing.
    pub explain_retrieval: bool,
}

/// The `prove-sweep` options.
#[derive(Default)]
pub struct SweepArgs {
    /// Whether any of them was given.
    pub flags: bool,
    /// `--theorem NAME`, repeatable.
    pub theorems: Vec<String>,
    /// `--heartbeats N`: the `maxHeartbeats` of each attempt.
    pub heartbeats: Option<usize>,
    /// `--batch N`: Challenges per Lean run.
    pub batch: Option<usize>,
}

/// The shared options a command accepts besides `--root` and `--json`;
/// [`Args::check_options`] rejects the others, in the original order.
#[derive(Clone, Copy, Default)]
pub struct Accepts {
    /// `--queue`
    pub queue: bool,
    /// `--frontier-root`
    pub frontier_root: bool,
    /// `--by` and `--senses`
    pub orphans: bool,
    /// `--reaching-root` and `--routes`
    pub frontier: bool,
    /// `--base` and `--head`
    pub revisions: bool,
    /// `--base` alone (`thickness`, `orphans`, `connectivity`)
    pub base: bool,
    /// `--from` and `--for`
    pub issues: bool,
    /// Offline issue/PR evidence snapshot.
    pub issues_from: bool,
    /// The [`ConfigurationArgs`] (each command checks which of them apply)
    pub configuration: bool,
    /// `--term` (`senses triage`)
    pub term: bool,
}

fn number(value: Option<&str>, flag: &str) -> Result<usize, Failure> {
    value
        .and_then(|value| value.parse().ok())
        .filter(|&value: &usize| value > 0)
        .ok_or_else(|| usage(format!("{flag} requires a positive integer")))
}

fn integer(value: Option<&str>, flag: &str) -> Result<i64, Failure> {
    value
        .and_then(|value| value.parse().ok())
        .ok_or_else(|| usage(format!("{flag} requires an integer")))
}

/// Arguments stay OS-native so a non-UTF-8 `--root` path works; every other
/// argument must be UTF-8 text and is otherwise a usage error.
pub fn parse(args: &[OsString]) -> Result<Args, Failure> {
    let mut parsed = Args {
        machine: args.iter().any(|arg| arg == "--json"),
        full_evidence: false,
        downstream: false,
        root: PathBuf::from("."),
        positional: Vec::new(),
        bridge: BridgeArgs::default(),
        bridge_flags: false,
        queue: false,
        senses: false,
        standings: false,
        group_by: None,
        frontier_root: thickness::DEFAULT_ROOT.to_owned(),
        frontier: FrontierArgs::default(),
        research: ResearchArgs::default(),
        write: false,
        issues: IssueArgs::default(),
        configuration: ConfigurationArgs::default(),
        bind: BindArgs::default(),
        structure: StructureArgs::default(),
        proof: ProofArgs::default(),
        recorded_exporters: None,
        attribution: AttributionArgs::default(),
        tree: TreeArgs::default(),
        index: IndexArgs::default(),
        brief: BriefArgs::default(),
        semantics: SemanticsArgs::default(),
        profile_module: None,
        countermodel: CountermodelArgs::default(),
        without: Vec::new(),
        compare_premises: false,
        gate: false,
        sweep: SweepArgs::default(),
        discover: DiscoverArgs::default(),
        modules: Vec::new(),
        workers: WorkerArgs::default(),
        bottlenecks: BottleneckArgs::default(),
        list_isolated: None,
        term: None,
    };
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        let arg = arg.to_str().ok_or_else(|| {
            (
                2,
                json!({"code":"usage", "message": "arguments other than the --root path must be UTF-8"}),
            )
        })?;
        match arg {
            "--json" => {}
            "--queue" => parsed.queue = true,
            "--senses" => parsed.senses = true,
            "--standings" => parsed.standings = true,
            "--write" => parsed.write = true,
            "--by" => {
                parsed.group_by = Some(
                    args.next()
                        .and_then(|value| value.to_str())
                        .and_then(orphans::GroupBy::parse)
                        .ok_or_else(|| usage("--by requires module or family"))?,
                );
            }
            "--reaching-root" => parsed.frontier.reaching_root = true,
            "--affected" => {
                parsed.bind.flags = true;
                parsed.bind.affected = true;
            }
            "--print-lean-input" => {
                parsed.bind.flags = true;
                parsed.bind.print_input = true;
            }
            "--result" | "--lean-json" => {
                parsed.bind.flags = true;
                let value = args
                    .next()
                    .and_then(|value| value.to_str())
                    .ok_or_else(|| usage(format!("{arg} requires a UTF-8 value")))?
                    .to_owned();
                if arg == "--result" {
                    parsed.bind.results.push(value);
                } else {
                    parsed.bind.lean_json = Some(value);
                }
            }
            "--build-input" | "--check-input" => {
                parsed.structure.flags = true;
                if arg == "--build-input" {
                    parsed.structure.build_input = true;
                } else {
                    parsed.structure.check_input = true;
                }
            }
            "--unfold" | "--output" | "--extractor-json" => {
                parsed.structure.flags = true;
                let value = args
                    .next()
                    .and_then(|value| value.to_str())
                    .ok_or_else(|| usage(format!("{arg} requires a UTF-8 value")))?
                    .to_owned();
                let structure = &mut parsed.structure;
                match arg {
                    "--unfold" => structure.unfold.push(value),
                    "--output" => structure.output = Some(value),
                    _ => structure.extractor_json = Some(value),
                }
            }
            "--recorded-exporters" => {
                parsed.recorded_exporters = Some(
                    args.next()
                        .and_then(|value| value.to_str())
                        .ok_or_else(|| usage(format!("{arg} requires a UTF-8 path")))?
                        .to_owned(),
                );
            }
            "--routes" => parsed.frontier.routes = true,
            "--materialize" => {
                parsed.attribution.flags = true;
                parsed.attribution.materialize = true;
            }
            "--max-chars" => {
                parsed.attribution.flags = true;
                parsed.attribution.max_chars =
                    Some(integer(args.next().and_then(|value| value.to_str()), arg)?);
            }
            "--out-dir" => {
                parsed.tree.flags = true;
                parsed.tree.out_dir = Some(
                    args.next()
                        .and_then(|value| value.to_str())
                        .ok_or_else(|| usage(format!("{arg} requires a UTF-8 path")))?
                        .to_owned(),
                );
            }
            "--materialize-edge" => {
                parsed.tree.flags = true;
                parsed.tree.materialize_edge = Some(
                    args.next()
                        .and_then(|value| value.to_str())
                        .ok_or_else(|| usage("--materialize-edge requires an edge key"))?
                        .to_owned(),
                );
            }
            "--down" | "--up" | "--budget" => {
                parsed.tree.flags = true;
                let value = args.next().and_then(|value| value.to_str());
                let tree = &mut parsed.tree;
                match arg {
                    "--budget" => tree.budget = Some(number(value, arg)?),
                    _ => {
                        let depth =
                            value.and_then(|value| value.parse().ok()).ok_or_else(|| {
                                usage(format!("{arg} requires a non-negative integer"))
                            })?;
                        if arg == "--down" {
                            tree.down = Some(depth);
                        } else {
                            tree.up = Some(depth);
                        }
                    }
                }
            }
            "--left" | "--right" => {
                parsed.index.flags = true;
                let value = args
                    .next()
                    .and_then(|value| value.to_str())
                    .ok_or_else(|| usage(format!("{arg} requires a UTF-8 value")))?
                    .to_owned();
                if arg == "--left" {
                    parsed.index.left.push(value);
                } else {
                    parsed.index.right.push(value);
                }
            }
            "--full-evidence" => parsed.full_evidence = true,
            "--downstream" => parsed.downstream = true,
            "--question" | "--statement" | "--assessments-for" => {
                parsed.brief.flags = true;
                let value = args
                    .next()
                    .and_then(|value| value.to_str())
                    .filter(|value| !value.trim().is_empty())
                    .ok_or_else(|| usage(format!("{arg} requires a nonempty UTF-8 value")))?
                    .to_owned();
                if arg == "--assessments-for" {
                    parsed.brief.assessments_for = Some(value);
                } else if arg == "--question" {
                    parsed.brief.question = Some(value);
                } else {
                    parsed.brief.statement = Some(value);
                }
            }
            "--conclusion" | "--bridge" | "--definition" => {
                parsed.semantics.flags = true;
                let value = args
                    .next()
                    .and_then(|value| value.to_str())
                    .filter(|value| !value.is_empty())
                    .ok_or_else(|| usage(format!("{arg} requires a statement ID")))?
                    .to_owned();
                if arg == "--conclusion" {
                    parsed.semantics.conclusion = Some(value);
                } else if arg == "--bridge" {
                    parsed.semantics.bridges.push(value);
                } else {
                    parsed.semantics.definitions.push(value);
                }
            }
            "--profile-module" => {
                parsed.profile_module = Some(
                    args.next()
                        .and_then(|value| value.to_str())
                        .ok_or_else(|| usage("--profile-module requires a Lean module"))?
                        .to_owned(),
                );
            }
            "--no-check" => {
                parsed.countermodel.flags = true;
                parsed.countermodel.no_check = true;
            }
            "--size" => {
                parsed.countermodel.flags = true;
                parsed.countermodel.size =
                    Some(number(args.next().and_then(|value| value.to_str()), arg)?);
            }
            "--heartbeats" | "--batch" => {
                parsed.sweep.flags = true;
                let value = Some(number(args.next().and_then(|value| value.to_str()), arg)?);
                if arg == "--heartbeats" {
                    parsed.sweep.heartbeats = value;
                } else {
                    parsed.sweep.batch = value;
                }
            }
            "--without" => {
                let value = args
                    .next()
                    .and_then(|v| v.to_str())
                    .ok_or_else(|| usage("--without requires a statement ID"))?;
                parsed.without.push(value.to_owned());
            }
            "--compare-premises" => parsed.compare_premises = true,
            "--term" => {
                parsed.term = Some(
                    args.next()
                        .and_then(|value| value.to_str())
                        .ok_or_else(|| usage("--term requires a term label"))?
                        .to_owned(),
                );
            }
            "--gate" => parsed.gate = true,
            "--open" => {
                parsed.workers.flags = true;
                parsed.workers.open = true;
            }
            "--authored-only-by" => {
                parsed.workers.flags = true;
                parsed.workers.authored_only_by = Some(
                    args.next()
                        .and_then(|value| value.to_str())
                        .filter(|value| !value.trim().is_empty())
                        .ok_or_else(|| usage("--authored-only-by requires a model name"))?
                        .to_owned(),
                );
            }
            "--list-isolated" => {
                let value = args.next().and_then(|value| value.to_str());
                parsed.list_isolated = Some(
                    value
                        .and_then(|value| value.parse().ok())
                        .ok_or_else(|| usage("--list-isolated requires a non-negative integer"))?,
                );
            }
            "--stage" | "--min-arguments" | "--min-routes" => {
                parsed.bottlenecks.flags = true;
                let value = args.next().and_then(|value| value.to_str());
                let bottlenecks = &mut parsed.bottlenecks;
                match arg {
                    "--stage" => bottlenecks.stages.push(number(value, arg)? as u64),
                    _ => {
                        let count =
                            value.and_then(|value| value.parse().ok()).ok_or_else(|| {
                                usage(format!("{arg} requires a non-negative integer"))
                            })?;
                        if arg == "--min-arguments" {
                            bottlenecks.min_arguments = Some(count);
                        } else {
                            bottlenecks.min_routes = Some(count);
                        }
                    }
                }
            }
            "--omit" | "--module" | "--theorem" => {
                let value = args
                    .next()
                    .and_then(|value| value.to_str())
                    .filter(|value| !value.is_empty())
                    .ok_or_else(|| usage(format!("{arg} requires a UTF-8 value")))?
                    .to_owned();
                match arg {
                    "--omit" => {
                        parsed.countermodel.flags = true;
                        parsed.countermodel.omit.push(value);
                    }
                    "--theorem" => {
                        parsed.sweep.flags = true;
                        parsed.sweep.theorems.push(value);
                    }
                    _ => parsed.modules.push(value),
                }
            }
            "--strict" => parsed.proof.strict = true,
            "--review" => parsed.proof.review = true,
            "--proof-use" => parsed.proof.proof_use = true,
            "--exemptions" | "--bind-json" | "--usage-json" | "--proof-use-json" => {
                let value = args
                    .next()
                    .and_then(|value| value.to_str())
                    .ok_or_else(|| usage(format!("{arg} requires a UTF-8 path")))?
                    .to_owned();
                let proof = &mut parsed.proof;
                match arg {
                    "--exemptions" => proof.exemptions = Some(value),
                    "--bind-json" => proof.bind_json = Some(value),
                    "--usage-json" => proof.usage_json = Some(value),
                    _ => proof.proof_use_json = Some(value),
                }
            }
            "--base" | "--head" => {
                let value = args
                    .next()
                    .and_then(|value| value.to_str())
                    .filter(|value| !value.is_empty())
                    .ok_or_else(|| usage(format!("{arg} requires a revision")))?
                    .to_owned();
                if arg == "--base" {
                    parsed.frontier.base = Some(value);
                } else {
                    parsed.frontier.head = Some(value);
                }
            }
            "--fixture" => {
                parsed.frontier.fixture = Some(
                    args.next()
                        .and_then(|value| value.to_str())
                        .filter(|value| !value.is_empty())
                        .ok_or_else(|| usage("--fixture requires a UTF-8 path"))?
                        .to_owned(),
                );
            }
            "--frontier-root" => {
                parsed.frontier_root = args
                    .next()
                    .and_then(|value| value.to_str())
                    .filter(|value| !value.is_empty())
                    .ok_or_else(|| {
                        (
                            2,
                            json!({"code":"usage", "message": "--frontier-root requires a statement ID"}),
                        )
                    })?
                    .to_owned();
            }
            "--root" => {
                parsed.root = args.next().map(PathBuf::from).ok_or_else(|| {
                    (
                        2,
                        json!({"code":"usage", "message": "--root requires a path"}),
                    )
                })?;
            }
            "--all" => {
                parsed.research.flags = true;
                parsed.research.all = true;
            }
            "--limit" | "--related" | "--frontier-json" => {
                parsed.research.flags = true;
                let value = args.next().and_then(|value| value.to_str());
                match arg {
                    "--limit" => parsed.research.limit = Some(integer(value, arg)?),
                    "--related" => parsed.research.related = Some(integer(value, arg)?),
                    _ => {
                        parsed.research.frontier = Some(
                            value
                                .ok_or_else(|| usage(format!("{arg} requires a UTF-8 path")))?
                                .to_owned(),
                        )
                    }
                }
            }
            "--registered" | "--verify" => {
                parsed.configuration.flags = true;
                if arg == "--registered" {
                    parsed.configuration.registered = true;
                } else {
                    parsed.configuration.verify = true;
                }
            }
            "--case" | "--seed" | "--premise" | "--check" | "--argument" | "--max-atoms" => {
                parsed.configuration.flags = true;
                let value = args
                    .next()
                    .and_then(|value| value.to_str())
                    .ok_or_else(|| usage(format!("{arg} requires a UTF-8 value")))?
                    .to_owned();
                let configuration = &mut parsed.configuration;
                match arg {
                    "--case" => configuration.case = Some(value),
                    "--seed" => configuration.seed = Some(value),
                    "--premise" => configuration.premises.push(value),
                    "--check" => configuration.check = Some(value),
                    "--argument" => configuration.argument = Some(value),
                    _ => configuration.max_atoms = Some(integer(Some(&value), arg)?),
                }
            }
            "--from" | "--for" | "--issues-from" => {
                let value = args
                    .next()
                    .and_then(|value| value.to_str())
                    .ok_or_else(|| usage(format!("{arg} requires a UTF-8 value")))?
                    .to_owned();
                let issues = &mut parsed.issues;
                match arg {
                    "--from" => issues.from = Some(value),
                    "--for" => issues.for_id = Some(value),
                    _ => issues.issues_from = Some(value),
                }
            }
            "--targets"
                if args
                    .clone()
                    .next()
                    .and_then(|value| value.to_str())
                    .is_some_and(|value| value.parse::<usize>().is_err()) =>
            {
                let value = args
                    .next()
                    .and_then(|value| value.to_str())
                    .unwrap_or_default();
                parsed.discover.flags = true;
                parsed.discover.selectors.push(value.to_owned());
            }
            "--premise-pool" | "--zipperposition" | "--write-spec" => {
                let value = args
                    .next()
                    .and_then(|value| value.to_str())
                    .filter(|value| !value.is_empty())
                    .ok_or_else(|| usage(format!("{arg} requires a UTF-8 value")))?
                    .to_owned();
                parsed.discover.flags = true;
                match arg {
                    "--premise-pool" => parsed.discover.pool = Some(value),
                    "--zipperposition" => parsed.discover.zipperposition = Some(value),
                    _ => parsed.discover.write_spec = Some(value),
                }
            }
            "--bind-by-name" => {
                parsed.discover.flags = true;
                parsed.discover.bind_by_name = true;
            }
            "--explain-retrieval" => {
                parsed.discover.flags = true;
                parsed.discover.explain_retrieval = true;
            }
            "--candidates" | "--jobs" => {
                parsed.discover.flags = true;
                let value = Some(number(args.next().and_then(|value| value.to_str()), arg)?);
                if arg == "--candidates" {
                    parsed.discover.candidates = value;
                } else {
                    parsed.discover.jobs = value;
                }
            }
            "--constants" | "--queue-file" | "--target" | "--targets" | "--top" | "--pool" => {
                parsed.bridge_flags = true;
                let value = args
                    .next()
                    .and_then(|value| value.to_str())
                    .map(str::to_owned);
                let text = value
                    .clone()
                    .ok_or_else(|| usage(format!("{arg} requires a UTF-8 value")))?;
                let bridge = &mut parsed.bridge;
                match arg {
                    "--constants" => bridge.constants = Some(text),
                    "--queue-file" => bridge.queue = Some(text),
                    "--target" => bridge.targets.push(text),
                    "--targets" => bridge.limit = Some(number(value.as_deref(), arg)?),
                    "--top" => bridge.options.top = number(value.as_deref(), arg)?,
                    _ => bridge.options.pool = number(value.as_deref(), arg)?,
                }
            }
            value if value.starts_with('-') => {
                return Err((
                    2,
                    json!({"code":"usage", "message":format!("unknown option {value}")}),
                ));
            }
            value => parsed.positional.push(value.to_owned()),
        }
    }
    Ok(parsed)
}

impl Args {
    /// Whether `--frontier-root` names a statement other than the default.
    pub fn frontier_root_set(&self) -> bool {
        self.frontier_root != thickness::DEFAULT_ROOT
    }

    /// Whether `--reaching-root`, `--routes`, `--base` or `--head` was given.
    pub fn frontier_flags(&self) -> bool {
        self.frontier.reaching_root
            || self.frontier.routes
            || self.frontier.base.is_some()
            || self.frontier.head.is_some()
    }

    /// The `--all`, `--limit`, `--related` and `--frontier-json` error, raised
    /// by every command except `related`, `dossier` and `context`.
    pub fn reject_research(&self) -> Result<(), Failure> {
        if self.research.flags {
            return Err(usage(
                "--all, --limit, --related and --frontier-json apply only to related, dossier and context",
            ));
        }
        Ok(())
    }

    /// The error for a malformed command line (no command, an unknown
    /// command, wrong operands or bridge options outside `bridges`): the
    /// research-option error when one was given, otherwise the usage text.
    pub fn shape_error(&self) -> Failure {
        match self.reject_research() {
            Err(failure) => failure,
            Ok(()) => usage(HELP),
        }
    }

    /// Rejects the shared options `accepts` leaves out, in the order and
    /// with the messages the CLI has always used.
    pub fn check_options(&self, accepts: Accepts) -> Result<(), Failure> {
        if !accepts.queue && self.queue {
            return Err(usage("--queue applies only to thickness"));
        }
        if !accepts.frontier_root && self.frontier_root_set() {
            return Err(usage(
                "--frontier-root applies only to thickness, frontier, frontier-diff, next-steps, orphans, dossier, context, unused-premises, workers and bottlenecks",
            ));
        }
        if !accepts.orphans && (self.senses || self.standings || self.group_by.is_some()) {
            return Err(usage(
                "--by, --senses and --standings apply only to orphans",
            ));
        }
        if self.senses && self.group_by.is_some() {
            return Err(usage("--senses and --by are alternatives"));
        }
        if !accepts.frontier && (self.frontier.reaching_root || self.frontier.routes) {
            return Err(usage("--reaching-root and --routes apply only to frontier"));
        }
        if !accepts.frontier && self.frontier.fixture.is_some() {
            return Err(usage("--fixture applies only to frontier"));
        }
        if !accepts.revisions && self.frontier.head.is_some()
            || !(accepts.revisions || accepts.base) && self.frontier.base.is_some()
        {
            return Err(usage(if accepts.base {
                "--head applies only to frontier-diff"
            } else {
                "--base applies only to frontier-diff, thickness, orphans and connectivity; --head only to frontier-diff"
            }));
        }
        if !accepts.issues && self.issues.own() {
            return Err(usage("--from and --for apply only to issues"));
        }
        if !accepts.issues_from && self.issues.issues_from.is_some() {
            return Err(usage(
                "--issues-from applies only to dossier, brief and novelty",
            ));
        }
        if !accepts.term && self.term.is_some() {
            return Err(usage("--term applies only to senses triage"));
        }
        if !accepts.configuration && self.configuration.flags {
            return Err(usage(
                "--case, --seed, --premise, --registered, --check, --argument, --verify and --max-atoms apply only to configurations, models and territory",
            ));
        }
        Ok(())
    }

    /// The common prologue of a command without research options: rejects
    /// research options, then any operand count other than `operands` or a
    /// bridge option (unless `bridge_options`), then the shared options
    /// outside `accepts`.
    pub fn simple(
        &self,
        operands: &[&str],
        expected: usize,
        bridge_options: bool,
        accepts: Accepts,
    ) -> Result<(), Failure> {
        self.reject_research()?;
        if operands.len() != expected || (self.bridge_flags && !bridge_options) {
            return Err(usage(HELP));
        }
        self.check_options(accepts)
    }
}
