//! Exact-bundle CLI routing through the existing search, filtering and
//! certification pipeline. The subprocess fixture supplies synthetic Lean
//! responses: these tests check the protocol, not proof validity.

use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};
use truth::{
    Corpus,
    discover::{Pool, pool_ids},
};

const BINARY: &str = env!("CARGO_BIN_EXE_truth");
const TARGET: &str = "11111111-1111-4111-8111-111111111111";
const BRIDGE: &str = "22222222-2222-4222-8222-222222222222";
const UNBOUND: &str = "33333333-3333-4333-8333-333333333333";

struct Fixture(PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write(root: &Path, path: &str, value: &str) {
    let path = root.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, value).unwrap();
}

fn premise(index: usize) -> String {
    format!("aaaaaaaa-aaaa-4aaa-8aaa-{index:012}")
}

fn fixture(name: &str) -> Fixture {
    let root = std::env::temp_dir().join(format!("truth-discover-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    write(
        &root,
        "corpus/statements/target.json",
        &json!({"id": TARGET, "label": "Target", "paraphrase": "target",
            "lean_declaration": "TruthCore.Target.Goal"})
        .to_string(),
    );
    for i in 0..10 {
        write(
            &root,
            &format!("corpus/statements/p{i}.json"),
            &json!({"id": premise(i), "label": format!("Premise {i}"), "paraphrase": "premise",
                "legacy_id": format!("STMT-P{i}"),
                "lean_declaration": format!("TruthCore.Premises.P{i}")})
            .to_string(),
        );
    }
    write(
        &root,
        "corpus/statements/bridge.json",
        &json!({"id": BRIDGE, "label": "Bridge", "paraphrase": "bridge",
            "lean_declaration": "TruthCore.Bridges.Link"})
        .to_string(),
    );
    write(
        &root,
        "corpus/statements/unbound.json",
        &json!({"id": UNBOUND, "label": "Unbound", "paraphrase": "unbound"}).to_string(),
    );
    write(
        &root,
        "corpus/disambiguations/term.json",
        &json!({"id": "term", "term": "term", "resolution": "distinct senses", "term_label": "TERM", "senses": [
            {"id": "first", "label": "TERM_1", "definition_id": "d1", "lean_parameters": [
                {"declaration": "TruthCore.Target.Goal", "parameter": "x"}]},
            {"id": "second", "label": "TERM_2", "definition_id": "d2", "lean_parameters": [
                {"declaration": "TruthCore.Premises.P0", "parameter": "x"}]}
        ]}).to_string(),
    );
    write(
        &root,
        "corpus/arguments/bridge.json",
        &json!({"id": "bridge-registration", "conclusion_statement_id": BRIDGE,
            "meaning": "bridge registration", "premise_statement_ids": [], "inference_ids": ["bridge-inference"],
            "sense_bridges": [
            {"term": "TERM", "from": "first", "to": "second", "statement_id": BRIDGE}
        ]}).to_string(),
    );
    write(&root, "scripts/Discover.lean", "import Lean\n");
    write(&root, "scripts/worker_env.py", WORKER);
    write(
        &root,
        "solver.json",
        &json!({"alone": null, "closed": {"used": [0], "axioms": ["Classical.choice"], "prover": "duper"},
            "minimal": [0], "proof": {"used": [0], "axioms": ["Classical.choice"], "prover": "duper"},
            "deletions": [], "vacuous": null,
            "witness": "synthetic response", "signature": ": True", "unfold": []}).to_string(),
    );
    Fixture(root)
}

const WORKER: &str = r#"import json
import shlex
import sys
from pathlib import Path

args = sys.argv[3:]
root = Path.cwd()
def record(stage, **fields):
    with (root / 'calls.jsonl').open('a') as f:
        f.write(json.dumps(dict(stage=stage, **fields)) + '\n')
if args[0] == 'build':
    record('build')
elif '--run' in args:
    declarations = Path(args[-1]).read_text().splitlines()
    record('export', declarations=declarations)
    missing = (root / 'missing.txt').read_text().strip() if (root / 'missing.txt').exists() else ''
    print(json.dumps([dict(declaration=d, module=d.rsplit('.', 1)[0], binders=['x'], constants=[])
                      for d in declarations if d != missing]))
elif Path(args[-1]).name == 'DiscoverCertify.lean':
    record('certify')
    for i, line in enumerate(Path(args[-1]).read_text().splitlines(), 1):
        if line.startswith('#print axioms '):
            error = (root / 'reject-certification').exists()
            print(json.dumps(dict(severity='error' if error else 'information', pos=dict(line=i),
                data='synthetic certification rejection' if error else
                     "'%s' depends on axioms: [Classical.choice]" % line.split()[-1])))
else:
    for line in Path(args[-1]).read_text().splitlines():
        if line.startswith('#discover '):
            tokens = shlex.split(line)
            record('search', target=tokens[5], premises=tokens[7:], config=json.loads(tokens[4]))
            result = json.loads((root / 'solver.json').read_text())
            result['label'] = tokens[1]
            print('DISCOVER-JSON ' + json.dumps(result))
"#;

fn truth(root: &Path, args: &[&str]) -> Output {
    Command::new(BINARY)
        .args(["--root"])
        .arg(root)
        .args(["--json", "discover", "--target", "Target"])
        .args(args)
        .env_remove("TRUTH_ZIPPERPOSITION")
        .output()
        .unwrap()
}

fn report(output: &Output) -> Value {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

fn calls(root: &Path) -> Vec<Value> {
    fs::read_to_string(root.join("calls.jsonl"))
        .unwrap_or_default()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

#[test]
fn explicit_bundle_is_not_silently_replaced_by_retrieval() {
    let fixture = fixture("exact");
    let mut args = vec!["--module".to_owned(), "TruthCore.Target".to_owned()];
    for i in (0..10).rev() {
        args.extend(["--premise".into(), format!("STMT-P{i}")]);
    }
    args.extend(["--premise".into(), "Premise 0".into()]);
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let view = report(&truth(&fixture.0, &args));
    let expected: Vec<String> = (0..10).rev().map(premise).collect();
    assert_eq!(view["findings"].as_array().unwrap().len(), 1, "{view}");
    let finding = &view["findings"][0];
    assert_eq!(finding["candidates"], json!(expected));
    assert_eq!(view["options"]["premise_selection"], "exact");
    assert_eq!(view["options"]["premises"], json!(expected));
    assert!(view["options"]["premise_pool"].is_null());
    assert!(view["options"]["candidates"].is_null());
    assert_eq!(finding["kind"], "discovery");
    assert_eq!(finding["premises"][0]["statement_id"], premise(9));
    assert_eq!(finding["certified"]["ok"], true);
    let calls = calls(&fixture.0);
    assert!(calls.iter().any(|c| c["stage"] == "certify"));
    let search = calls.iter().find(|c| c["stage"] == "search").unwrap();
    assert_eq!(search["premises"].as_array().unwrap().len(), 10);
    assert!(
        !search["premises"]
            .as_array()
            .unwrap()
            .contains(&json!("TruthCore.Bridges.Link"))
    );
    let export = calls.iter().find(|c| c["stage"] == "export").unwrap();
    assert_eq!(export["declarations"].as_array().unwrap().len(), 11);
}

#[test]
fn exact_bundles_pass_authored_projection_senses_and_their_conflicts_to_lean() {
    let fixture = fixture("projection-senses");
    let field = "TruthCore.Target.Sig.P";
    write(
        &fixture.0,
        "corpus/disambiguations/term.json",
        &json!({"id": "term", "term": "term", "resolution": "distinct senses", "term_label": "TERM", "senses": [
            {"id": "s1", "label": "TERM_1", "definition_id": "d1", "lean_declaration": field, "lean_parameters": [
                {"declaration": "TruthCore.Premises.P0", "parameter": "R"}
            ]},
            {"id": "s2", "label": "TERM_2", "definition_id": "d2", "lean_declaration": field},
            {"id": "s3", "label": "TERM_3", "definition_id": "d3", "lean_declaration": field, "retired": {}},
            {"id": "s4", "label": "TERM_4", "definition_id": "d4", "lean_declaration": "TruthCore.Target.Sig.Other",
                "lean_parameters": [
                    {"declaration": "TruthCore.Premises.P0", "parameter": "Q", "arguments": ["x"]}
                ]}
        ]})
        .to_string(),
    );
    write(
        &fixture.0,
        "corpus/disambiguations/other.json",
        &json!({"id": "other", "term": "other", "resolution": "common predicate", "term_label": "OTHER", "senses": [
            {"id": "s5", "label": "OTHER_1", "definition_id": "d1", "lean_declaration": field}
        ]})
        .to_string(),
    );
    report(&truth(&fixture.0, &["--premise", "STMT-P0"]));
    report(&truth(
        &fixture.0,
        &["--premise", "STMT-P0", "--bind-by-name"],
    ));
    let configs: Vec<_> = calls(&fixture.0)
        .into_iter()
        .filter(|c| c["stage"] == "search")
        .map(|c| c["config"].clone())
        .collect();
    assert_eq!(
        configs[0]["projection_senses"],
        json!([[field, "TERM", "s1"], [field, "TERM", "s2"]])
    );
    assert!(configs[1]["projection_senses"].is_null());
}

#[test]
fn exact_bundle_reuses_certification_and_rejection_filters() {
    let fixture = fixture("filters");
    write(&fixture.0, "reject-certification", "");
    let view = report(&truth(&fixture.0, &["--premise", "STMT-P0"]));
    let finding = &view["findings"][0];
    assert_eq!(finding["kind"], "filtered");
    assert_eq!(finding["filters"][0]["filter"], "certification");
    assert_eq!(finding["certified"]["ok"], false);

    let mut raw: Value =
        serde_json::from_str(&fs::read_to_string(fixture.0.join("solver.json")).unwrap()).unwrap();
    raw["domain_identified_by_name"] = json!(["P0.B = Goal.B"]);
    write(&fixture.0, "solver.json", &raw.to_string());
    let before = calls(&fixture.0)
        .iter()
        .filter(|c| c["stage"] == "certify")
        .count();
    let view = report(&truth(&fixture.0, &["--premise", "STMT-P0"]));
    assert_eq!(view["findings"][0]["kind"], "filtered");
    assert_eq!(
        view["findings"][0]["filters"][0]["filter"],
        "domain_by_name"
    );
    assert_eq!(
        calls(&fixture.0)
            .iter()
            .filter(|c| c["stage"] == "certify")
            .count(),
        before
    );
}

#[test]
fn a_superseded_derivation_is_neither_known_nor_admitted_to_the_proved_pool() {
    let fixture = fixture("supersession");
    for (argument, index, marker) in [
        (
            "previous",
            0,
            Some(
                json!({"by": "replacement", "reason": "Different premises", "reference": "#2348"}),
            ),
        ),
        ("replacement", 1, None),
    ] {
        let inference = format!("{argument}-inference");
        let mut record = json!({"id": argument, "conclusion_statement_id": TARGET,
            "meaning": "fixture", "premise_statement_ids": [premise(index)], "inference_ids": [inference]});
        if let Some(marker) = marker {
            record["superseded"] = marker;
        }
        write(
            &fixture.0,
            &format!("corpus/arguments/{argument}.json"),
            &record.to_string(),
        );
        write(
            &fixture.0,
            &format!("corpus/inferences/{argument}.json"),
            &json!({
                "id": inference, "meaning": "fixture", "input_statement_ids": [premise(index)],
                "output_statement_id": TARGET, "rule": "fixture",
                "assumption_statement_ids": [], "discharged_statement_ids": []
            })
            .to_string(),
        );
        write(&fixture.0, &format!("corpus/results/{argument}.json"), &json!({
            "id": format!("{argument}-result"), "argument_id": argument,
            "challenge_module": "Fixture.Challenge", "solution_module": "Fixture.Solution",
            "theorem": "Fixture.proof", "comparator_config": "fixture.json", "status": "solution-present"
        }).to_string());
    }

    let found = report(&truth(&fixture.0, &["--premise", "STMT-P0"]));
    assert_eq!(found["findings"][0]["kind"], "discovery", "{found}");
    let known = report(&truth(&fixture.0, &["--premise", "STMT-P1"]));
    assert_eq!(
        known["findings"][0]["filters"][0]["filter"], "known",
        "{known}"
    );

    let corpus = Corpus::load(&fixture.0).unwrap();
    // When the live certificate is a transcription, only the old result
    // would qualify this conclusion for the proved pool.
    let frontier = json!({"transcription_results": {"replacement-result": {}}});
    assert!(!pool_ids(&corpus, &frontier, Pool::Proved).contains(TARGET));
    assert!(pool_ids(&corpus, &json!({}), Pool::Proved).contains(TARGET));
}

#[test]
fn invalid_exact_inputs_fail_before_building() {
    let fixture = fixture("invalid");
    for (args, code, message) in [
        (vec!["--premise", "missing"], 3, "no statement has this id"),
        (
            vec!["--premise", "aaaaaaaa"],
            3,
            "the prefix names 10 statements",
        ),
        (vec!["--premise", "3333"], 2, "no lean_declaration"),
        (vec!["--premise", ""], 2, "non-empty"),
        (vec!["--premise", "Unbound"], 2, "no lean_declaration"),
        (vec!["--premise", "Target"], 2, "target is also a premise"),
        (
            vec!["--premise", "STMT-P0", "--candidates", "1"],
            2,
            "--candidates",
        ),
        (
            vec!["--premise", "STMT-P0", "--premise-pool", "all"],
            2,
            "--premise-pool",
        ),
    ] {
        let output = truth(&fixture.0, &args);
        assert_eq!(
            output.status.code(),
            Some(code),
            "{args:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(message),
            "{args:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            calls(&fixture.0).is_empty(),
            "invalid input reached the build: {args:?}"
        );
    }
}

fn run_targets(root: &Path, args: &[&str]) -> Output {
    Command::new(BINARY)
        .args(["--root"])
        .arg(root)
        .args(["--json", "discover"])
        .args(args)
        .env_remove("TRUTH_ZIPPERPOSITION")
        .output()
        .unwrap()
}

#[test]
fn a_target_id_prefix_resolves_or_fails_clearly() {
    let fixture = fixture("prefix");
    // A unique uuid prefix names its statement, as the full uuid does.
    let view = report(&run_targets(
        &fixture.0,
        &["--target", "11111111", "--premise", "STMT-P0"],
    ));
    assert_eq!(
        view["findings"][0]["target"]["statement_id"], TARGET,
        "{view}"
    );
    assert!(view["skipped"].as_array().unwrap().is_empty());
    let before = calls(&fixture.0).len();
    for (target, code, message) in [
        ("aaaaaaaa", 3, "the prefix names 10 statements"),
        ("4444", 3, "no statement has this id, label or id prefix"),
        ("33333333", 2, "has no lean_declaration"),
        ("Unbound", 2, "has no lean_declaration"),
    ] {
        let output = run_targets(&fixture.0, &["--target", target, "--premise", "STMT-P0"]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(code), "{target}: {stderr}");
        assert!(stderr.contains(message), "{target}: {stderr}");
        assert!(
            stderr.contains(&format!("--target {target}")),
            "{target}: {stderr}"
        );
    }
    assert_eq!(
        calls(&fixture.0).len(),
        before,
        "an invalid target reached the build"
    );
}

#[test]
fn explain_retrieval_ranks_and_searches_nothing() {
    let fixture = fixture("explain");
    let view = report(&truth(
        &fixture.0,
        &["--explain-retrieval", "--premise-pool", "all"],
    ));
    assert_eq!(view["options"]["explain_retrieval"], true);
    let retrieval = view["retrieval"].as_array().unwrap();
    assert_eq!(retrieval.len(), 1, "{view}");
    assert_eq!(retrieval[0]["target"]["statement_id"], TARGET);
    // The fixture export shares no vocabulary: nothing is admitted.
    assert!(retrieval[0]["candidates"].as_array().unwrap().is_empty());
    let calls = calls(&fixture.0);
    assert!(calls.iter().any(|c| c["stage"] == "export"));
    assert!(
        !calls
            .iter()
            .any(|c| c["stage"] == "search" || c["stage"] == "certify")
    );
    // Explanation is of ranked retrieval only.
    let output = truth(&fixture.0, &["--explain-retrieval", "--premise", "STMT-P0"]);
    assert_eq!(output.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&output.stderr).contains("--explain-retrieval"));
}

#[test]
fn unavailable_exact_declaration_is_an_error_not_a_skipped_goal() {
    let fixture = fixture("unavailable");
    write(&fixture.0, "missing.txt", "TruthCore.Premises.P0");
    let output = truth(&fixture.0, &["--premise", "STMT-P0"]);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("not in the built library"));
    assert!(!calls(&fixture.0).iter().any(|c| c["stage"] == "search"));
}

#[test]
fn bind_by_name_is_a_marked_ceiling_measurement_in_every_output() {
    let fixture = fixture("ceiling");
    let mut raw: Value =
        serde_json::from_str(&fs::read_to_string(fixture.0.join("solver.json")).unwrap()).unwrap();
    raw["bind_by_name"] = json!(true);
    raw["ceiling_identified_by_name"] = json!(["P0.R = Goal.R"]);
    write(&fixture.0, "solver.json", &raw.to_string());
    let view = report(&truth(
        &fixture.0,
        &["--premise", "STMT-P0", "--bind-by-name"],
    ));
    assert_eq!(view["ceiling_measurement"], true);
    assert_eq!(view["options"]["bind_by_name"], true);
    assert_eq!(view["summary"]["ceiling_measurement"], true);
    assert_eq!(view["summary"]["discoveries"], 0);
    assert_eq!(view["summary"]["proved"], 1);
    assert!(view["boundary"].as_str().unwrap().contains("not evidence"));
    let finding = &view["findings"][0];
    assert_eq!(finding["kind"], "filtered");
    assert_eq!(finding["ceiling_measurement"], true);
    assert_eq!(finding["identified_by_name"], json!(["P0.R = Goal.R"]));
    assert_eq!(finding["filters"][0]["filter"], "ceiling_measurement");
    assert!(finding["certified"].is_null());
    let calls = calls(&fixture.0);
    assert!(!calls.iter().any(|c| c["stage"] == "certify"));

    // The text report says so too.
    let output = Command::new(BINARY)
        .args(["--root"])
        .arg(&fixture.0)
        .args([
            "discover",
            "--target",
            "Target",
            "--premise",
            "STMT-P0",
            "--bind-by-name",
        ])
        .env_remove("TRUTH_ZIPPERPOSITION")
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(
        text.starts_with("CEILING MEASUREMENT (--bind-by-name)"),
        "{text}"
    );
    assert!(text.contains("ceiling_measurement: bind-by-name ceiling measurement, not evidence"));
    assert!(!text.contains("discovery ("));

    // An outcome flagged by the Lean side stays marked whatever the options.
    let view = report(&truth(&fixture.0, &["--premise", "STMT-P0"]));
    assert_eq!(view["ceiling_measurement"], false);
    assert_eq!(view["findings"][0]["ceiling_measurement"], true);
    assert_eq!(view["summary"]["discoveries"], 0);

    // A normal run of the same bundle is unmarked.
    raw["bind_by_name"] = json!(false);
    raw["ceiling_identified_by_name"] = json!([]);
    write(&fixture.0, "solver.json", &raw.to_string());
    let view = report(&truth(&fixture.0, &["--premise", "STMT-P0"]));
    assert_eq!(view["findings"][0]["ceiling_measurement"], false);
    assert_eq!(view["findings"][0]["kind"], "discovery");
}

#[test]
fn bind_by_name_never_writes_a_spec() {
    let fixture = fixture("ceiling-spec");
    let spec = fixture.0.join("specs/draft.toml");
    let output = truth(
        &fixture.0,
        &[
            "--premise",
            "STMT-P0",
            "--bind-by-name",
            "--write-spec",
            spec.to_str().unwrap(),
        ],
    );
    assert_eq!(output.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&output.stderr).contains("never writes a spec"));
    assert!(!spec.exists());
    assert!(calls(&fixture.0).is_empty());
}
