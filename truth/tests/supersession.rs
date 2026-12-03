//! Superseded arguments (#2342) on the sense fixture of the `check` golden
//! `test_conclusion_bridge_and_control_are_accepted`. There ARG-BC-OLD and
//! ARG-BC both conclude C; ARG-BC-OLD mixes T_1 and T_2 (allowlisted) and
//! ARG-BC bridges them. Here ARG-BC-OLD gets a result, RES-BC-OLD, and is
//! superseded by ARG-BC: it stays as history but no longer counts on routes,
//! in the placement report or in the mixing rule.

use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

const BINARY: &str = env!("CARGO_BIN_EXE_truth");
const GOLDEN: &str = "tests/golden/check/test_conclusion_bridge_and_control_are_accepted.json";
const OLD: &str = "corpus/arguments/02-ARG-BC-OLD.json";
const OLD_ID: &str = "5a7649a5-1175-5f3e-91a3-ab313fefb536";
const NEW_ID: &str = "79139f8b-4871-5213-9292-b73e0ee11a7d";
const AB_ID: &str = "541a7716-1726-5023-b1c2-d2a656b1a92c";
const OLD_RESULT: &str = "0d6a3f61-3a0e-4d36-9a55-6f3c8f1f1b2e";

struct Fixture(PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn read(root: &Path, path: &str) -> Value {
    serde_json::from_str(&fs::read_to_string(root.join(path)).unwrap()).unwrap()
}

fn write(root: &Path, path: &str, value: &Value) {
    fs::write(
        root.join(path),
        serde_json::to_string_pretty(value).unwrap(),
    )
    .unwrap();
}

/// The golden fixture with a verified ARG-BC-OLD, not yet superseded.
fn fixture(name: &str) -> Fixture {
    let golden: Value = serde_json::from_str(
        &fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(GOLDEN)).unwrap(),
    )
    .unwrap();
    let root =
        std::env::temp_dir().join(format!("truth-supersession-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    for (path, text) in golden["base"].as_object().unwrap() {
        let target = root.join(path);
        fs::create_dir_all(target.parent().unwrap()).unwrap();
        fs::write(target, text.as_str().unwrap()).unwrap();
    }
    write(
        &root,
        "corpus/results/02-RES-BC-OLD.json",
        &json!({"id": OLD_RESULT, "label": "C, from B (old)", "argument_id": OLD_ID,
                "challenge_module": "TruthCore.Fix.Challenge",
                "solution_module": "TruthCore.Fix.Solution",
                "theorem": "TruthCore.Fix.fixBC",
                "comparator_config": format!("results/{OLD_RESULT}/comparator.json"),
                "status": "verified"}),
    );
    fs::create_dir_all(root.join(format!("results/{OLD_RESULT}"))).unwrap();
    fs::copy(
        root.join("results/RES-BC/comparator.json"),
        root.join(format!("results/{OLD_RESULT}/comparator.json")),
    )
    .unwrap();
    Fixture(root)
}

fn supersede(root: &Path, marker: Value) {
    let mut old = read(root, OLD);
    old["superseded"] = marker;
    write(root, OLD, &old);
}

fn marker() -> Value {
    json!({"by": NEW_ID, "reason": "Recomposed with an explicit sense bridge.",
           "reference": "#2342"})
}

fn truth(root: &Path, args: &[&str]) -> Output {
    Command::new(BINARY)
        .arg("--root")
        .arg(root)
        .args(args)
        .output()
        .unwrap()
}

fn passes(root: &Path) -> String {
    let output = truth(root, &["check"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn fails_with(root: &Path, needle: &str) {
    let output = truth(root, &["check"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success(),
        "check passed; expected {needle:?}"
    );
    assert!(stderr.contains(needle), "{needle:?} not in {stderr}");
}

#[test]
fn a_superseded_argument_no_longer_mixes() {
    let fixture = fixture("accepted");
    // Unsuperseded, ARG-BC-OLD mixes T_1 and T_2 under the allowlist.
    let before = passes(&fixture.0);
    assert!(before.contains("1 pre-existing argument(s) use several senses"));
    supersede(&fixture.0, marker());
    let after = passes(&fixture.0);
    assert!(
        !after.contains("pre-existing argument(s) use several senses"),
        "{after}"
    );
    // The legacy allowlist entry is no longer needed.
    let allowlist = truth(&fixture.0, &["senses", "allowlist"]);
    assert!(!allowlist.status.success());
    // Without the allowlist entry the superseded argument still passes.
    let mut data = read(&fixture.0, "corpus/sense-index-allowlist.json");
    data["arguments"] = json!({});
    write(&fixture.0, "corpus/sense-index-allowlist.json", &data);
    passes(&fixture.0);
}

#[test]
fn malformed_supersessions_are_rejected() {
    let fixture = fixture("rejected");
    let cases = [
        (json!("ARG-BC"), "superseded must be an object"),
        (
            json!({"by": NEW_ID, "reason": "r"}),
            "superseded.reference must cite",
        ),
        (
            json!({"by": NEW_ID, "reason": "", "reference": "#2342"}),
            "superseded.reason must be a non-empty string",
        ),
        (
            json!({"by": NEW_ID, "reason": "r", "reference": "#2342", "note": "x"}),
            "superseded has unknown field note",
        ),
        (
            json!({"by": NEW_ID, "reason": "r",
                   "reference": "docs/decisions/2026-12-03-99-missing.md"}),
            "does not exist",
        ),
        (
            json!({"by": "ARG-BC", "reason": "r", "reference": "#2342"}),
            "is not an argument id",
        ),
        (
            json!({"by": OLD_ID, "reason": "r", "reference": "#2342"}),
            "cannot supersede itself",
        ),
        (
            json!({"by": AB_ID, "reason": "r", "reference": "#2342"}),
            "a supersession replaces a derivation of the same statement",
        ),
    ];
    for (value, needle) in cases {
        supersede(&fixture.0, value);
        fails_with(&fixture.0, needle);
    }
    // Only a verified argument is superseded.
    supersede(&fixture.0, marker());
    fs::remove_file(fixture.0.join("corpus/results/02-RES-BC-OLD.json")).unwrap();
    fails_with(&fixture.0, "only a verified argument");
}

#[test]
fn a_cycle_is_rejected() {
    let fixture = fixture("cycle");
    supersede(&fixture.0, marker());
    let path = "corpus/arguments/01-ARG-BC.json";
    let mut new = read(&fixture.0, path);
    new["superseded"] = json!({"by": OLD_ID, "reason": "r", "reference": "#2342"});
    write(&fixture.0, path, &new);
    fails_with(&fixture.0, "form a cycle");
}

#[test]
fn orphans_lists_superseded_results_as_history() {
    let fixture = fixture("orphans");
    supersede(&fixture.0, marker());
    let output = truth(&fixture.0, &["orphans", "--json", "--all"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    let superseded = report["superseded_results"].as_array().unwrap();
    assert_eq!(superseded.len(), 1, "{report}");
    assert_eq!(superseded[0]["result_id"], OLD_RESULT);
    assert_eq!(superseded[0]["superseded_by"], NEW_ID);
    // Neither an orphan nor support: it is in no placement group.
    assert!(
        !report["groups"].to_string().contains(OLD_RESULT),
        "{report}"
    );
    let text = truth(&fixture.0, &["orphans", "--all"]);
    assert!(
        String::from_utf8_lossy(&text.stdout).contains("Superseded results (#2342"),
        "{}",
        String::from_utf8_lossy(&text.stdout)
    );
}

#[test]
fn frontier_routes_ignore_the_superseded_argument() {
    let fixture = fixture("frontier");
    let routes = |root: &Path| {
        let output = truth(root, &["frontier", "--json"]);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8_lossy(&output.stdout).into_owned()
    };
    assert!(routes(&fixture.0).contains(OLD_ID));
    supersede(&fixture.0, marker());
    assert!(!routes(&fixture.0).contains(OLD_ID));
}

fn git(root: &Path, args: &[&str]) {
    let status = Command::new("git")
        .arg("-C")
        .arg(root)
        .args([
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@example.invalid",
            "-c",
            "commit.gpgsign=false",
        ])
        .args(args)
        .output()
        .unwrap();
    assert!(
        status.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&status.stderr)
    );
}

#[test]
fn the_ratchet_lists_a_new_supersession() {
    let fixture = fixture("ratchet");
    git(&fixture.0, &["init", "-q"]);
    git(&fixture.0, &["add", "-A"]);
    git(&fixture.0, &["commit", "-q", "-m", "base"]);
    supersede(&fixture.0, marker());
    git(&fixture.0, &["add", "-A"]);
    git(&fixture.0, &["commit", "-q", "-m", "supersede"]);
    let output = truth(&fixture.0, &["senses", "ratchet", "--base", "HEAD^"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        stdout.contains(&format!(
            "superseded argument: C, from B [{OLD_ID}] by C, from B (2) [{NEW_ID}] (#2342)"
        )) && stdout.contains(&format!("results kept as history: {OLD_RESULT}"))
            && stdout.contains("premise added (not derived from the superseded premises): none"),
        "{stdout}"
    );
    // Once in the base, it is no longer listed.
    git(&fixture.0, &["commit", "-q", "--allow-empty", "-m", "next"]);
    let again = truth(&fixture.0, &["senses", "ratchet", "--base", "HEAD^"]);
    assert!(!String::from_utf8_lossy(&again.stdout).contains("superseded argument:"));
}

#[test]
fn a_relation_citing_a_superseded_result_blocks_the_supersession() {
    let fixture = fixture("relation");
    supersede(&fixture.0, marker());
    passes(&fixture.0);
    let path = "corpus/relations/01-REL-SUP.json";
    let mut relation = read(&fixture.0, path);
    relation["note"] = json!(format!("certified by {OLD_RESULT}"));
    relation["verification_result_id"] = json!(OLD_RESULT);
    write(&fixture.0, path, &relation);
    fails_with(&fixture.0, "which is superseded; relink the relation");
}

#[test]
fn the_ratchet_flags_an_added_premise_not_derived_from_the_old_ones() {
    let fixture = fixture("strengthen");
    git(&fixture.0, &["init", "-q"]);
    git(&fixture.0, &["add", "-A"]);
    git(&fixture.0, &["commit", "-q", "-m", "base"]);
    supersede(&fixture.0, marker());
    // The successor ARG-BC gains premise A, which nothing derives from B.
    let path = "corpus/arguments/01-ARG-BC.json";
    let mut new = read(&fixture.0, path);
    new["premise_statement_ids"]
        .as_array_mut()
        .unwrap()
        .push(json!("a8459a54-228d-545e-9e81-bf462fcca7a6"));
    write(&fixture.0, path, &new);
    git(&fixture.0, &["add", "-A"]);
    git(&fixture.0, &["commit", "-q", "-m", "supersede"]);
    let output = truth(&fixture.0, &["senses", "ratchet", "--base", "HEAD^"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains(
            "premise added (not derived from the superseded premises): a8459a54-228d-545e-9e81-bf462fcca7a6"
        ),
        "{stdout}{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn thickness_against_a_base_filters_superseded_arguments_alike() {
    let fixture = fixture("thickness");
    supersede(&fixture.0, marker());
    git(&fixture.0, &["init", "-q"]);
    git(&fixture.0, &["add", "-A"]);
    git(&fixture.0, &["commit", "-q", "-m", "superseded"]);
    // Root C (02-STMT-C), concluded by both ARG-BC and the superseded ARG-BC-OLD.
    let root = "b5a9b5d5-55b7-52aa-9e52-ef7d46305fc5";
    let output = Command::new(BINARY)
        .args(["--json", "--root"])
        .arg(&fixture.0)
        .args(["--frontier-root", root, "thickness", "--base", "HEAD"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    let delta = &report["delta"];
    // A self-comparison: the base and the head are the same revision, so
    // the base side must be filtered exactly as the head side.
    let count = &delta["summary"]["derivation_count"];
    assert_eq!(count[0], count[1], "{delta}");
    assert!(!delta.to_string().contains(OLD_ID), "{delta}");
}
