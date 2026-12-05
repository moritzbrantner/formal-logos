//! #1842: a stronger bare leaf put on top of a transcription chain (the #1841
//! shape) closes the weak statement by rule (a) from that open leaf, and rule
//! (d) then closes the transcribed statements below it. `frontier-diff`
//! reports those rule (d) closures apart from other closures, as relabeling
//! resting on the open leaf, while a rule (d) closure from an established
//! premise stays an ordinary closure. The closure rules are unchanged.
//!
//! The text output is compared with `tests/frontier_relabel.golden.txt`;
//! `TRUTH_GOLDEN_BLESS=1` rewrites it after a deliberate change.

use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

const BINARY: &str = env!("CARGO_BIN_EXE_truth");
const ROOT: &str = "10000001-0000-4000-8000-000000000000";
/// The stronger bare leaf (72861c3a in #1841).
const STRONG: &str = "10000002-0000-4000-8000-000000000000";
/// The weak statement it strengthens (d912723b).
const WEAK: &str = "10000003-0000-4000-8000-000000000000";
/// Transcribed from WEAK (0b5da48f, via abca2584).
const FRAME: &str = "10000004-0000-4000-8000-000000000000";
/// Transcribed from FRAME (e068a626, via 7761d430).
const THEORY: &str = "10000005-0000-4000-8000-000000000000";
/// Control: a premise defended at HEAD (its one alternative refuted).
const DEFENDED: &str = "10000006-0000-4000-8000-000000000000";
const RIVAL: &str = "10000007-0000-4000-8000-000000000000";
/// Control: transcribed from DEFENDED, an established premise.
const CONTROL: &str = "10000008-0000-4000-8000-000000000000";
/// The conclusion of the premise-free refutation of RIVAL.
const REFUTATION: &str = "10000009-0000-4000-8000-000000000000";

struct TempDir(PathBuf);

impl TempDir {
    fn new(name: &str) -> Self {
        let path =
            std::env::temp_dir().join(format!("truth-relabel-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).unwrap();
        TempDir(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write(root: &Path, path: &str, value: &Value) {
    let path = root.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, serde_json::to_string_pretty(value).unwrap()).unwrap();
}

fn git(root: &Path, args: &[&str]) {
    let status = Command::new("git")
        .args(["-c", "user.name=t", "-c", "user.email=t@example.invalid"])
        .args(["-c", "commit.gpgsign=false"])
        .args(args)
        .current_dir(root)
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .status()
        .unwrap();
    assert!(status.success(), "git {args:?}");
}

fn statement(root: &Path, id: &str, label: &str) {
    write(
        root,
        &format!("corpus/statements/{id}.json"),
        &json!({"id": id, "label": label, "paraphrase": label}),
    );
}

/// An argument and its result; `transcription` declares the result's kind.
fn argument(root: &Path, n: u8, premises: &[&str], conclusion: &str, transcription: Option<&str>) {
    let argument = format!("200000{n:02}-0000-4000-8000-000000000000");
    let result = format!("300000{n:02}-0000-4000-8000-000000000000");
    let label = format!("step {n}");
    write(
        root,
        &format!("corpus/arguments/{argument}.json"),
        &json!({"id": argument, "label": label, "premise_statement_ids": premises,
                "conclusion_statement_id": conclusion, "inference_ids": ["INF"],
                "meaning": "m"}),
    );
    let mut record = json!({"id": result, "label": label, "argument_id": argument,
        "status": "verified", "theorem": format!("X.t{n}"),
        "challenge_module": "X.Challenge", "solution_module": "X.Solution",
        "comparator_config": "c.json"});
    if let Some(kind) = transcription {
        record["transcription"] = json!(kind);
    }
    write(root, &format!("corpus/results/{result}.json"), &record);
}

fn relation(root: &Path, n: u8, subject: (&str, &str), predicate: &str, object: &str) -> String {
    let id = format!("400000{n:02}-0000-4000-8000-000000000000");
    write(
        root,
        &format!("corpus/relations/{id}.json"),
        &json!({"id": id, "subject_kind": subject.0, "subject_id": subject.1,
                "predicate": predicate, "object_kind": "statement", "object_id": object}),
    );
    id
}

/// BASE: ROOT <- THEORY, CONTROL (a sound step); THEORY <- FRAME <- WEAK by
/// transcriptions; CONTROL <- DEFENDED by a transcription. WEAK, FRAME,
/// THEORY, DEFENDED and CONTROL are open. HEAD adds the stronger bare leaf
/// STRONG with a verified strength registration STRONG => WEAK, and a rival
/// of DEFENDED refuted by a premise-free verified argument.
fn fixture(root: &Path) {
    git(root, &["init", "-q"]);
    statement(root, ROOT, "ROOT");
    statement(root, WEAK, "K validity");
    statement(root, FRAME, "Frame validity");
    statement(root, THEORY, "Theory consequence");
    statement(root, DEFENDED, "Defended premise");
    statement(root, CONTROL, "Control consequence");
    argument(root, 1, &[THEORY, CONTROL], ROOT, None);
    argument(root, 2, &[WEAK], FRAME, Some("instantiation"));
    argument(root, 3, &[FRAME], THEORY, Some("single_application"));
    argument(root, 4, &[DEFENDED], CONTROL, Some("instantiation"));
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "base"]);
    git(root, &["tag", "BASE"]);

    statement(root, STRONG, "Tautology (stronger bare leaf)");
    argument(root, 5, &[STRONG], WEAK, None);
    let registration = relation(root, 1, ("statement", STRONG), "strengthens", WEAK);
    let path = root.join(format!("corpus/relations/{registration}.json"));
    let mut record: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
    record["verification_result_id"] = json!("30000005-0000-4000-8000-000000000000");
    fs::write(&path, serde_json::to_string_pretty(&record).unwrap()).unwrap();

    statement(root, RIVAL, "Rival of the defended premise");
    relation(root, 2, ("statement", RIVAL), "alternative_to", DEFENDED);
    statement(root, REFUTATION, "Not the rival");
    argument(root, 6, &[], REFUTATION, None);
    relation(
        root,
        3,
        ("argument", "20000006-0000-4000-8000-000000000000"),
        "refutes",
        RIVAL,
    );
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "head"]);
}

fn truth(root: &Path, json: bool, args: &[&str]) -> String {
    let mut command = Command::new(BINARY);
    if json {
        command.arg("--json");
    }
    let output = command
        .arg("--root")
        .arg(root)
        .args(["--frontier-root", ROOT])
        .args(args)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "truth {args:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

/// Every closed statement that is not established rests on some open
/// premise, and an established one on none: `closed_open_leaves` lists
/// exactly the closed, unestablished statements with non-empty leaves, and a
/// rule (d) entry's leaves are empty exactly when it is established.
fn assert_leaf_invariant(report: &Value) {
    let established: Vec<&str> = report["established_statements"]
        .as_array()
        .unwrap()
        .iter()
        .map(|id| id.as_str().unwrap())
        .collect();
    let leaves = report["closed_open_leaves"].as_object().unwrap();
    for statement in report["closed_statements"].as_object().unwrap().keys() {
        let listed = leaves.get(statement);
        assert_eq!(
            listed.is_some(),
            !established.contains(&statement.as_str()),
            "{statement}"
        );
        assert!(listed.is_none_or(|leaves| !leaves.as_array().unwrap().is_empty()));
    }
    for closure in report["closed_via_transcription"].as_array().unwrap() {
        assert_eq!(
            closure["established"] == true,
            closure["open_leaf_statement_ids"]
                .as_array()
                .unwrap()
                .is_empty(),
            "{closure}"
        );
    }
}

/// The review's regression (#1842 P1): S is closed first by rule (d) from
/// WEAK, then re-proved by rule (a) from Q, which is proved from S. The first
/// closing step decides both the label and the leaves, so S and T (rule (d)
/// from S) are relabeling resting on LEAF, never discharge with no leaves.
#[test]
fn a_circular_rule_a_reproof_does_not_hide_the_first_rule_d_step() {
    let directory = TempDir::new("cycle");
    let root = directory.0.as_path();
    git(root, &["init", "-q"]);
    const LEAF: &str = STRONG;
    const S: &str = FRAME;
    const T: &str = THEORY;
    const Q: &str = CONTROL;
    statement(root, ROOT, "ROOT");
    statement(root, LEAF, "Leaf");
    statement(root, WEAK, "Weak");
    statement(root, S, "S");
    statement(root, Q, "Q");
    statement(root, T, "T");
    argument(root, 1, &[T, S], ROOT, None);
    argument(root, 3, &[WEAK], S, Some("instantiation"));
    argument(root, 4, &[S], Q, None);
    argument(root, 5, &[Q], S, None);
    argument(root, 6, &[S], T, Some("instantiation"));
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "base"]);
    git(root, &["tag", "BASE"]);
    argument(root, 2, &[LEAF], WEAK, None);
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "head"]);

    let report: Value =
        serde_json::from_str(&truth(root, true, &["frontier", "--reaching-root"])).unwrap();
    assert_leaf_invariant(&report);
    let closed = &report["closed_statements"];
    assert_eq!(closed[WEAK], "proved");
    assert_eq!(closed[Q], "proved");
    assert_eq!(closed[S], "via_transcription");
    assert_eq!(closed[T], "via_transcription");
    assert_eq!(report["established_statements"], json!([]));
    for statement in [S, T, Q, WEAK] {
        assert_eq!(
            report["closed_open_leaves"][statement],
            json!([LEAF]),
            "{statement}"
        );
    }

    let delta: Value =
        serde_json::from_str(&truth(root, true, &["frontier-diff", "--base", "BASE"])).unwrap();
    let relabeled: Vec<&str> = delta["relabeled_closures"]
        .as_array()
        .unwrap()
        .iter()
        .map(|closure| closure["statement_id"].as_str().unwrap())
        .collect();
    assert_eq!(relabeled, [S, T]);
    assert_eq!(delta["moved"]["bare -> closed"], json!([WEAK, Q]));
    assert_eq!(
        delta["closed_from_open_premises"][Q],
        json!([{"statement_id": LEAF, "status": "bare"}])
    );
}

/// The recheck's ordering artifact (#1842 P2): X is closed first by rule (d)
/// from P, and only afterwards by a genuine rule (a) step from R, which rule
/// (d) closed from P in the same pass and which does not reach back to X. X
/// is `proved` (from open premises: LEAF), not relabeling; R, closed by rule
/// (d) only, is relabeling resting on LEAF.
#[test]
fn a_later_non_circular_rule_a_step_keeps_the_proved_label() {
    let directory = TempDir::new("order");
    let root = directory.0.as_path();
    git(root, &["init", "-q"]);
    const LEAF: &str = STRONG;
    const P: &str = WEAK;
    const X: &str = FRAME;
    const R: &str = THEORY;
    statement(root, ROOT, "ROOT");
    statement(root, LEAF, "Leaf");
    statement(root, P, "P");
    statement(root, X, "X");
    statement(root, R, "R");
    argument(root, 1, &[X, R], ROOT, None);
    argument(root, 3, &[P], X, Some("instantiation"));
    argument(root, 4, &[P], R, Some("instantiation"));
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "base"]);
    git(root, &["tag", "BASE"]);
    argument(root, 2, &[LEAF], P, None);
    argument(root, 5, &[R], X, None);
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "head"]);

    let report: Value =
        serde_json::from_str(&truth(root, true, &["frontier", "--reaching-root"])).unwrap();
    assert_leaf_invariant(&report);
    let closed = &report["closed_statements"];
    assert_eq!(closed[P], "proved");
    assert_eq!(closed[X], "proved");
    assert_eq!(closed[R], "via_transcription");
    let listed: Vec<&str> = report["closed_via_transcription"]
        .as_array()
        .unwrap()
        .iter()
        .map(|closure| closure["statement_id"].as_str().unwrap())
        .collect();
    assert_eq!(listed, [R]);
    assert_eq!(report["closed_open_leaves"][X], json!([LEAF]));

    let delta: Value =
        serde_json::from_str(&truth(root, true, &["frontier-diff", "--base", "BASE"])).unwrap();
    assert_eq!(delta["relabeled_closures"][0]["statement_id"], R);
    assert_eq!(delta["relabeled_closures"].as_array().unwrap().len(), 1);
    assert_eq!(delta["moved"]["bare -> closed"], json!([P, X]));
    assert_eq!(delta["closure_reasons"][X], "proved");
    assert_eq!(
        delta["closed_from_open_premises"][X],
        json!([{"statement_id": LEAF, "status": "bare"}])
    );
}

/// The strength-registration variant of the ordering artifact (#2247 review):
/// X and R both close by rule (d) from P in the same pass, and a verified
/// non-transcription registration R => X derives X from R. The registration
/// loop skips X (already closed), but the derivation still counts: X is
/// `proved`, exactly as with an ordinary argument, and R is relabeling.
#[test]
fn a_skipped_strength_registration_still_keeps_the_proved_label() {
    let directory = TempDir::new("registration");
    let root = directory.0.as_path();
    git(root, &["init", "-q"]);
    const LEAF: &str = STRONG;
    const P: &str = WEAK;
    const X: &str = FRAME;
    const R: &str = THEORY;
    statement(root, ROOT, "ROOT");
    statement(root, LEAF, "Leaf");
    statement(root, P, "P");
    statement(root, X, "X");
    statement(root, R, "R");
    argument(root, 1, &[X, R], ROOT, None);
    argument(root, 3, &[P], X, Some("instantiation"));
    argument(root, 4, &[P], R, Some("instantiation"));
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "base"]);
    git(root, &["tag", "BASE"]);
    argument(root, 2, &[LEAF], P, None);
    argument(root, 5, &[R], X, None);
    let registration = relation(root, 1, ("statement", R), "strengthens", X);
    let path = root.join(format!("corpus/relations/{registration}.json"));
    let mut record: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
    record["verification_result_id"] = json!("30000005-0000-4000-8000-000000000000");
    fs::write(&path, serde_json::to_string_pretty(&record).unwrap()).unwrap();
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "head"]);

    let report: Value =
        serde_json::from_str(&truth(root, true, &["frontier", "--reaching-root"])).unwrap();
    assert_leaf_invariant(&report);
    assert_eq!(
        report["strength_order"][0]["argument_id"],
        "20000005-0000-4000-8000-000000000000"
    );
    let closed = &report["closed_statements"];
    assert_eq!(closed[P], "proved");
    assert_eq!(closed[X], "proved");
    assert_eq!(closed[R], "via_transcription");
    assert_eq!(report["closed_open_leaves"][X], json!([LEAF]));

    let delta: Value =
        serde_json::from_str(&truth(root, true, &["frontier-diff", "--base", "BASE"])).unwrap();
    let relabeled: Vec<&str> = delta["relabeled_closures"]
        .as_array()
        .unwrap()
        .iter()
        .map(|closure| closure["statement_id"].as_str().unwrap())
        .collect();
    assert_eq!(relabeled, [R]);
    assert_eq!(delta["moved"]["bare -> closed"], json!([P, X]));
    assert_eq!(delta["closure_reasons"][X], "proved");
    assert_eq!(
        delta["closed_from_open_premises"][X],
        json!([{"statement_id": LEAF, "status": "bare"}])
    );
}

#[test]
fn transcription_closures_from_an_open_leaf_are_reported_as_relabeling() {
    let directory = TempDir::new("diff");
    let root = directory.0.as_path();
    fixture(root);

    // The closure rules are unchanged: WEAK is proved by rule (a) from the
    // open leaf, FRAME and THEORY close by rule (d), CONTROL by rule (d)
    // from the established DEFENDED.
    let report: Value =
        serde_json::from_str(&truth(root, true, &["frontier", "--reaching-root"])).unwrap();
    assert_leaf_invariant(&report);
    let closed = &report["closed_statements"];
    assert_eq!(closed[WEAK], "proved");
    assert_eq!(closed[FRAME], "via_transcription");
    assert_eq!(closed[THEORY], "via_transcription");
    assert_eq!(closed[DEFENDED], "alternatives_refuted");
    assert_eq!(closed[CONTROL], "via_transcription");
    let leaves = |statement: &str| {
        report["closed_via_transcription"]
            .as_array()
            .unwrap()
            .iter()
            .find(|closure| closure["statement_id"] == statement)
            .map(|closure| {
                (
                    closure["established"].clone(),
                    closure["open_leaf_statement_ids"].clone(),
                )
            })
            .unwrap()
    };
    assert_eq!(leaves(FRAME), (json!(false), json!([STRONG])));
    assert_eq!(leaves(THEORY), (json!(false), json!([STRONG])));
    assert_eq!(leaves(CONTROL), (json!(true), json!([])));

    let delta: Value =
        serde_json::from_str(&truth(root, true, &["frontier-diff", "--base", "BASE"])).unwrap();
    let relabeled: Vec<&str> = delta["relabeled_closures"]
        .as_array()
        .unwrap()
        .iter()
        .map(|closure| closure["statement_id"].as_str().unwrap())
        .collect();
    assert_eq!(relabeled, [FRAME, THEORY]);
    assert_eq!(
        delta["relabeled_closures"][0]["open_leaf_statement_ids"],
        json!([{"statement_id": STRONG, "status": "bare"}])
    );
    let moved: Vec<&str> = delta["moved"]["bare -> closed"]
        .as_array()
        .unwrap()
        .iter()
        .map(|id| id.as_str().unwrap())
        .collect();
    assert_eq!(moved, [WEAK, DEFENDED, CONTROL]);
    assert_eq!(delta["closure_reasons"][WEAK], "proved");
    assert_eq!(delta["closure_reasons"][CONTROL], "via_transcription");

    let text = truth(root, false, &["frontier-diff", "--base", "BASE"]);
    let text = text.replace(&root.display().to_string(), "<root>");
    let golden =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/frontier_relabel.golden.txt");
    if std::env::var_os("TRUTH_GOLDEN_BLESS").is_some() {
        fs::write(&golden, &text).unwrap();
    }
    assert_eq!(text, fs::read_to_string(&golden).expect("golden"), "{text}");
}

/// #2375: the root's naming premise switches from a proof to a transcription
/// that rests on a different set of open leaves. Its downstream transcription
/// changes only leaves. Another premise changes only the rule, and a closure
/// with the same changes off the root path stays out of the delta.
#[test]
fn closed_root_path_statements_report_changes_to_rule_and_open_leaves() {
    let directory = TempDir::new("closed-changes");
    let root = directory.0.as_path();
    const NAMING: &str = FRAME;
    const DOWNSTREAM: &str = THEORY;
    const RULE_ONLY: &str = CONTROL;
    const BRIDGE: &str = WEAK;
    const OLD_LEAF: &str = STRONG;
    const NEW_LEAF: &str = RIVAL;
    const SHARED_LEAF: &str = DEFENDED;
    const OFF_PATH: &str = REFUTATION;
    const GUARD: &str = "10000010-0000-4000-8000-000000000000";

    git(root, &["init", "-q"]);
    for (id, label) in [
        (ROOT, "Root"),
        (NAMING, "Naming premise"),
        (DOWNSTREAM, "Downstream premise"),
        (RULE_ONLY, "Rule-only premise"),
        (BRIDGE, "Bridge"),
        (OLD_LEAF, "Old leaf"),
        (NEW_LEAF, "New leaf"),
        (SHARED_LEAF, "Shared leaf"),
        (OFF_PATH, "Off-path conclusion"),
        (GUARD, "Open root premise"),
    ] {
        statement(root, id, label);
    }
    argument(
        root,
        1,
        &[NAMING, DOWNSTREAM, RULE_ONLY, GUARD],
        ROOT,
        Some("assembly"),
    );
    argument(root, 2, &[OLD_LEAF, SHARED_LEAF], NAMING, None);
    argument(root, 3, &[NAMING], DOWNSTREAM, Some("instantiation"));
    argument(root, 4, &[NEW_LEAF, SHARED_LEAF], BRIDGE, None);
    argument(root, 5, &[BRIDGE], RULE_ONLY, None);
    argument(root, 6, &[OLD_LEAF], OFF_PATH, None);
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "base"]);
    git(root, &["tag", "BASE"]);

    argument(root, 2, &[BRIDGE], NAMING, Some("single_application"));
    argument(root, 5, &[BRIDGE], RULE_ONLY, Some("single_application"));
    argument(root, 6, &[BRIDGE], OFF_PATH, Some("single_application"));
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "head"]);

    let args = ["frontier-diff", "--base", "BASE", "--head", "HEAD"];
    let delta: Value = serde_json::from_str(&truth(root, true, &args)).unwrap();
    assert_eq!(
        delta["closure_changes"],
        json!([
            {"statement_id": NAMING, "base_closure_reason": "proved",
             "head_closure_reason": "via_transcription", "added_open_leaf_statement_ids": [NEW_LEAF],
             "removed_open_leaf_statement_ids": [OLD_LEAF]},
            {"statement_id": DOWNSTREAM, "base_closure_reason": "via_transcription",
             "head_closure_reason": "via_transcription", "added_open_leaf_statement_ids": [NEW_LEAF],
             "removed_open_leaf_statement_ids": [OLD_LEAF]},
            {"statement_id": RULE_ONLY, "base_closure_reason": "proved",
             "head_closure_reason": "via_transcription", "added_open_leaf_statement_ids": [],
             "removed_open_leaf_statement_ids": []},
        ])
    );
    assert_eq!(delta["relabeled_closures"], json!([]));

    let text = truth(root, false, &args);
    assert!(
        text.contains(concat!(
            "closure changes for statements still closed:\n",
            "  Naming premise [10000004]\n",
            "    proved (rule a) -> via transcription (rule d)\n",
            "    open leaves added: New leaf [10000007]\n",
            "    open leaves removed: Old leaf [10000002]\n",
            "  Downstream premise [10000005]\n",
            "    open leaves added: New leaf [10000007]\n",
            "    open leaves removed: Old leaf [10000002]\n",
            "  Rule-only premise [10000008]\n",
            "    proved (rule a) -> via transcription (rule d)\n",
        )),
        "{text}"
    );
}
