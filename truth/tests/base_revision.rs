//! "Head rules on base data" (owner decision for #954 R3, 2026-11-16):
//! `frontier-diff`, `thickness --base` and `orphans --base` read the base
//! revision's committed corpus and Lean sources from a `git archive` extract
//! and judge them with this binary's own rules. The base revision's own
//! tooling is never run: here its `scripts/corpus.py` fails if anything
//! executes it, and the base's data still yields a delta.

use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

const BINARY: &str = env!("CARGO_BIN_EXE_truth");
const ROOT: &str = "11111111-1111-4111-8111-111111111111";
const A: &str = "22222222-2222-4222-8222-222222222222";
const ARGUMENT: &str = "33333333-3333-4333-8333-333333333333";

/// A fresh temporary directory, removed on drop.
struct TempDir(PathBuf);

impl TempDir {
    fn new(name: &str) -> Self {
        let path =
            std::env::temp_dir().join(format!("truth-base-revision-{name}-{}", std::process::id()));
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

fn write(root: &Path, path: &str, text: &str) {
    let path = root.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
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

/// BASE: ROOT and A, and a `scripts/corpus.py` that fails when run. HEAD
/// (committed as `HEAD`, and the working tree): a verified argument ROOT <- A.
fn fixture(directory: &Path) {
    git(directory, &["init", "-q"]);
    write(
        directory,
        "corpus/statements/root.json",
        &format!(r#"{{"id": "{ROOT}", "label": "ROOT", "paraphrase": "ROOT"}}"#),
    );
    write(
        directory,
        "corpus/statements/a.json",
        &format!(r#"{{"id": "{A}", "label": "A", "paraphrase": "A"}}"#),
    );
    write(
        directory,
        "scripts/corpus.py",
        "import sys\nsys.exit('the base revision tooling must not run')\n",
    );
    git(directory, &["add", "-A"]);
    git(directory, &["commit", "-qm", "base"]);
    git(directory, &["tag", "BASE"]);
    write(
        directory,
        "corpus/arguments/arg.json",
        &format!(
            r#"{{"id": "{ARGUMENT}", "label": "ROOT, from A", "premise_statement_ids": ["{A}"],
                "conclusion_statement_id": "{ROOT}", "inference_ids": ["INF"], "meaning": "m"}}"#
        ),
    );
    write(
        directory,
        "corpus/results/res.json",
        &format!(
            r#"{{"id": "44444444-4444-4444-8444-444444444444", "label": "ROOT, from A",
                "argument_id": "{ARGUMENT}", "status": "verified", "theorem": "X.t",
                "challenge_module": "X.Challenge", "solution_module": "X.Solution",
                "comparator_config": "c.json"}}"#
        ),
    );
    git(directory, &["add", "-A"]);
    git(directory, &["commit", "-qm", "head"]);
}

fn truth(root: &Path, args: &[&str]) -> Value {
    let output = Command::new(BINARY)
        .args(["--json", "--root"])
        .arg(root)
        .args(["--frontier-root", "ROOT"])
        .args(args)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "truth {args:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

#[test]
fn base_revisions_are_judged_by_the_head_rules() {
    let directory = TempDir::new("rules");
    let root = directory.0.as_path();
    fixture(root);

    for head in [None, Some("HEAD")] {
        let mut args = vec!["frontier-diff", "--base", "BASE"];
        args.extend(head.iter().flat_map(|head| ["--head", *head]));
        let delta = truth(root, &args);
        assert_eq!(delta["engines"]["base"], "rust");
        assert_eq!(delta["engines"]["head"], "rust");
        assert_eq!(delta["base_counts"]["open"], 0);
        assert_eq!(delta["head_counts"]["open"], 1);
        assert_eq!(delta["bare_added"], serde_json::json!([A]));
        assert_eq!(delta["head_cheapest_route"]["argument_id"], ARGUMENT);
    }

    let thickness = truth(root, &["thickness", "--base", "BASE"]);
    assert_eq!(thickness["engines"]["base"], "rust");
    assert_eq!(
        thickness["delta"]["summary"]["derivation_count"],
        serde_json::json!([0, 1])
    );

    let orphans = truth(root, &["orphans", "--base", "BASE"]);
    assert_eq!(orphans["engines"]["base"], "rust");
    assert_eq!(orphans["base_count"], 0);
    assert!(orphans["base_error"].is_null());
}

/// The connectivity gate reads the base from Git like the other `--base`
/// commands: HEAD joins A to ROOT, so nothing new is disconnected; a new
/// unconnected statement in the working tree fails it (exit 1, listed as
/// `label [uuid8]`) until it records a connection plan.
#[test]
fn the_connectivity_gate_fails_on_new_disconnection_only() {
    let directory = TempDir::new("connectivity");
    let root = directory.0.as_path();
    fixture(root);
    let gate = truth(root, &["connectivity", "--base", "BASE"]);
    assert_eq!(gate["passed"], true);
    assert_eq!(gate["new_statements"], 0);

    const NEW: &str = "55555555-5555-4555-8555-555555555555";
    write(
        root,
        "corpus/statements/new.json",
        &format!(r#"{{"id": "{NEW}", "label": "NEW", "paraphrase": "NEW"}}"#),
    );
    // An attempt naming NEW together with the connected A is not typed
    // contact: the gate still fails.
    write(
        root,
        "corpus/attempts/attempt.json",
        &format!(
            r#"{{"id": "66666666-6666-4666-8666-666666666666", "statement_ids": ["{A}", "{NEW}"]}}"#
        ),
    );
    let output = Command::new(BINARY)
        .args(["--root"])
        .arg(root)
        .args(["--frontier-root", "ROOT", "connectivity", "--base", "BASE"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(
        text.contains(
            "NEW [55555555]: new statement outside the root component; no connection plan"
        ),
        "{text}"
    );

    // A plan with only a target (no bridge, no blocker) is not a valid plan,
    // although its target is in the root component: the gate still fails.
    write(
        root,
        "corpus/statements/new.json",
        &format!(
            r#"{{"id": "{NEW}", "label": "NEW", "paraphrase": "NEW",
                "connection_plan": {{"target_statement_id": "{A}"}}}}"#
        ),
    );
    let output = Command::new(BINARY)
        .args(["--root"])
        .arg(root)
        .args(["--frontier-root", "ROOT", "connectivity", "--base", "BASE"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(
        text.contains(
            "NEW [55555555]: new statement outside the root component; invalid connection plan: \
             connection_plan.missing_bridge must be a non-empty string"
        ),
        "{text}"
    );

    write(
        root,
        "corpus/statements/new.json",
        &format!(
            r#"{{"id": "{NEW}", "label": "NEW", "paraphrase": "NEW", "connection_plan": {{
                "target_statement_id": "{A}", "missing_bridge": "NEW implies A.",
                "blocker": "No shared vocabulary yet."}}}}"#
        ),
    );
    let gate = truth(root, &["connectivity", "--base", "BASE"]);
    assert_eq!(gate["passed"], true);
    assert_eq!(gate["judged"][0]["status"], "planned");
}

#[test]
fn an_unreadable_base_revision_is_a_revision_error() {
    let directory = TempDir::new("error");
    let root = directory.0.as_path();
    fixture(root);
    for command in ["frontier-diff", "connectivity"] {
        let output = Command::new(BINARY)
            .args(["--json", "--root"])
            .arg(root)
            .args([command, "--base", "NO-SUCH-REVISION"])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{command}");
        let error: Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(error["error"]["code"], "revision_error", "{command}");
    }
}

/// The placement gate (`orphans --base REV --gate`) reads the base from Git:
/// HEAD's result reaches ROOT, so nothing is judged unplaced; a new verified
/// result in the working tree whose conclusion reaches nothing fails it
/// (exit 1, in text and in `--json`) until its conclusion records a
/// connection plan to a root-path statement.
#[test]
fn the_placement_gate_fails_on_new_unplaced_results() {
    let directory = TempDir::new("placement");
    let root = directory.0.as_path();
    fixture(root);
    let gate = truth(root, &["orphans", "--base", "BASE", "--gate"]);
    assert_eq!(gate["passed"], true);
    assert_eq!(gate["judged_state_counts"]["reaching"], 1);
    assert_eq!(gate["backlog_count"], 0);

    const NEW: &str = "55555555-5555-4555-8555-555555555555";
    const NEW_ARGUMENT: &str = "77777777-7777-4777-8777-777777777777";
    write(
        root,
        "corpus/statements/new.json",
        &format!(r#"{{"id": "{NEW}", "label": "NEW", "paraphrase": "NEW"}}"#),
    );
    write(
        root,
        "corpus/arguments/new.json",
        &format!(
            r#"{{"id": "{NEW_ARGUMENT}", "label": "NEW, from A", "premise_statement_ids": ["{A}"],
                "conclusion_statement_id": "{NEW}", "inference_ids": ["INF"], "meaning": "m"}}"#
        ),
    );
    write(
        root,
        "corpus/results/new.json",
        &format!(
            r#"{{"id": "88888888-8888-4888-8888-888888888888", "label": "NEW, from A",
                "argument_id": "{NEW_ARGUMENT}", "status": "verified", "theorem": "Y.t",
                "challenge_module": "Y.Challenge", "solution_module": "Y.Solution",
                "comparator_config": "c.json"}}"#
        ),
    );
    let run = |json: bool| {
        let mut command = Command::new(BINARY);
        if json {
            command.arg("--json");
        }
        command
            .arg("--root")
            .arg(root)
            .args([
                "--frontier-root",
                "ROOT",
                "orphans",
                "--base",
                "BASE",
                "--gate",
            ])
            .output()
            .unwrap()
    };
    let output = run(false);
    assert_eq!(output.status.code(), Some(1));
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(text.contains(": FAILED"), "{text}");
    assert!(
        text.contains("  NEW [55555555] (result NEW, from A [88888888]; new result)"),
        "{text}"
    );
    assert!(text.contains("Contrived edges and tautological bridges are not acceptable"));
    let output = run(true);
    assert_eq!(output.status.code(), Some(1));
    let error: Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(error["error"]["code"], "placement_gate");
    assert_eq!(error["error"]["passed"], false);
    assert_eq!(
        error["error"]["offending"][0]["conclusion_statement_id"],
        NEW
    );
    assert_eq!(error["error"]["offending"][0]["change"], "new");

    write(
        root,
        "corpus/statements/new.json",
        &format!(
            r#"{{"id": "{NEW}", "label": "NEW", "paraphrase": "NEW", "connection_plan": {{
                "target_statement_id": "{A}", "missing_bridge": "NEW implies A.",
                "blocker": "No shared vocabulary yet."}}}}"#
        ),
    );
    let gate = truth(root, &["orphans", "--base", "BASE", "--gate"]);
    assert_eq!(gate["passed"], true);
    assert_eq!(gate["judged_state_counts"]["planned"], 1);

    let output = run_args(root, &["orphans", "--base", "NO-SUCH-REVISION", "--gate"]);
    assert_eq!(output.status.code(), Some(1));
    let error: Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(error["error"]["code"], "revision_error");

    for (args, message) in [
        (&["orphans", "--gate"][..], "--gate requires --base REV"),
        (
            &["orphans", "--base", "BASE", "--all"][..],
            "--base and --by/--senses/--standings/--all are alternatives",
        ),
        (
            &["orphans", "--standings", "--senses"][..],
            "--standings and --by/--senses/--all are alternatives",
        ),
        (
            &["connectivity", "--base", "BASE", "--gate"][..],
            "--gate applies only to orphans --base",
        ),
    ] {
        let output = run_args(root, args);
        assert_eq!(output.status.code(), Some(2), "{args:?}");
        let error: Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(error["error"]["code"], "usage", "{args:?}");
        assert_eq!(error["error"]["message"], message, "{args:?}");
    }
}

/// `truth --json --root ROOT ARGS...`, whatever its exit code.
fn run_args(root: &Path, args: &[&str]) -> std::process::Output {
    Command::new(BINARY)
        .args(["--json", "--root"])
        .arg(root)
        .args(args)
        .output()
        .unwrap()
}

/// `orphans --base REV` (the CI job summary) leads with identities: one
/// result newly disconnected (its rival relation is gone) and one newly
/// placed (its conclusion gains a connection plan), each with its old and new
/// standing, the counts only on a closing scale diagnostic; `no change` when
/// nothing changed. Golden text (#2245).
#[test]
fn orphans_base_reports_placement_changes_by_identity() {
    let directory = TempDir::new("orphan-changes");
    let root = directory.0.as_path();
    fixture(root);
    const X: &str = "55555555-5555-4555-8555-555555555555";
    const Y: &str = "66666666-6666-4666-8666-666666666666";
    let statement = |id: &str, label: &str, plan: &str| {
        write(
            root,
            &format!("corpus/statements/{label}.json"),
            &format!(r#"{{"id": "{id}", "label": "{label}", "paraphrase": "{label}"{plan}}}"#),
        );
    };
    let result = |n: u8, label: &str, conclusion: &str| {
        let argument = format!("{n}{n}{n}{n}{n}{n}{n}{n}-0000-4000-8000-00000000000{n}");
        let result = format!("{n}{n}{n}{n}{n}{n}{n}{n}-0000-4000-8000-10000000000{n}");
        write(
            root,
            &format!("corpus/arguments/{label}.json"),
            &format!(
                r#"{{"id": "{argument}", "label": "{label}, from A", "premise_statement_ids": ["{A}"],
                    "conclusion_statement_id": "{conclusion}", "inference_ids": ["INF"], "meaning": "m"}}"#
            ),
        );
        write(
            root,
            &format!("corpus/results/{label}.json"),
            &format!(
                r#"{{"id": "{result}", "label": "{label}, from A", "argument_id": "{argument}",
                    "status": "verified", "theorem": "{label}.t", "challenge_module": "{label}.Challenge",
                    "solution_module": "{label}.Solution", "comparator_config": "c.json"}}"#
            ),
        );
    };
    statement(X, "X", "");
    statement(Y, "Y", "");
    result(7, "X", X);
    result(8, "Y", Y);
    // At BASE, X is a placed rival of ROOT; Y is unplaced.
    write(
        root,
        "corpus/relations/rival.json",
        &format!(
            r#"{{"id": "99999999-9999-4999-8999-999999999999", "subject_kind": "statement",
                "subject_id": "{X}", "predicate": "alternative_to", "object_kind": "statement",
                "object_id": "{ROOT}"}}"#
        ),
    );
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "rival"]);
    git(root, &["tag", "-f", "BASE"]);
    let text = |root: &Path| {
        let output = Command::new(BINARY)
            .arg("--root")
            .arg(root)
            .args(["--frontier-root", "ROOT", "orphans", "--base", "BASE"])
            .output()
            .unwrap();
        assert!(output.status.success());
        String::from_utf8(output.stdout).unwrap()
    };
    assert_eq!(
        text(root),
        "result placement changes for ROOT [11111111] since BASE (placement is plumbing, not \
         warrant)\nno change\n"
    );

    // The working tree drops the rival relation and plans Y -> A.
    fs::remove_file(root.join("corpus/relations/rival.json")).unwrap();
    statement(
        Y,
        "Y",
        &format!(
            r#", "connection_plan": {{"target_statement_id": "{A}",
                "missing_bridge": "Y implies A.", "blocker": "No shared vocabulary yet."}}"#
        ),
    );
    assert_eq!(
        text(root),
        "\
result placement changes for ROOT [11111111] since BASE (placement is plumbing, not warrant)
now planned:
  Y, from A [88888888] (conclusion Y [66666666]): unplaced -> planned
now unplaced (none of the four standings):
  X, from A [77777777] (conclusion X [55555555]): connected only (placed rival) -> unplaced
diagnostic (scale, not progress): verified results not reaching the root 2 -> 2
"
    );
    let report = truth(root, &["orphans", "--base", "BASE"]);
    assert_eq!(report["changed"], true);
    assert_eq!(report["changes"][1]["base"]["state"], "placed_rival");
    assert_eq!(report["changes"][1]["head"]["standing"], "unplaced");
    assert_eq!(
        (report["base_count"].as_u64(), report["head_count"].as_u64()),
        (Some(2), Some(2))
    );
}

const GATE: [&str; 4] = ["lexicon", "check", "--base", "BASE"];

/// `truth lexicon check --base BASE`, which must pass.
fn lexicon_gate(root: &Path) -> Value {
    let output = run_args(root, &GATE);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stdout)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

/// The diff-scoped lexicon gate (#1652) reads the base from Git like the
/// other `--base` gates: untraced prose the base already had is not judged;
/// a statement new since the base fails (exit 1, `lexicon_gate`) until its
/// words are traced, and only while `strict` is set.
#[test]
fn the_lexicon_gate_fails_on_new_untraced_prose_only() {
    let directory = TempDir::new("lexicon");
    let root = directory.0.as_path();
    git(root, &["init", "-q"]);
    let config = |strict: bool| {
        format!(
            r#"{{"schema_version": 1, "strict": {strict}, "strict_token_coverage": 0.95, "strict_scope": "changed"}}"#
        )
    };
    write(root, "corpus/lexicon-config.json", &config(true));
    const ENTRY: &str = "44444444-4444-4444-8444-444444444444";
    write(
        root,
        &format!("corpus/lexicon/{ENTRY}.json"),
        &format!(
            r#"{{"id": "{ENTRY}", "label": "fixture (ordinary)", "lemma": "fixture", "class": "ordinary", "gloss": "A test record."}}"#
        ),
    );
    write(
        root,
        "corpus/statements/a.json",
        &format!(r#"{{"id": "{A}", "label": "A", "paraphrase": "Untraced legacy prose."}}"#),
    );
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "base"]);
    git(root, &["tag", "BASE"]);

    let passed = lexicon_gate(root);
    assert_eq!(passed["ok"], true);
    assert_eq!(passed["changed_fields"], 0);
    assert_eq!(passed["earlier_fields"], 1);
    assert_eq!(passed["scout"]["records"], 0);
    // No lexicon entry is new or changed its senses or forms; the base
    // lexicon loaded.
    assert_eq!(
        (
            passed["sense_changes"].clone(),
            passed["trace_changes"].clone(),
            passed["sense_changes_skipped"].clone()
        ),
        (serde_json::json!([]), serde_json::json!([]), Value::Null)
    );

    let new = format!(r#"{{"id": "{ROOT}", "label": "ROOT", "paraphrase": "Fixture prose."}}"#);
    write(root, "corpus/statements/root.json", &new);
    let failed = run_args(root, &GATE);
    assert_eq!(failed.status.code(), Some(1));
    let error: Value = serde_json::from_slice(&failed.stderr).unwrap();
    assert_eq!(error["error"]["code"], "lexicon_gate", "{error}");
    assert!(
        error["error"]["message"]
            .as_str()
            .unwrap()
            .contains("root.json: paraphrase: 1 untraced word: 'prose'"),
        "{error}"
    );
    // Not strict: the same finding is a warning and the gate passes.
    write(root, "corpus/lexicon-config.json", &config(false));
    let warned = lexicon_gate(root);
    assert_eq!(
        (warned["ok"].clone(), warned["failing_fields"].clone()),
        (true.into(), 1.into())
    );
    write(root, "corpus/lexicon-config.json", &config(true));
    write(
        root,
        "corpus/statements/root.json",
        &format!(r#"{{"id": "{ROOT}", "label": "ROOT", "paraphrase": "Fixture."}}"#),
    );
    assert_eq!(lexicon_gate(root)["ok"], true);
    // The scout report (advisory) lists what an edited record leaves in its
    // unchanged prose; a statement has one prose field, so it lists nothing,
    // and the report never changes the exit code.
    write(
        root,
        "corpus/statements/a.json",
        &format!(r#"{{"id": "{A}", "label": "A", "paraphrase": "Fixture."}}"#),
    );
    let scout = lexicon_gate(root);
    assert_eq!(
        (
            scout["scout"]["records"].clone(),
            scout["scout"]["fields"].clone()
        ),
        (2.into(), 0.into())
    );
    assert_eq!(scout["scout"]["lines"], serde_json::json!([]));
}

/// The lexicon gate names the committed reviews (docs/reviews) of every
/// sense a change attaches, not only of the changed entry: a sense added to
/// an existing entry, and the senses of a new entry, so a sibling entry
/// taking a sense a review rejected for another word still meets that
/// review.
#[test]
fn the_lexicon_gate_names_reviews_of_attached_senses() {
    let directory = TempDir::new("lexicon-reviews");
    let root = directory.0.as_path();
    git(root, &["init", "-q"]);
    write(
        root,
        "corpus/lexicon-config.json",
        r#"{"schema_version": 1, "strict": false, "strict_token_coverage": 0.95, "strict_scope": "changed"}"#,
    );
    const ENTRY: &str = "44444444-4444-4444-8444-444444444444";
    const SIBLING: &str = "55555555-5555-4555-8555-555555555555";
    const FIRST: &str = "77777777-7777-4777-8777-777777777777";
    const SENSE: &str = "beb654a7-6666-4666-8666-666666666666";
    for (id, label) in [
        (FIRST, "CAUSE_1: first sense"),
        (SENSE, "CAUSE_9: bundled sense"),
    ] {
        write(
            root,
            &format!("corpus/definitions/{id}.json"),
            &format!(
                r#"{{"id": "{id}", "label": "{label}", "term": "cause", "definition": "A sense.", "basis": "stipulative", "note": "fixture"}}"#
            ),
        );
    }
    let entry = |id: &str, lemma: &str, senses: &str| {
        write(
            root,
            &format!("corpus/lexicon/{id}.json"),
            &format!(
                r#"{{"id": "{id}", "label": "{lemma} (technical)", "lemma": "{lemma}", "class": "technical", "definition_ids": [{senses}]}}"#
            ),
        );
    };
    entry(ENTRY, "cause", &format!("\"{FIRST}\""));
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "base"]);
    git(root, &["tag", "BASE"]);

    let review = |root: &Path| {
        write(
            root,
            "docs/reviews/pr-0007.md",
            "---\npr: 7\ntitle: Fixture\nkind: full\nreviewed: 2026-12-09\nreviewer: fixture\n\
             verdict: repair\nrepairs: none\nrecords: none\n---\n\n## P1-1\n\n\
             - beb654a7 bundles two senses; do not attach it to cause.\n",
        );
    };
    review(root);
    entry(ENTRY, "cause", &format!("\"{FIRST}\", \"{SENSE}\""));
    entry(SIBLING, "causation", &format!("\"{SENSE}\""));
    // A new entry reaching the sense only through a listed disambiguation's
    // sense definitions.
    const VIA: &str = "88888888-8888-4888-8888-888888888888";
    const DISAMBIGUATION: &str = "99999999-9999-4999-8999-999999999999";
    write(
        root,
        &format!("corpus/disambiguations/{DISAMBIGUATION}.json"),
        &format!(
            r#"{{"id": "{DISAMBIGUATION}", "label": "CAUSE", "term": "cause", "term_label": "CAUSE",
                "resolution": "fixture", "sense_definition_ids": ["{FIRST}", "{SENSE}"],
                "senses": [{{"id": "aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa", "label": "CAUSE_1", "definition_id": "{FIRST}"}},
                           {{"id": "bbbbbbbb-bbbb-4bbb-8bbb-bbbbbbbbbbbb", "label": "CAUSE_9", "definition_id": "{SENSE}"}}]}}"#
        ),
    );
    write(
        root,
        &format!("corpus/lexicon/{VIA}.json"),
        &format!(
            r#"{{"id": "{VIA}", "label": "causal (technical)", "lemma": "causal", "class": "technical", "definition_ids": ["{FIRST}"], "disambiguation_ids": ["{DISAMBIGUATION}"]}}"#
        ),
    );
    let output = Command::new(BINARY)
        .arg("--root")
        .arg(root)
        .args(["lexicon", "check", "--base", "BASE"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    for path in [
        format!("corpus/lexicon/{ENTRY}.json"),
        format!("corpus/lexicon/{SIBLING}.json"),
        format!("corpus/lexicon/{VIA}.json"),
    ] {
        assert!(
            text.contains(&format!(
                "review: lexicon: {path}: earlier reviews name the sense beb654a7 this change \
                 attaches; read them before attaching it: docs/reviews/pr-0007.md (PR #7, lines 14)"
            )),
            "{text}"
        );
    }
    let report = lexicon_gate(root);
    let mentions = report["review_mentions"].as_array().unwrap();
    assert_eq!(mentions.len(), 1, "{report}");
    assert_eq!(
        (mentions[0]["id"].clone(), mentions[0]["role"].clone()),
        (SENSE.into(), "attached sense".into())
    );
    // `lexicon show` reaches the same review through the disambiguation.
    let shown = run_args(root, &["lexicon", "show", "causal"]);
    let shown: Value = serde_json::from_slice(&shown.stdout).unwrap();
    let hit = shown["review_mentions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|hit| hit["id"] == SENSE)
        .expect("review of the admitted sense");
    assert_eq!(hit["role"], "sense through a listed disambiguation");
}
