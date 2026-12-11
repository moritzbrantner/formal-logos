//! `truth reuse-claims --base REV` as a gate (owner decision 2026-12-11): it
//! exits 1 when a sentence new or changed since REV claims reuse of an
//! earlier result that no changed Lean file backs, and 0 for backlog text,
//! moved text, a backed claim, a corrected sentence, an advisory definition
//! claim and a note that is not about the diff's Lean.

use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

const BINARY: &str = env!("CARGO_BIN_EXE_truth");
const RESULT: &str = "28f1b4f2-2468-4382-99ae-97498f1a98e0";
const DEFINITION: &str = "75d4dd78-c070-4961-8130-6b0d248863c3";
const CLAIM: &str = "The identity result 28f1b4f2 is reused.";

/// A fresh temporary directory, removed on drop.
struct TempDir(PathBuf);

impl TempDir {
    fn new(name: &str) -> Self {
        let path =
            std::env::temp_dir().join(format!("truth-reuse-gate-{name}-{}", std::process::id()));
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

/// The base commit: an earlier result with its theorem, a definition, an
/// old note that already makes the unbacked claim, and an unrelated module.
fn fixture(name: &str) -> TempDir {
    let directory = TempDir::new(name);
    let root = &directory.0;
    git(root, &["init", "-q"]);
    write(
        root,
        &format!("corpus/results/{RESULT}.json"),
        &format!(
            r#"{{"id": "{RESULT}", "theorem": "TruthCore.Results.Old.identityLaws", "solution_module": "TruthCore.Results.Old.Solution"}}"#
        ),
    );
    write(
        root,
        &format!("corpus/definitions/{DEFINITION}.json"),
        &format!(
            r#"{{"id": "{DEFINITION}", "lean_declaration": "TruthCore.Old.RoleRealizer", "note": "A sense."}}"#
        ),
    );
    write(
        root,
        "TruthCore/Results/Old/Solution.lean",
        "namespace TruthCore.Results.Old\ntheorem identityLaws : True := trivial\n",
    );
    write(
        root,
        "TruthCore/Old.lean",
        "namespace TruthCore.Old\ndef RoleRealizer : Prop := True\n",
    );
    write(root, "TruthCore/New.lean", "namespace TruthCore.New\n");
    write(
        root,
        "docs/notes/old.md",
        &format!("# Old (`TruthCore.New`)\n\n{CLAIM}\n"),
    );
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", "base"]);
    directory
}

fn run(root: &Path, json: bool) -> Output {
    let mut command = Command::new(BINARY);
    command.arg("--root").arg(root);
    if json {
        command.arg("--json");
    }
    command
        .args(["reuse-claims", "--base", "HEAD"])
        .output()
        .unwrap()
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

#[test]
fn a_new_unbacked_claim_fails_and_each_honest_resolution_passes() {
    let directory = fixture("new");
    let root = &directory.0;
    // The diff changes Lean without using the result and adds the claim.
    write(
        root,
        "TruthCore/New.lean",
        "namespace TruthCore.New\ntheorem again : True := trivial\n",
    );
    // A note that does not name the changed module is not about this diff
    // (an audit, a plan): its claim is counted, not checked.
    write(root, "docs/notes/new.md", &format!("# Audit\n\n{CLAIM}\n"));
    let output = run(root, false);
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
    assert!(stdout(&output).contains("0 unbacked, 1 unchecked"));
    // The research note of the module: the claim is checked and fails.
    write(
        root,
        "docs/notes/new.md",
        &format!("# New (`TruthCore.New`)\n\n{CLAIM}\n"),
    );
    let output = run(root, false);
    assert_eq!(output.status.code(), Some(1));
    let text = stdout(&output);
    assert!(
        text.contains(&format!(
            "fail: reuse: docs/notes/new.md:3: \"{CLAIM}\" claims reuse (reused) of result 28f1b4f2 (TruthCore.Results.Old.identityLaws); no changed Lean file names it or imports TruthCore.Results.Old.Solution"
        )),
        "{text}"
    );
    assert!(text.contains(
        "reuse-claims: FAILED: 1 reuse claim in new or changed prose is not backed by Lean."
    ));
    assert!(text.contains("  1. back the claim in Lean"));
    assert!(text.contains("  2. correct the prose to what was done"));
    assert!(text.contains("  3. if earlier work does the reuse"));

    // --json: exit 1 and a `reuse_gate` error object.
    let output = run(root, true);
    assert_eq!(output.status.code(), Some(1));
    let error: Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(error["error"]["code"], "reuse_gate");
    assert_eq!(error["error"]["failing"], 1);
    assert_eq!(error["error"]["ok"], false);

    // Resolution 1: the changed Lean names the theorem.
    write(
        root,
        "TruthCore/New.lean",
        "import TruthCore.Results.Old.Solution\nnamespace TruthCore.New\ntheorem again : True := TruthCore.Results.Old.identityLaws\n",
    );
    let output = run(root, false);
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
    assert!(stdout(&output).contains("backed: docs/notes/new.md:3:"));

    // Resolution 2: the prose says what was done.
    write(
        root,
        "TruthCore/New.lean",
        "namespace TruthCore.New\ntheorem again : True := trivial\n",
    );
    write(
        root,
        "docs/notes/new.md",
        "# New (`TruthCore.New`)\n\n`again` restates the identity result 28f1b4f2 for the new carrier; it does not reuse it.\n",
    );
    let output = run(root, false);
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));

    // Resolution 3: the reuse is the earlier result's own, and its Solution
    // is where the claim is checked (here it names its own theorem).
    write(
        root,
        "docs/notes/new.md",
        &format!("# New (`TruthCore.New`)\n\nResult {RESULT} composes `identityLaws`.\n"),
    );
    let output = run(root, false);
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
    assert!(stdout(&output).contains("TruthCore/Results/Old/Solution.lean: names identityLaws"));
}

#[test]
fn backlog_moved_text_and_definition_claims_do_not_fail() {
    let directory = fixture("backlog");
    let root = &directory.0;
    write(
        root,
        "TruthCore/New.lean",
        "namespace TruthCore.New\ntheorem again : True := trivial\n",
    );
    // The old note gains an unrelated paragraph; its claim is backlog.
    write(
        root,
        "docs/notes/old.md",
        &format!("# Old (`TruthCore.New`)\n\n{CLAIM}\n\nA new paragraph about something else.\n"),
    );
    let output = run(root, false);
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
    assert!(stdout(&output).contains("0 reuse claims"));

    // The note is renamed: the sentence moved, nobody wrote it.
    fs::rename(
        root.join("docs/notes/old.md"),
        root.join("docs/notes/renamed.md"),
    )
    .unwrap();
    let output = run(root, false);
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));

    // Rewording the claim makes it changed prose: it fails.
    write(
        root,
        "docs/notes/renamed.md",
        "# Old (`TruthCore.New`)\n\nThe identity result 28f1b4f2 is reused here as well.\n",
    );
    assert_eq!(run(root, false).status.code(), Some(1));
    write(
        root,
        "docs/notes/renamed.md",
        &format!("# Old (`TruthCore.New`)\n\n{CLAIM}\n"),
    );

    // An unbacked claim on a definition (a sense) is advisory.
    write(
        root,
        "docs/notes/sense.md",
        "# Sense (`TruthCore.New`)\n\nIt reuses the role/realizer distinction 75d4dd78.\n",
    );
    let output = run(root, false);
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
    let text = stdout(&output);
    assert!(
        text.contains("scout: reuse: docs/notes/sense.md:3:"),
        "{text}"
    );
    assert!(!text.contains("fail: reuse:"));
}

#[test]
fn without_changed_lean_claims_are_unchecked_and_pass() {
    let directory = fixture("unchecked");
    let root = &directory.0;
    write(
        root,
        "docs/notes/new.md",
        &format!("# New (`TruthCore.New`)\n\n{CLAIM}\n"),
    );
    let output = run(root, false);
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
    assert!(stdout(&output).contains("1 unchecked"));
}
