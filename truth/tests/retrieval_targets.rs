//! What the retrieval commands accept as a target and how they lead their
//! output, on the sense fixture of the `check` golden
//! `test_conclusion_bridge_and_control_are_accepted` (three arguments
//! conclude C):
//!
//! - every command resolves a uuid, an unambiguous uuid prefix of eight or
//!   more hex digits, a legacy id and a label to the same record, and an
//!   ambiguous prefix lists its candidates;
//! - `context` on a statement several arguments conclude lists them with
//!   label, short id and premise count (exit 2, as before);
//! - `dossier`, `context` and `inspect` print the record's repository path.

use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

const BINARY: &str = env!("CARGO_BIN_EXE_truth");
const GOLDEN: &str = "tests/golden/check/test_conclusion_bridge_and_control_are_accepted.json";
const C: &str = "b5a9b5d5-55b7-52aa-9e52-ef7d46305fc5";
const ARG_BC: &str = "79139f8b-4871-5213-9292-b73e0ee11a7d";
/// A second statement sharing C's first eight digits.
const TWIN: &str = "b5a9b5d5-0000-4000-8000-000000000001";

struct Fixture(PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn fixture(name: &str) -> Fixture {
    let golden: Value = serde_json::from_str(
        &fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(GOLDEN)).unwrap(),
    )
    .unwrap();
    let root = std::env::temp_dir().join(format!(
        "truth-retrieval-targets-{name}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&root);
    for (path, text) in golden["base"].as_object().unwrap() {
        let target = root.join(path);
        fs::create_dir_all(target.parent().unwrap()).unwrap();
        fs::write(target, text.as_str().unwrap()).unwrap();
    }
    Fixture(root)
}

/// Runs `truth`; the commands that read the frontier get the fixture's root.
fn truth(root: &Path, args: &[&str]) -> Output {
    let rooted = args
        .iter()
        .any(|arg| ["dossier", "context", "semantics"].contains(arg));
    Command::new(BINARY)
        .arg("--root")
        .arg(root)
        .args(args)
        .args(if rooted {
            &["--frontier-root", C][..]
        } else {
            &[]
        })
        .output()
        .unwrap()
}

fn stdout(output: &Output) -> String {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout.clone()).unwrap()
}

#[test]
fn every_id_form_names_the_same_statement() {
    let fixture = fixture("forms");
    let root = &fixture.0;
    for command in ["dossier", "related", "inspect", "tree", "semantics"] {
        let full = stdout(&truth(root, &["--json", command, C]));
        for token in ["b5a9b5d5", "b5a9b5d5-55b7", "STMT-C", "C", "c"] {
            assert_eq!(
                stdout(&truth(root, &["--json", command, token])),
                full,
                "{command} {token}"
            );
        }
        // Fewer than eight digits is not a prefix.
        let short = truth(root, &[command, "b5a9b5d"]);
        assert_eq!(short.status.code(), Some(3), "{command}");
    }
    // `context` takes an argument by prefix, legacy id and label alike.
    let full = stdout(&truth(root, &["--json", "context", ARG_BC]));
    for token in ["79139f8b", "ARG-BC", "C, from B (2)"] {
        assert_eq!(
            stdout(&truth(root, &["--json", "context", token])),
            full,
            "{token}"
        );
    }
}

#[test]
fn an_ambiguous_prefix_lists_its_candidates() {
    let fixture = fixture("ambiguous");
    let root = &fixture.0;
    fs::write(
        root.join("corpus/statements/09-twin.json"),
        json!({"id": TWIN, "label": "Twin", "paraphrase": "Twin"}).to_string(),
    )
    .unwrap();
    for command in ["dossier", "related", "inspect", "tree", "context"] {
        let output = truth(root, &["--json", command, "b5a9b5d5"]);
        assert_eq!(output.status.code(), Some(3), "{command}");
        let error: Value = serde_json::from_slice(&output.stderr).unwrap();
        let error = &error["error"];
        let ids: Vec<&str> = error["candidates"]
            .as_array()
            .unwrap()
            .iter()
            .map(|candidate| candidate["id"].as_str().unwrap())
            .collect();
        assert_eq!(ids, [TWIN, C], "{command}");
        let message = error["message"].as_str().unwrap();
        assert!(
            message.contains("names several records")
                && message.contains("Twin [b5a9b5d5]")
                && message.contains("C [b5a9b5d5]")
                && message.contains("pass more of the uuid"),
            "{command}: {message}"
        );
    }
    // One more digit decides; the full uuid and the label never were ambiguous.
    for token in ["b5a9b5d5-5", C, "STMT-C"] {
        let text = stdout(&truth(root, &["dossier", token]));
        assert!(text.starts_with("C [b5a9b5d5]\n"), "{token}: {text}");
    }
    assert!(stdout(&truth(root, &["dossier", "b5a9b5d5-0"])).starts_with("Twin [b5a9b5d5]\n"));
}

#[test]
fn context_lists_the_arguments_concluding_a_statement() {
    let fixture = fixture("several");
    let root = &fixture.0;
    for token in [C, "b5a9b5d5", "STMT-C"] {
        let output = truth(root, &["context", token]);
        assert_eq!(output.status.code(), Some(2), "{token}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            "truth: C [b5a9b5d5] is concluded by several arguments; choose one (truth context \
             ID, the 8-digit prefix suffices; truth brief b5a9b5d5 compares them):\n  \
             5a7649a5  C, from B (1 premise; 0 results)\n  \
             79139f8b  C, from B (2) (1 premise; 1 result)\n  \
             9cefd03a  control argument (0 premises; 0 results)\n",
            "{token}"
        );
    }
    let output = truth(root, &["--json", "context", C]);
    assert_eq!(output.status.code(), Some(2));
    let error: Value = serde_json::from_slice(&output.stderr).unwrap();
    let error = &error["error"];
    assert_eq!(error["code"], "invalid_target");
    let candidates = error["candidates"].as_array().unwrap();
    assert_eq!(candidates.len(), 3);
    assert_eq!(candidates[1]["id"], ARG_BC);
    assert_eq!(candidates[1]["label"], "C, from B (2)");
    assert_eq!(candidates[1]["path"], "corpus/arguments/01-ARG-BC.json");
    assert_eq!(candidates[1]["premises"], 1);
    assert_eq!(candidates[1]["result_ids"].as_array().unwrap().len(), 1);
    // A superseded argument is listed last and marked.
    let old = "corpus/arguments/02-ARG-BC-OLD.json";
    let mut record: Value =
        serde_json::from_str(&fs::read_to_string(root.join(old)).unwrap()).unwrap();
    record["superseded"] = json!({"by": ARG_BC, "reason": "bridged"});
    fs::write(root.join(old), record.to_string()).unwrap();
    let output = truth(root, &["context", C]);
    assert!(
        String::from_utf8_lossy(&output.stderr).ends_with(
            "  9cefd03a  control argument (0 premises; 0 results)\n  \
             5a7649a5  C, from B (1 premise; 0 results; superseded by 79139f8b)\n"
        ),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    // Each listed id is itself a valid target.
    assert!(
        stdout(&truth(root, &["context", "9cefd03a"])).starts_with("Argument control argument")
    );
}

#[test]
fn the_record_path_leads_the_output() {
    let fixture = fixture("paths");
    let root = &fixture.0;
    let dossier = stdout(&truth(root, &["dossier", "b5a9b5d5"]));
    let lines: Vec<&str> = dossier.lines().collect();
    assert_eq!(lines[0], "C [b5a9b5d5]");
    assert_eq!(
        lines[1],
        "Record: corpus/statements/02-STMT-C.json (legacy id STMT-C)"
    );
    // The status line is followed by what its terms mean here.
    let status = lines
        .iter()
        .position(|line| line.starts_with("Status: "))
        .unwrap();
    assert!(lines[status + 1].starts_with("  Reading: "), "{dossier}");
    assert!(
        lines[status + 2].starts_with("  Root routes: an open leaf on "),
        "{dossier}"
    );
    let value: Value =
        serde_json::from_str(&stdout(&truth(root, &["--json", "dossier", C]))).unwrap();
    assert_eq!(value["path"], "corpus/statements/02-STMT-C.json");
    assert_eq!(
        value["linked_definition_ids"],
        json!(["c19a7817-3eb9-50cc-a600-ea9e3d725464"])
    );
    // The reachable list keeps every definition; the linked one is among them.
    assert!(value["definition_ids"].as_array().unwrap().len() > 1);
    let context = stdout(&truth(root, &["context", "79139f8b"]));
    assert_eq!(
        context.lines().nth(1),
        Some("  Record: corpus/arguments/01-ARG-BC.json")
    );
    assert!(stdout(&truth(root, &["inspect", "b5a9b5d5"])).contains("02-STMT-C.json"));
}

#[test]
fn a_command_prints_its_own_usage() {
    let output = Command::new(BINARY)
        .args(["dossier", "--help"])
        .output()
        .unwrap();
    assert!(output.status.success());
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(
        text.starts_with("Usage: truth [--root PATH] [--json] dossier ")
            && text.contains("--downstream")
            && !text.contains("frontier-diff"),
        "{text}"
    );
}
