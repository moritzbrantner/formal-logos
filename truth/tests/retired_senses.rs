//! Retired senses (#1376) on the sense fixture of the `check` golden
//! `test_conclusion_bridge_and_control_are_accepted`. A third entry T_3 is
//! added to DISAMB-T and linked from statement D, which ARG-AD concludes from
//! statement A, now linked to T_1. As an active sense, T_3 makes ARG-AD mix
//! senses; retired, it is no longer a sense of T, while its uuid and label
//! stay reserved and no record may name it.

use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

const BINARY: &str = env!("CARGO_BIN_EXE_truth");
const GOLDEN: &str = "tests/golden/check/test_conclusion_bridge_and_control_are_accepted.json";
const DISAMBIGUATION: &str = "corpus/disambiguations/00-DISAMB-T.json";
const DEF_X: &str = "b18da513-0646-5838-a9e1-bc2d4ba6c378";
const DEF_Z: &str = "7d1a3c55-0b6e-4f4e-9d0a-5a1f6f1d2c33";
const SENSE_1: &str = "11111111-1111-4111-8111-111111111111";
const SENSE_3: &str = "33333333-3333-4333-a333-333333333333";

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
    fs::write(root.join(path), serde_json::to_string_pretty(value).unwrap()).unwrap();
}

/// The golden fixture with T_3 retired, DEF-Z linked from D and DEF-X from A.
fn fixture(name: &str) -> Fixture {
    let golden: Value = serde_json::from_str(
        &fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(GOLDEN)).unwrap(),
    )
    .unwrap();
    let root = std::env::temp_dir().join(format!("truth-retired-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    for (path, text) in golden["base"].as_object().unwrap() {
        let target = root.join(path);
        fs::create_dir_all(target.parent().unwrap()).unwrap();
        fs::write(target, text.as_str().unwrap()).unwrap();
    }
    write(
        &root,
        "corpus/definitions/02-DEF-Z.json",
        &json!({"id": DEF_Z, "label": "Shared dictionary of t", "term": "t dictionary",
                "definition": "the vocabulary every sense of t is stated in",
                "basis": "stipulative", "note": "fixture"}),
    );
    let mut disambiguation = read(&root, DISAMBIGUATION);
    disambiguation["senses"].as_array_mut().unwrap().push(json!({
        "id": SENSE_3, "label": "T_3", "definition_id": DEF_Z,
        "lean_declaration": "TruthCore.Fix.fixD",
        "retired": "Retired in the fixture: a shared dictionary, not a meaning of t."}));
    write(&root, DISAMBIGUATION, &disambiguation);
    for (path, definition) in [
        ("corpus/statements/00-STMT-A.json", DEF_X),
        ("corpus/statements/03-STMT-D.json", DEF_Z),
    ] {
        let mut statement = read(&root, path);
        statement["definition_ids"] = json!([definition]);
        write(&root, path, &statement);
    }
    Fixture(root)
}

fn check(root: &Path) -> Output {
    Command::new(BINARY)
        .arg("--root")
        .arg(root)
        .arg("check")
        .output()
        .unwrap()
}

fn fails_with(root: &Path, needle: &str) {
    let output = check(root);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "check passed; expected {needle:?}");
    assert!(stderr.contains(needle), "{needle:?} not in {stderr}");
}

fn edit_sense(root: &Path, edit: impl FnOnce(&mut Value)) {
    let mut disambiguation = read(root, DISAMBIGUATION);
    edit(&mut disambiguation["senses"][2]);
    write(root, DISAMBIGUATION, &disambiguation);
}

#[test]
fn a_retired_sense_is_not_a_use_of_the_term() {
    let fixture = fixture("accepted");
    let output = check(&fixture.0);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn the_same_entry_active_makes_the_argument_mix_senses() {
    let fixture = fixture("active");
    let mut disambiguation = read(&fixture.0, DISAMBIGUATION);
    disambiguation["senses"][2]
        .as_object_mut()
        .unwrap()
        .remove("retired");
    disambiguation["sense_definition_ids"]
        .as_array_mut()
        .unwrap()
        .push(json!(DEF_Z));
    write(&fixture.0, DISAMBIGUATION, &disambiguation);
    let path = "corpus/arguments/03-ARG-AD.json";
    let mut argument = read(&fixture.0, path);
    argument["disambiguation_ids"] = json!(["773fd0bb-0692-53eb-91f9-e86f277d54e8"]);
    write(&fixture.0, path, &argument);
    fails_with(&fixture.0, "uses senses T_1, T_3 of T without a sense bridge");
}

#[test]
fn a_retirement_states_its_reason() {
    let fixture = fixture("reason");
    edit_sense(&fixture.0, |sense| sense["retired"] = json!(" "));
    fails_with(&fixture.0, "sense T_3 retired must be a non-empty reason");
}

#[test]
fn sense_definition_ids_list_only_active_senses() {
    let fixture = fixture("listed");
    let mut disambiguation = read(&fixture.0, DISAMBIGUATION);
    disambiguation["sense_definition_ids"]
        .as_array_mut()
        .unwrap()
        .push(json!(DEF_Z));
    write(&fixture.0, DISAMBIGUATION, &disambiguation);
    fails_with(&fixture.0, "senses must list sense_definition_ids in the same order");
}

#[test]
fn no_bridge_names_a_retired_sense() {
    let fixture = fixture("bridge");
    let path = "corpus/arguments/03-ARG-AD.json";
    let mut argument = read(&fixture.0, path);
    argument["disambiguation_ids"] = json!(["773fd0bb-0692-53eb-91f9-e86f277d54e8"]);
    argument["sense_bridges"] = json!([{"term": "T", "from": SENSE_1, "to": SENSE_3,
        "statement_id": "a8459a54-228d-545e-9e81-bf462fcca7a6"}]);
    write(&fixture.0, path, &argument);
    fails_with(&fixture.0, "is not a sense of 'T'");
}

#[test]
fn a_retired_sense_carries_no_parameter_tags() {
    let fixture = fixture("tags");
    edit_sense(&fixture.0, |sense| {
        sense["lean_parameters"] =
            json!([{"declaration": "TruthCore.Fix.markConcrete", "parameter": "_"}]);
    });
    fails_with(&fixture.0, "retired sense T_3 cannot carry lean_parameters");
}

#[test]
fn a_retired_label_stays_reserved() {
    let fixture = fixture("label");
    let mut disambiguation = read(&fixture.0, DISAMBIGUATION);
    disambiguation["senses"][1]["label"] = json!("T_3");
    write(&fixture.0, DISAMBIGUATION, &disambiguation);
    fails_with(&fixture.0, "sense labels must be distinct");
}
