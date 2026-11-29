//! Definitional inclusion between senses (#2212) on the sense fixture of the
//! `check` golden `test_conclusion_bridge_and_control_are_accepted`. A third
//! sense T_3 of DISAMB-T is declared by `fixD`, which the fixture now defines
//! from `fixB` (T_1): `fixD := fixB ∧ True`, so T_3 ⊑ T_1 and a statement of
//! T_3 links T_1 too. ARG-AD concludes statement D from statement A; the
//! tests vary which senses A and D link (B links none) and whether the generated
//! `corpus/sense-inclusions.json` records the inclusion.

use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};
use truth::senses::inclusions::{self, Inclusion, Inclusions};

const BINARY: &str = env!("CARGO_BIN_EXE_truth");
const GOLDEN: &str = "tests/golden/check/test_conclusion_bridge_and_control_are_accepted.json";
const DISAMBIGUATION: &str = "corpus/disambiguations/00-DISAMB-T.json";
const SOLUTION: &str = "TruthCore/Fix/Solution.lean";
const ARGUMENT: &str = "corpus/arguments/03-ARG-AD.json";
const ARGUMENT_ID: &str = "43fd1d4c-2bf8-50b8-bfe2-91dfc00495f2";
const DISAMBIGUATION_ID: &str = "773fd0bb-0692-53eb-91f9-e86f277d54e8";
const STMT_A: &str = "corpus/statements/00-STMT-A.json";
const STMT_D: &str = "corpus/statements/03-STMT-D.json";
const STMT_B: &str = "corpus/statements/01-STMT-B.json";
const STMT_A_ID: &str = "a8459a54-228d-545e-9e81-bf462fcca7a6";
const DEF_X: &str = "b18da513-0646-5838-a9e1-bc2d4ba6c378";
const DEF_Z: &str = "7d1a3c55-0b6e-4f4e-9d0a-5a1f6f1d2c33";
const SENSE_1: &str = "11111111-1111-4111-8111-111111111111";
const SENSE_3: &str = "33333333-3333-4333-a333-333333333333";
const MIXING: &str = "uses senses T_1, T_3 of T without a sense bridge";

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

/// The golden fixture with T_3 (`fixD`, defined from T_1's `fixB`) active,
/// statement A linking `a` and statement D linking `d` (definition ids),
/// ARG-AB and ARG-AD linking DISAMB-T, and the inclusion file written when `recorded`.
fn fixture(name: &str, a: &[&str], d: &[&str], recorded: bool) -> Fixture {
    let golden: Value = serde_json::from_str(
        &fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(GOLDEN)).unwrap(),
    )
    .unwrap();
    let root = std::env::temp_dir().join(format!("truth-inclusion-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    for (path, text) in golden["base"].as_object().unwrap() {
        let target = root.join(path);
        fs::create_dir_all(target.parent().unwrap()).unwrap();
        fs::write(target, text.as_str().unwrap()).unwrap();
    }
    let solution = fs::read_to_string(root.join(SOLUTION)).unwrap();
    assert!(solution.contains("def fixD : Prop := True"));
    fs::write(
        root.join(SOLUTION),
        solution.replace("def fixD : Prop := True", "def fixD : Prop := fixB ∧ True"),
    )
    .unwrap();
    write(
        &root,
        "corpus/definitions/02-DEF-Z.json",
        &json!({"id": DEF_Z, "label": "T_3: Third sense", "term": "t",
                "definition": "the first sense together with a further clause",
                "basis": "stipulative", "note": "fixture"}),
    );
    let mut disambiguation = read(&root, DISAMBIGUATION);
    disambiguation["senses"]
        .as_array_mut()
        .unwrap()
        .push(json!({
        "id": SENSE_3, "label": "T_3", "definition_id": DEF_Z,
        "lean_declaration": "TruthCore.Fix.fixD"}));
    disambiguation["sense_definition_ids"]
        .as_array_mut()
        .unwrap()
        .push(json!(DEF_Z));
    write(&root, DISAMBIGUATION, &disambiguation);
    // Statement B (ARG-AB's conclusion from A) links no sense, so ARG-AB
    // uses only what A uses.
    for (path, definitions) in [(STMT_A, a), (STMT_D, d), (STMT_B, &[][..])] {
        let mut statement = read(&root, path);
        if definitions.is_empty() {
            statement.as_object_mut().unwrap().remove("definition_ids");
        } else {
            statement["definition_ids"] = json!(definitions);
        }
        write(&root, path, &statement);
    }
    for path in [ARGUMENT, "corpus/arguments/00-ARG-AB.json"] {
        let mut argument = read(&root, path);
        argument["disambiguation_ids"] = json!([DISAMBIGUATION_ID]);
        write(&root, path, &argument);
    }
    if recorded {
        record_inclusion(&root);
    }
    Fixture(root)
}

/// Writes the inclusion `fixD ⊑ fixB` as `truth senses inclusions --write`
/// would after Lean reported it.
fn record_inclusion(root: &Path) {
    let modules = vec!["TruthCore.Fix.Solution".to_owned()];
    let mut recorded = Inclusions::new();
    recorded.insert(
        "TruthCore.Fix.fixD".into(),
        Inclusion {
            identity: inclusions::identity(root, &modules),
            modules,
            reaches: vec!["TruthCore.Fix.fixB".into()],
        },
    );
    fs::write(root.join(inclusions::FILE), inclusions::render(&recorded)).unwrap();
}

fn run(root: &Path, args: &[&str]) -> Output {
    Command::new(BINARY)
        .arg("--root")
        .arg(root)
        .args(args)
        .output()
        .unwrap()
}

fn passes(root: &Path) -> String {
    let output = run(root, &["check"]);
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(output.status.success(), "{stderr}");
    stderr
}

fn fails_with(root: &Path, needle: &str) {
    let output = run(root, &["check"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success(),
        "check passed; expected {needle:?}"
    );
    assert!(stderr.contains(needle), "{needle:?} not in {stderr}");
}

fn report(root: &Path) -> Value {
    let output = run(root, &["--json", "senses", "report"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

/// Both statements in T_3, each linking T_1 as its unfolding.
const STRONGER: &[&str] = &[DEF_Z, DEF_X];
const WEAKER: &[&str] = &[DEF_X];

#[test]
fn a_pure_stronger_sense_argument_needs_no_bridge() {
    let fixture = fixture("pure", STRONGER, STRONGER, true);
    passes(&fixture.0);
}

#[test]
fn without_the_recorded_inclusion_the_same_argument_mixes() {
    let fixture = fixture("unrecorded", STRONGER, STRONGER, false);
    fails_with(&fixture.0, MIXING);
}

#[test]
fn a_weaker_to_stronger_passage_still_needs_a_premise_bridge() {
    // A is in T_1 alone, D in T_3: the argument passes from T_1 to T_3.
    let fixture = fixture("upward", WEAKER, STRONGER, true);
    fails_with(&fixture.0, MIXING);
    // The definitional inclusion runs the other way and is no bridge; a
    // premise whose content relates the senses is.
    let mut argument = read(&fixture.0, ARGUMENT);
    argument["sense_bridges"] = json!([{"term": "T", "from": SENSE_1, "to": SENSE_3,
        "statement_id": STMT_A_ID}]);
    write(&fixture.0, ARGUMENT, &argument);
    passes(&fixture.0);
}

#[test]
fn a_stronger_to_weaker_passage_is_not_cleared_by_reaching_alone() {
    // A is in T_3, D in T_1 alone: reaching is not implication, so the
    // passage is still a use of both senses.
    let fixture = fixture("downward", STRONGER, WEAKER, true);
    fails_with(&fixture.0, MIXING);
}

#[test]
fn a_stale_inclusion_is_ignored_and_reported() {
    let fixture = fixture("stale", STRONGER, STRONGER, true);
    let solution = fixture.0.join(SOLUTION);
    let text = fs::read_to_string(&solution).unwrap();
    fs::write(&solution, text + "-- edited\n").unwrap();
    fails_with(&fixture.0, MIXING);
    // With the arguments allowlisted, check passes and warns about the entry.
    fs::write(
        fixture.0.join("corpus/sense-index-allowlist.json"),
        json!({"arguments": {"5a7649a5-1175-5f3e-91a3-ab313fefb536":
                                {"T": [SENSE_1, "22222222-2222-4222-9222-222222222222"]},
                             ARGUMENT_ID: {"T": [SENSE_1, SENSE_3]},
                             "541a7716-1726-5023-b1c2-d2a656b1a92c": {"T": [SENSE_1, SENSE_3]}},
               "senses_without_lean_declaration": ["22222222-2222-4222-9222-222222222222"]})
        .to_string(),
    )
    .unwrap();
    let stderr = passes(&fixture.0);
    assert!(
        stderr.contains("no longer match their Lean sources")
            && stderr.contains("TruthCore.Fix.fixD"),
        "{stderr}"
    );
    assert_eq!(
        report(&fixture.0)["stale_inclusions"],
        json!(["TruthCore.Fix.fixD"])
    );
}

#[test]
fn the_report_shows_which_mixing_the_inclusion_clears() {
    let cleared = fixture("report", STRONGER, STRONGER, true);
    let value = report(&cleared.0);
    assert_eq!(value["mixing"], json!([]));
    assert_eq!(
        value["inclusions"],
        json!([{"path": "corpus/arguments/00-ARG-AB.json",
                "argument_id": "541a7716-1726-5023-b1c2-d2a656b1a92c",
                "term": "T", "linked": ["T_1", "T_3"], "used": ["T_3"],
                "inclusions": ["T_3 ⊑ T_1"], "still_mixing": false},
               {"path": "corpus/arguments/03-ARG-AD.json", "argument_id": ARGUMENT_ID,
                "term": "T", "linked": ["T_1", "T_3"], "used": ["T_3"],
                "inclusions": ["T_3 ⊑ T_1"], "still_mixing": false}])
    );
    let text = run(&cleared.0, &["senses", "report"]);
    let text = String::from_utf8_lossy(&text.stdout);
    assert!(text.contains("## Definitional inclusions"), "{text}");
    assert!(
        text.contains(&format!(
            "| `{ARGUMENT_ID}` | T | T_1, T_3 | T_3 | T_3 ⊑ T_1 | no |"
        )),
        "{text}"
    );
    // An upward passage links and uses both senses: nothing to list.
    let upward = fixture("report-upward", WEAKER, STRONGER, true);
    let listed = report(&upward.0)["inclusions"].clone();
    assert!(
        listed
            .as_array()
            .unwrap()
            .iter()
            .all(|effect| effect["argument_id"] != ARGUMENT_ID),
        "{listed}"
    );
}

#[test]
fn a_retired_sense_would_mix_only_where_it_is_used_on_its_own() {
    // T_3 retired: no use of T. Re-activated by the report, the pure
    // argument would not mix (T_1 is only its unfolding), so the retirement
    // keeps nothing from mixing; without the inclusion it would.
    let retire = |root: &Path| {
        let mut disambiguation = read(root, DISAMBIGUATION);
        disambiguation["senses"][2]["retired"] = json!({"category": "not_a_meaning",
            "reason": "Retired in the fixture.", "reference": "#2212"});
        disambiguation["sense_definition_ids"] =
            json!([DEF_X, "c19a7817-3eb9-50cc-a600-ea9e3d725464"]);
        write(root, DISAMBIGUATION, &disambiguation);
    };
    let recorded = fixture("retired", STRONGER, STRONGER, true);
    retire(&recorded.0);
    passes(&recorded.0);
    assert_eq!(report(&recorded.0)["retired"][0]["would_mix"], json!([]));
    let unrecorded = fixture("retired-unrecorded", STRONGER, STRONGER, false);
    retire(&unrecorded.0);
    passes(&unrecorded.0);
    assert_eq!(
        report(&unrecorded.0)["retired"][0]["would_mix"],
        json!([ARGUMENT_ID, "541a7716-1726-5023-b1c2-d2a656b1a92c"])
    );
}
