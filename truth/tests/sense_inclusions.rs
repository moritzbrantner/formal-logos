//! Definitional inclusion between senses (#2212) on the sense fixture of the
//! `check` golden `test_conclusion_bridge_and_control_are_accepted`. A third
//! sense T_3 of DISAMB-T is declared by `fixD`, which the fixture now defines
//! from `fixB` (T_1): `fixD := fixB ∧ True`, so T_3 ⊑ T_1 and a statement of
//! T_3 links T_1 too. ARG-AD concludes statement D from statement A; the
//! tests vary the Lean declaration of A and D, the senses they link (B links
//! none), and whether `corpus/sense-inclusions.json` is written. The file is
//! built by `truth::senses::inclusions::build` from what
//! `scripts/SenseInclusions.lean` reports for these declarations (`exporter`).

use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};
use truth::senses::inclusions;

const BINARY: &str = env!("CARGO_BIN_EXE_truth");
const GOLDEN: &str = "tests/golden/check/test_conclusion_bridge_and_control_are_accepted.json";
const DISAMBIGUATION: &str = "corpus/disambiguations/00-DISAMB-T.json";
const SOLUTION: &str = "TruthCore/Fix/Solution.lean";
const ARGUMENT: &str = "corpus/arguments/03-ARG-AD.json";
const ARGUMENT_AB: &str = "corpus/arguments/00-ARG-AB.json";
const ARGUMENT_ID: &str = "43fd1d4c-2bf8-50b8-bfe2-91dfc00495f2";
const ARGUMENT_AB_ID: &str = "541a7716-1726-5023-b1c2-d2a656b1a92c";
const DISAMBIGUATION_ID: &str = "773fd0bb-0692-53eb-91f9-e86f277d54e8";
const STMT_A: &str = "corpus/statements/00-STMT-A.json";
const STMT_B: &str = "corpus/statements/01-STMT-B.json";
const STMT_D: &str = "corpus/statements/03-STMT-D.json";
const STMT_A_ID: &str = "a8459a54-228d-545e-9e81-bf462fcca7a6";
const DEF_X: &str = "b18da513-0646-5838-a9e1-bc2d4ba6c378";
const DEF_Z: &str = "7d1a3c55-0b6e-4f4e-9d0a-5a1f6f1d2c33";
const SENSE_1: &str = "11111111-1111-4111-8111-111111111111";
const SENSE_3: &str = "33333333-3333-4333-a333-333333333333";
const MIXING: &str = "uses senses T_1, T_3 of T without a sense bridge";
const FIX_B: &str = "TruthCore.Fix.fixB";
const FIX_D: &str = "TruthCore.Fix.fixD";

/// Statement declarations the fixture adds, with the sense constants Lean
/// reports for each: (name, source line, direct, positive).
const DECLARATIONS: &[(&str, &str, &[&str], &[&str])] = &[
    // States T_3 only.
    (
        "stmtStrong",
        "def stmtStrong : Prop := fixD",
        &[FIX_D],
        &[FIX_D],
    ),
    (
        "stmtStrongAgain",
        "def stmtStrongAgain : Prop := fixD ∧ True",
        &[FIX_D],
        &[FIX_D],
    ),
    // States T_1 only.
    (
        "stmtWeak",
        "def stmtWeak : Prop := fixB",
        &[FIX_B],
        &[FIX_B],
    ),
    // States T_3 and, directly, T_1.
    (
        "stmtBoth",
        "def stmtBoth : Prop := fixD ∧ fixB",
        &[FIX_B, FIX_D],
        &[FIX_B, FIX_D],
    ),
    // States T_1 and denies T_3: T_3 only under a negation.
    (
        "stmtNeg",
        "def stmtNeg : Prop := fixB ∧ ¬ fixD",
        &[FIX_B, FIX_D],
        &[FIX_B],
    ),
];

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

/// One statement: its declaration (a short name from `DECLARATIONS`) and
/// the definitions it links.
type Use<'a> = (&'a str, &'a [&'a str]);

/// The golden fixture with T_3 (`fixD`, defined from T_1's `fixB`) active,
/// statements A and D as given, ARG-AB and ARG-AD linking DISAMB-T, and the
/// inclusion file written when `recorded`.
fn fixture(name: &str, a: Use, d: Use, recorded: bool) -> Fixture {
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
    let mut solution = fs::read_to_string(root.join(SOLUTION)).unwrap();
    assert!(solution.contains("def fixD : Prop := True"));
    solution = solution.replace("def fixD : Prop := True", "def fixD : Prop := fixB ∧ True");
    for (_, line, _, _) in DECLARATIONS {
        solution.push_str(line);
        solution.push('\n');
    }
    fs::write(root.join(SOLUTION), solution).unwrap();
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
        "lean_declaration": FIX_D}));
    disambiguation["sense_definition_ids"]
        .as_array_mut()
        .unwrap()
        .push(json!(DEF_Z));
    write(&root, DISAMBIGUATION, &disambiguation);
    // Statement B (ARG-AB's conclusion from A) links no sense, so ARG-AB
    // uses only what A uses.
    for (path, (declaration, definitions)) in [(STMT_A, a), (STMT_D, d)] {
        let mut statement = read(&root, path);
        statement["lean_declaration"] = json!(format!("TruthCore.Fix.{declaration}"));
        statement["definition_ids"] = json!(definitions);
        write(&root, path, &statement);
    }
    let mut statement = read(&root, STMT_B);
    statement.as_object_mut().unwrap().remove("definition_ids");
    write(&root, STMT_B, &statement);
    for path in [ARGUMENT, ARGUMENT_AB] {
        let mut argument = read(&root, path);
        argument["disambiguation_ids"] = json!([DISAMBIGUATION_ID]);
        write(&root, path, &argument);
    }
    if recorded {
        record_inclusions(&root);
    }
    Fixture(root)
}

fn line_of(root: &Path, text: &str) -> u64 {
    let source = fs::read_to_string(root.join(SOLUTION)).unwrap();
    source
        .lines()
        .position(|line| line.starts_with(text))
        .unwrap() as u64
        + 1
}

/// What `scripts/SenseInclusions.lean` reports for the fixture.
fn exporter(root: &Path) -> Vec<Value> {
    let mut out = vec![
        json!({"declaration": FIX_B, "found": true, "reaches": [], "unfolded": [FIX_B]}),
        json!({"declaration": FIX_D, "found": true, "reaches": [FIX_B],
               "unfolded": [FIX_B, FIX_D]}),
    ];
    let mut spans = serde_json::Map::new();
    for (name, prefix) in [(FIX_B, "def fixB"), (FIX_D, "def fixD")] {
        let line = line_of(root, prefix);
        spans.insert(
            name.into(),
            json!({"module": "TruthCore.Fix.Solution", "start": line, "end": line}),
        );
    }
    for (name, source, direct, positive) in DECLARATIONS {
        let full = format!("TruthCore.Fix.{name}");
        out.push(json!({"record": full, "found": true, "direct": direct,
                        "positive": positive, "unfolded": [full]}));
        let line = line_of(root, source);
        spans.insert(
            full,
            json!({"module": "TruthCore.Fix.Solution", "start": line, "end": line}),
        );
    }
    out.push(json!({ "spans": spans }));
    out
}

/// Writes the file as `truth senses inclusions --write` would.
fn record_inclusions(root: &Path) {
    let corpus = truth::Corpus::load(root).unwrap();
    let data = inclusions::build(
        root,
        &corpus.entries("disambiguations"),
        &corpus.entries("statements"),
        &corpus.entries("arguments"),
        &corpus.entries("results"),
        &exporter(root),
    )
    .unwrap();
    assert!(data.inclusions.contains_key(FIX_D), "{data:?}");
    fs::write(root.join(inclusions::FILE), inclusions::render(&data)).unwrap();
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

/// Linked as the #1376 convention asks for a T_3 statement: T_3 and T_1.
const BOTH: &[&str] = &[DEF_Z, DEF_X];
const WEAKER: &[&str] = &[DEF_X];
const STRONG: Use = ("stmtStrong", BOTH);
/// D's declaration when it states T_3 (a statement needs its own).
const STRONG_D: Use = ("stmtStrongAgain", BOTH);

#[test]
fn a_pure_stronger_sense_argument_needs_no_bridge() {
    let fixture = fixture("pure", STRONG, STRONG_D, true);
    passes(&fixture.0);
}

#[test]
fn without_the_recorded_inclusion_the_same_argument_mixes() {
    let fixture = fixture("unrecorded", STRONG, STRONG_D, false);
    fails_with(&fixture.0, MIXING);
}

#[test]
fn a_weaker_to_stronger_passage_still_needs_a_premise_bridge() {
    // A is in T_1 alone, D in T_3: the argument passes from T_1 to T_3.
    let fixture = fixture("upward", ("stmtWeak", WEAKER), STRONG_D, true);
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
    // A is in T_3, D in T_1 alone: reaching is not implication.
    let fixture = fixture("downward", STRONG, ("stmtWeak", WEAKER), true);
    fails_with(&fixture.0, MIXING);
}

#[test]
fn an_over_linked_record_counts_the_sense_its_type_uses() {
    // A links T_3 and T_1 but its type states T_1 only: the link to T_3
    // does not explain T_1 away.
    let fixture = fixture("overlink", ("stmtWeak", BOTH), STRONG_D, true);
    fails_with(&fixture.0, MIXING);
}

#[test]
fn a_record_stating_the_weaker_sense_directly_uses_it() {
    // A's type states T_3 and, directly, T_1 (`fixD ∧ fixB`).
    let fixture = fixture("direct", ("stmtBoth", BOTH), STRONG_D, true);
    fails_with(&fixture.0, MIXING);
}

#[test]
fn a_stronger_sense_under_a_negation_includes_nothing() {
    // A's type is `fixB ∧ ¬ fixD`: it denies T_3 and states T_1.
    let fixture = fixture("negated", ("stmtNeg", BOTH), STRONG_D, true);
    fails_with(&fixture.0, MIXING);
}

#[test]
fn a_newly_linked_sense_stays_used_before_regeneration() {
    // The type directly states both senses, but the original export only
    // looked for T_1. Adding T_3 changes the corpus without changing Lean.
    let fixture = fixture("new-link", ("stmtBoth", WEAKER), ("stmtWeak", WEAKER), true);
    passes(&fixture.0);
    let mut statement = read(&fixture.0, STMT_A);
    statement["definition_ids"] = json!(BOTH);
    write(&fixture.0, STMT_A, &statement);
    let checked = run(&fixture.0, &["check"]);

    // Triage reads allowlisted arguments, so register this mixing after
    // running check without an allowlist exception.
    let mut allowlist = read(&fixture.0, truth::senses::ALLOWLIST);
    allowlist["arguments"][ARGUMENT_ID] = json!({"T": [SENSE_1, SENSE_3]});
    write(&fixture.0, truth::senses::ALLOWLIST, &allowlist);
    let triaged = run(
        &fixture.0,
        &["--json", "senses", "triage", "--argument", ARGUMENT_ID],
    );
    let stderr = String::from_utf8_lossy(&checked.stderr);
    assert!(
        triaged.status.success(),
        "{}",
        String::from_utf8_lossy(&triaged.stderr)
    );
    let output: Value = serde_json::from_slice(&triaged.stdout).unwrap();
    let proposal = &output["entries"][0];
    assert_eq!(proposal["argument_id"], ARGUMENT_ID);
    assert!(
        !checked.status.success()
            && stderr.contains(MIXING)
            && proposal["evidence"]
                .as_array()
                .unwrap()
                .iter()
                .all(|evidence| { !evidence.as_str().unwrap().starts_with("over-link:") }),
        "check: {stderr}\ntriage: {proposal}"
    );

    record_inclusions(&fixture.0);
    let generated = fs::read(fixture.0.join(inclusions::FILE)).unwrap();
    statement["definition_ids"]
        .as_array_mut()
        .unwrap()
        .reverse();
    write(&fixture.0, STMT_A, &statement);
    record_inclusions(&fixture.0);
    assert_eq!(
        fs::read(fixture.0.join(inclusions::FILE)).unwrap(),
        generated
    );
}

#[test]
fn a_legacy_export_keeps_links_and_preserves_inclusion_edges() {
    let fixture = fixture("legacy-coverage", STRONG, STRONG_D, true);
    passes(&fixture.0);

    let mut export = read(&fixture.0, inclusions::FILE);
    for record in export["records"].as_object_mut().unwrap().values_mut() {
        record.as_object_mut().unwrap().remove("candidates");
    }
    write(&fixture.0, inclusions::FILE, &export);
    fails_with(&fixture.0, MIXING);
    let corpus = truth::Corpus::load(&fixture.0).unwrap();
    let loaded = inclusions::load(
        &fixture.0,
        &corpus.entries("disambiguations"),
        &corpus.entries("statements"),
        &corpus.entries("arguments"),
        &corpus.entries("results"),
    )
    .unwrap();
    assert!(loaded.stale.is_empty());
    assert!(loaded.edges.contains(&(SENSE_3.into(), SENSE_1.into())));
}

#[test]
fn a_stale_entry_fails_check_and_names_the_fix() {
    let edited = fixture("stale", STRONG, STRONG_D, true);
    let solution = edited.0.join(SOLUTION);
    let text = fs::read_to_string(&solution).unwrap();
    // An edit elsewhere in the module, which moves every declaration down,
    // leaves the entries fresh.
    fs::write(&solution, format!("-- a comment\n{text}-- another\n")).unwrap();
    passes(&edited.0);
    // An edit to an unfolded declaration stales the entries using it.
    let text = fs::read_to_string(&solution).unwrap();
    fs::write(
        &solution,
        text.replace(
            "def fixD : Prop := fixB ∧ True",
            "def fixD : Prop := fixB ∧ True ∧ True",
        ),
    )
    .unwrap();
    // The statement entries that state fixD read its definition for their
    // `reached` senses (#2352), so they are stale too.
    fails_with(
        &edited.0,
        "3 stale definitional sense inclusion entries (#2212): TruthCore.Fix.fixD (TruthCore.Fix.fixD in TruthCore/Fix/Solution.lean changed), TruthCore.Fix.stmtStrong (TruthCore.Fix.fixD in TruthCore/Fix/Solution.lean changed), TruthCore.Fix.stmtStrongAgain (TruthCore.Fix.fixD in TruthCore/Fix/Solution.lean changed); run `lake build && truth senses inclusions --write`",
    );
    assert_eq!(
        report(&edited.0)["stale_inclusions"],
        json!([
            "TruthCore.Fix.fixD (TruthCore.Fix.fixD in TruthCore/Fix/Solution.lean changed)",
            "TruthCore.Fix.stmtStrong (TruthCore.Fix.fixD in TruthCore/Fix/Solution.lean changed)",
            "TruthCore.Fix.stmtStrongAgain (TruthCore.Fix.fixD in TruthCore/Fix/Solution.lean changed)"
        ])
    );
    // A context line (an option, `variable` or `open`) stales the entries
    // whose declarations live in that module.
    let context = fixture("stale-context", STRONG, STRONG_D, true);
    let solution = context.0.join(SOLUTION);
    let text = fs::read_to_string(&solution).unwrap();
    fs::write(&solution, format!("set_option autoImplicit false\n{text}")).unwrap();
    fails_with(
        &context.0,
        "(the variable, open, notation or option lines of TruthCore/Fix/Solution.lean changed)",
    );
    // A toolchain change stales every entry.
    let toolchain = fixture("stale-toolchain", STRONG, STRONG_D, true);
    fs::write(
        toolchain.0.join("lean-toolchain"),
        "leanprover/lean4:v0.0.0\n",
    )
    .unwrap();
    fails_with(&toolchain.0, "3 stale definitional sense inclusion entries");
}

#[test]
fn the_report_shows_which_mixing_the_inclusion_clears() {
    let cleared = fixture("report", STRONG, STRONG_D, true);
    let value = report(&cleared.0);
    assert_eq!(value["mixing"], json!([]));
    let effect = |path: &str, id: &str| {
        json!({"path": path, "argument_id": id, "term": "T", "linked": ["T_1", "T_3"],
               "used": ["T_3"], "inclusions": ["T_3 ⊑ T_1"], "still_mixing": false})
    };
    assert_eq!(
        value["inclusions"],
        json!([
            effect(ARGUMENT_AB, ARGUMENT_AB_ID),
            effect(ARGUMENT, ARGUMENT_ID)
        ])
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
    // An upward passage links and uses both senses: nothing to list for it.
    let upward = fixture("report-upward", ("stmtWeak", WEAKER), STRONG_D, true);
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
    // arguments would not mix (T_1 is only an unfolding of T_3); without
    // the inclusion they would.
    let retire = |root: &Path| {
        let mut disambiguation = read(root, DISAMBIGUATION);
        disambiguation["senses"][2]["retired"] = json!({"category": "not_a_meaning",
            "reason": "Retired in the fixture.", "reference": "#2212"});
        disambiguation["sense_definition_ids"] =
            json!([DEF_X, "c19a7817-3eb9-50cc-a600-ea9e3d725464"]);
        write(root, DISAMBIGUATION, &disambiguation);
    };
    // This test is about the report's use of inclusions for a retired
    // sense, and T_3 is the Prop definition `fixD`, which a not_a_meaning
    // retirement may not name (#2242). The fixture has no definition-status
    // cache, so `truth check` cannot confirm or refute the retirement and
    // only warns; with an entry that matches the source it fails, as
    // truth/tests/retired_senses.rs checks for every case of the guard.
    let recorded = fixture("retired", STRONG, STRONG_D, false);
    retire(&recorded.0);
    record_inclusions(&recorded.0);
    assert!(passes(&recorded.0).contains("cannot be confirmed to be a Type-valued declaration"));
    let refuted = fixture("retired-refuted", STRONG, STRONG_D, false);
    retire(&refuted.0);
    let module = "TruthCore/Fix/Solution.lean";
    let identity = format!(
        "source:{module}:{}",
        truth::bind_check::sha256_hex(&fs::read(refuted.0.join(module)).unwrap())
    );
    write(
        &refuted.0,
        "corpus/definition-status.json",
        &json!({"schema_version": 1, "note": "fixture", "tool_sha256": "missing",
                "entries": {FIX_D: {"identity": identity, "lean": {
                    "found": true, "kind": "definition", "module": "TruthCore.Fix.Solution",
                    "proof": false, "parameter_wrapper": false, "head": "And",
                    "constants": [FIX_B]}}}}),
    );
    fails_with(
        &refuted.0,
        "is a definition, not a structure, class or inductive type",
    );
    assert_eq!(report(&recorded.0)["retired"][0]["would_mix"], json!([]));
    let unrecorded = fixture("retired-unrecorded", STRONG, STRONG_D, false);
    retire(&unrecorded.0);
    passes(&unrecorded.0);
    assert_eq!(
        report(&unrecorded.0)["retired"][0]["would_mix"],
        json!([ARGUMENT_ID, ARGUMENT_AB_ID])
    );
}

const STMT_MARKED: &str = "TruthCore.Fix.stmtMarked";
const FIX_AB: &str = "TruthCore.Fix.fixAB";

/// The fixture with A (`stmtMarked`, binder `P`) linking T_3 and T_1 and D
/// in T_1 alone, `P` marked neutral for T, and the file written with A's
/// binder and, unless `fillings` is `None`, the marker's fillings in
/// RES-AB's theorem (ARG-AB lists A). The marker counting is all that keeps
/// T_3 unused (#2380).
fn marked_fixture(name: &str, fillings: Option<Value>) -> Fixture {
    marked_fixture_with(name, fillings, false)
}

/// [`marked_fixture`]; with `unbound`, RES-AB is first re-pointed at ARG-BC,
/// so no result binds A and the export scans no theorem.
fn marked_fixture_with(name: &str, fillings: Option<Value>, unbound: bool) -> Fixture {
    let fixture = fixture(name, ("stmtMarked", BOTH), ("stmtWeak", WEAKER), false);
    let root = &fixture.0;
    // A states T_1 and has a free proposition `P`; in a namespace, so that
    // `truth check` finds its signature.
    let mut solution = fs::read_to_string(root.join(SOLUTION)).unwrap();
    solution.push_str(
        "namespace TruthCore.Fix\ndef stmtMarked (P : Prop) : Prop := fixB ∧ P\nend TruthCore.Fix\n",
    );
    fs::write(root.join(SOLUTION), solution).unwrap();
    let mut disambiguation = read(root, DISAMBIGUATION);
    disambiguation["neutral_parameters"] = json!([{"declaration": STMT_MARKED,
        "parameter": "P", "reason": "a free proposition, no sense of T"}]);
    write(root, DISAMBIGUATION, &disambiguation);
    let mut described = exporter(root);
    let mut spans = described.pop().unwrap();
    described.push(
        json!({"record": STMT_MARKED, "found": true, "direct": [FIX_B],
        "positive": [FIX_B], "binders": ["P"], "unfolded": [STMT_MARKED]}),
    );
    for (name, prefix) in [(STMT_MARKED, "def stmtMarked"), (FIX_AB, "theorem fixAB")] {
        let line = line_of(root, prefix);
        spans["spans"][name] =
            json!({"module": "TruthCore.Fix.Solution", "start": line, "end": line});
    }
    if unbound {
        let mut result = read(root, "corpus/results/00-RES-AB.json");
        // Re-pointed at ARG-BC, which does not list A.
        result["argument_id"] = json!("79139f8b-4871-5213-9292-b73e0ee11a7d");
        write(root, "corpus/results/00-RES-AB.json", &result);
    }
    if let Some(fillings) = fillings {
        let theorems = if unbound {
            json!([])
        } else {
            json!([{"theorem": FIX_AB, "found": true, "fillings": fillings}])
        };
        described.push(json!({"neutral_declaration": STMT_MARKED, "parameter": "P",
            "index": 0, "own": [FIX_B], "theorems": theorems,
            "unfolded": [STMT_MARKED, FIX_AB]}));
    }
    described.push(spans);
    let corpus = truth::Corpus::load(root).unwrap();
    let data = inclusions::build(
        root,
        &corpus.entries("disambiguations"),
        &corpus.entries("statements"),
        &corpus.entries("arguments"),
        &corpus.entries("results"),
        &described,
    )
    .unwrap();
    fs::write(root.join(inclusions::FILE), inclusions::render(&data)).unwrap();
    fixture
}

fn neutral_status(root: &Path) -> Value {
    let output = run(root, &["--json", "senses", "neutral"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let value: Value = serde_json::from_slice(&output.stdout).unwrap();
    value["checks"][0].clone()
}

#[test]
fn a_neutral_marker_counts_only_with_respectful_fillings() {
    // A theorem variable fills P: the marker counts, T_3 is vocabulary.
    let variable = marked_fixture(
        "marker-variable",
        Some(json!([{"filler": "P", "variable": true}])),
    );
    passes(&variable.0);
    assert_eq!(neutral_status(&variable.0)["counts"], json!(true));
    // A filler reaching T_3's declaration (the hostile filling of #2380):
    // the binder stays open and the argument mixes.
    let hostile = marked_fixture(
        "marker-hostile",
        Some(json!([{"filler": "P", "variable": true},
                    {"filler": "fixD", "reaches": [FIX_D]}])),
    );
    fails_with(&hostile.0, MIXING);
    let status = neutral_status(&hostile.0);
    assert_eq!(status["counts"], json!(false));
    assert!(
        status["reason"].as_str().unwrap().contains(FIX_D),
        "{status}"
    );
    // A filler reaching only the declaration's own sense passes.
    let own = marked_fixture(
        "marker-own",
        Some(json!([{"filler": "fixB", "reaches": [FIX_B]}])),
    );
    passes(&own.0);
    // No fillings recorded: the conservative fallback.
    let missing = marked_fixture("marker-missing", None);
    fails_with(&missing.0, MIXING);
    assert_eq!(neutral_status(&missing.0)["counts"], json!(false));
    // A new result binding A after the export: falls back until regenerated.
    let grown = marked_fixture(
        "marker-grown",
        Some(json!([{"filler": "P", "variable": true}])),
    );
    let mut result = read(&grown.0, "corpus/results/00-RES-AB.json");
    result["id"] = json!("0f0e0d0c-0b0a-4909-8807-060504030201");
    result["label"] = json!("B, from A (again)");
    result["legacy_id"] = json!("RES-AB-AGAIN");
    result["theorem"] = json!("TruthCore.Fix.fixBC");
    write(&grown.0, "corpus/results/02-RES-AB-AGAIN.json", &result);
    let corpus = truth::Corpus::load(&grown.0).unwrap();
    let checks = truth::senses::neutral_checks(&grown.0, &corpus).unwrap();
    let key = ("T".to_owned(), STMT_MARKED.to_owned(), "P".to_owned());
    assert!(
        checks[&key].as_ref().unwrap_err().contains("changed"),
        "{checks:?}"
    );
}

#[test]
fn a_neutral_marker_on_an_unbound_declaration_does_not_count() {
    // No result binds A: no binding data, so the marker does not count even
    // though its (empty) entry is fresh; ARG-AD (no result) would otherwise
    // hide its mixing.
    let unbound = marked_fixture_with(
        "marker-unbound",
        Some(json!([{"filler": "P", "variable": true}])),
        true,
    );
    let corpus = truth::Corpus::load(&unbound.0).unwrap();
    let checks = truth::senses::neutral_checks(&unbound.0, &corpus).unwrap();
    let key = ("T".to_owned(), STMT_MARKED.to_owned(), "P".to_owned());
    let reason = checks[&key].as_ref().unwrap_err();
    assert!(reason.contains("no result binds"), "{reason}");
    let status = neutral_status(&unbound.0);
    assert_eq!(status["counts"], json!(false));
    assert!(
        status["reason"]
            .as_str()
            .unwrap()
            .contains("no result binds"),
        "{status}"
    );
}
