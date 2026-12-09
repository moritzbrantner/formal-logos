//! Retired senses (#1376) on the sense fixture of the `check` golden
//! `test_conclusion_bridge_and_control_are_accepted`. A third entry T_3 is
//! added to DISAMB-T and linked from statement D, which ARG-AD concludes from
//! statement A, now linked to T_1. As an active sense, T_3 makes ARG-AD mix
//! senses; retired, it is no longer a sense of T, while its uuid and label
//! stay reserved and no record may name it.
//!
//! T_3 names `TruthCore.Fix.FixDictionary`, a Type-valued structure added to
//! the fixture's Lean module, and the fixture's offline
//! `corpus/definition-status.json` confirms it (#2242): a `not_a_meaning`
//! retirement must name such a carrier type, never a predicate.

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
const MODULE_FILE: &str = "TruthCore/Fix/Solution.lean";
const DICTIONARY: &str = "TruthCore.Fix.FixDictionary";
const STATUS: &str = "corpus/definition-status.json";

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
    disambiguation["senses"]
        .as_array_mut()
        .unwrap()
        .push(json!({
        "id": SENSE_3, "label": "T_3", "definition_id": DEF_Z,
        "lean_declaration": DICTIONARY,
        "retired": {"category": "not_a_meaning",
                    "reason": "Retired in the fixture: a shared dictionary, not a meaning of t.",
                    "reference": "#1376"}}));
    write(&root, DISAMBIGUATION, &disambiguation);
    let module = root.join(MODULE_FILE);
    let mut lean = fs::read_to_string(&module).unwrap();
    lean.push_str("structure FixDictionary where\n  Carrier : Type\n");
    fs::write(&module, lean).unwrap();
    write_status(
        &root,
        json!({"found": true, "kind": "structure",
        "module": "TruthCore.Fix.Solution", "proof": false, "type_former": true}),
    );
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

/// The definition-status cache with one fresh entry for the dictionary: the
/// fixture has no exporter, so the tool hash is `missing`, and the identity
/// is the hash of the module file, as `truth definitions refresh` writes it.
fn write_status(root: &Path, lean: Value) {
    let module = fs::read(root.join(MODULE_FILE)).unwrap();
    let identity = format!(
        "source:{MODULE_FILE}:{}",
        truth::bind_check::sha256_hex(&module)
    );
    write(
        root,
        STATUS,
        &json!({"schema_version": 1, "note": "fixture", "tool_sha256": "missing",
                "entries": {DICTIONARY: {"identity": identity, "lean": lean}}}),
    );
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
    assert!(
        !output.status.success(),
        "check passed; expected {needle:?}"
    );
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
fn a_carrier_retirement_needs_a_type_valued_declaration() {
    let fixture = fixture("prop-valued");
    write_status(
        &fixture.0,
        json!({"found": true, "kind": "inductive", "module": "TruthCore.Fix.Solution",
               "proof": false, "type_former": false}),
    );
    fails_with(&fixture.0, "Prop-valued");
}

#[test]
fn a_carrier_retirement_cannot_name_a_definition() {
    let fixture = fixture("definition-kind");
    write_status(
        &fixture.0,
        json!({"found": true, "kind": "definition", "module": "TruthCore.Fix.Solution",
               "proof": false, "parameter_wrapper": false, "head": null, "constants": []}),
    );
    fails_with(&fixture.0, "not a structure, class or inductive type");
}

/// `truth check` passes and warns that the retirement is unconfirmed.
fn warns_unconfirmed(root: &Path, needle: &str) {
    let output = check(root);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    assert!(
        stderr.contains("warning: senses:") && stderr.contains(needle),
        "{needle:?} not in {stderr}"
    );
}

#[test]
fn a_carrier_retirement_without_definition_status_warns() {
    // The cache may lag the sources: check warns, the ratchet decides.
    let fixture = fixture("no-status");
    fs::remove_file(fixture.0.join(STATUS)).unwrap();
    warns_unconfirmed(
        &fixture.0,
        "cannot be confirmed to be a Type-valued declaration",
    );
}

#[test]
fn a_stale_carrier_entry_warns() {
    // A comment-only edit to the carrier's module stales its entry.
    let fixture = fixture("stale-status");
    let module = fixture.0.join(MODULE_FILE);
    let mut lean = fs::read_to_string(&module).unwrap();
    lean.push_str("-- edited after the refresh\n");
    fs::write(&module, lean).unwrap();
    warns_unconfirmed(
        &fixture.0,
        "has no fresh entry for TruthCore.Fix.FixDictionary",
    );
}

#[test]
fn a_carrier_retirement_names_its_definitions_declaration() {
    // A retired sense pointed at a structure while its definition names a
    // predicate would let a meaning through.
    let fixture = fixture("declaration-mismatch");
    let path = "corpus/definitions/02-DEF-Z.json";
    let mut definition = read(&fixture.0, path);
    definition["lean_declaration"] = json!("TruthCore.Fix.fixD");
    write(&fixture.0, path, &definition);
    fails_with(
        &fixture.0,
        "a not_a_meaning retirement must name the same lean_declaration as its definition (TruthCore.Fix.FixDictionary against TruthCore.Fix.fixD)",
    );
}

#[test]
fn a_duplicate_retirement_is_not_a_carrier_check() {
    // Only not_a_meaning retirements are confirmed against the cache.
    let fixture = fixture("duplicate-unchecked");
    fs::remove_file(fixture.0.join(STATUS)).unwrap();
    edit_sense(&fixture.0, |sense| {
        sense["retired"]["category"] = json!("duplicate_of");
        sense["retired"]["duplicate_of"] = json!(SENSE_1);
        sense["lean_declaration"] = json!("TruthCore.Fix.fixB");
    });
    let output = check(&fixture.0);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!stderr.contains("Type-valued"), "{stderr}");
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
    fails_with(
        &fixture.0,
        "uses senses T_1, T_3 of T without a sense bridge",
    );
}

#[test]
fn a_retirement_states_its_reason() {
    let fixture = fixture("reason");
    edit_sense(&fixture.0, |sense| sense["retired"]["reason"] = json!(" "));
    fails_with(
        &fixture.0,
        "sense T_3: retired.reason must be a non-empty string",
    );
}

#[test]
fn a_retirement_cites_an_issue_or_decision() {
    let fixture = fixture("reference");
    edit_sense(&fixture.0, |sense| {
        sense["retired"]["reference"] = json!("see the note")
    });
    fails_with(
        &fixture.0,
        "retired.reference must cite an issue (#NNNN) or a decision entry",
    );
}

#[test]
fn a_retirement_has_a_known_category() {
    let fixture = fixture("category");
    edit_sense(&fixture.0, |sense| {
        sense["retired"]["category"] = json!("obsolete")
    });
    fails_with(
        &fixture.0,
        "retired.category must be one of not_a_meaning, duplicate_of, misregistered",
    );
    edit_sense(&fixture.0, |sense| {
        sense["retired"]["category"] = json!("duplicate_of")
    });
    fails_with(
        &fixture.0,
        "retired.duplicate_of must name an active sense of the same record",
    );
    edit_sense(&fixture.0, |sense| {
        sense["retired"]["duplicate_of"] = json!(SENSE_1);
        // A duplicate names its target's declaration (#2222).
        sense["lean_declaration"] = json!("TruthCore.Fix.fixB");
    });
    let output = check(&fixture.0);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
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
    fails_with(
        &fixture.0,
        "senses must list sense_definition_ids in the same order",
    );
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

#[test]
fn a_uuid_is_retired_in_every_record_or_none() {
    let fixture = fixture("inconsistent");
    let mut other = read(&fixture.0, DISAMBIGUATION);
    other["id"] = json!("5d0c7f3e-2a41-4b8e-9c1d-0e6f4a2b7c91");
    other["label"] = json!("T, second record");
    other.as_object_mut().unwrap().remove("legacy_id");
    other["senses"] = json!([other["senses"][0].clone(), {
        "id": SENSE_3, "label": "T_3", "definition_id": DEF_Z,
        "lean_declaration": "TruthCore.Fix.fixD"}]);
    other["sense_definition_ids"] = json!([DEF_X, DEF_Z]);
    write(
        &fixture.0,
        "corpus/disambiguations/01-DISAMB-T-AGAIN.json",
        &other,
    );
    fails_with(&fixture.0, &format!("sense {SENSE_3} is already T_3"));
    fails_with(&fixture.0, ", retired) of T");
}

#[test]
fn a_retired_definition_does_not_return_under_a_new_uuid() {
    let fixture = fixture("revival");
    let mut disambiguation = read(&fixture.0, DISAMBIGUATION);
    disambiguation["senses"]
        .as_array_mut()
        .unwrap()
        .push(json!({
        "id": "44444444-4444-4444-8444-444444444444", "label": "T_4",
        "definition_id": DEF_Z, "lean_declaration": "TruthCore.Fix.fixE"}));
    disambiguation["sense_definition_ids"]
        .as_array_mut()
        .unwrap()
        .push(json!(DEF_Z));
    write(&fixture.0, DISAMBIGUATION, &disambiguation);
    fails_with(
        &fixture.0,
        &format!("{DEF_Z} already has sense {SENSE_3} under T"),
    );
}

#[test]
fn term_senses_cannot_name_a_retired_sense() {
    let fixture = fixture("term-senses");
    let path = "corpus/arguments/03-ARG-AD.json";
    let mut argument = read(&fixture.0, path);
    argument["term_senses"] = json!({"T": SENSE_3});
    write(&fixture.0, path, &argument);
    fails_with(
        &fixture.0,
        &format!("term_senses T names '{SENSE_3}', which is not a sense of T"),
    );
}

#[test]
fn the_report_shows_what_each_retirement_keeps_from_mixing() {
    let fixture = fixture("report");
    let output = Command::new(BINARY)
        .arg("--root")
        .arg(&fixture.0)
        .args(["--json", "senses", "report"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    let retired = &report["retired"][0];
    assert_eq!(retired["id"], SENSE_3);
    assert_eq!(retired["category"], "not_a_meaning");
    assert_eq!(retired["reference"], "#1376");
    // ARG-AD (A, linked to T_1, gives D, linked to T_3) would mix.
    assert_eq!(
        retired["would_mix"],
        json!(["43fd1d4c-2bf8-50b8-bfe2-91dfc00495f2"])
    );
}

#[test]
fn every_retirement_names_an_existing_decision() {
    let fixture = fixture("decision");
    edit_sense(&fixture.0, |sense| {
        sense["retired"]["reference"] = json!("docs/decisions/2099-01-01-01-missing.md");
    });
    fails_with(
        &fixture.0,
        "retired.reference docs/decisions/2099-01-01-01-missing.md does not exist",
    );
    fs::create_dir_all(fixture.0.join("docs/decisions")).unwrap();
    fs::write(
        fixture.0.join("docs/decisions/2099-01-01-01-missing.md"),
        "entry\n",
    )
    .unwrap();
    let output = check(&fixture.0);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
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

fn ratchet(root: &Path) -> Output {
    Command::new(BINARY)
        .arg("--root")
        .arg(root)
        .args(["senses", "ratchet", "--base", "HEAD^"])
        .output()
        .unwrap()
}

/// The base commit has T_3 without its retirement; the head retires it.
fn retired_since_base(name: &str, reference: &str) -> Fixture {
    let fixture = fixture(name);
    git(&fixture.0, &["init", "-q"]);
    let mut disambiguation = read(&fixture.0, DISAMBIGUATION);
    let retired = disambiguation["senses"][2]["retired"].clone();
    disambiguation["senses"][2]
        .as_object_mut()
        .unwrap()
        .remove("retired");
    write(&fixture.0, DISAMBIGUATION, &disambiguation);
    git(&fixture.0, &["add", "-A"]);
    git(&fixture.0, &["commit", "-q", "-m", "base"]);
    disambiguation["senses"][2]["retired"] = retired;
    disambiguation["senses"][2]["retired"]["reference"] = json!(reference);
    write(&fixture.0, DISAMBIGUATION, &disambiguation);
    git(&fixture.0, &["add", "-A"]);
    git(&fixture.0, &["commit", "-q", "-m", "retire"]);
    fixture
}

#[test]
fn the_ratchet_fails_a_new_carrier_retirement_without_an_entry() {
    let fixture = retired_since_base("ratchet-unconfirmed", "#1376");
    fs::remove_file(fixture.0.join(STATUS)).unwrap();
    let output = ratchet(&fixture.0);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{stderr}");
    assert!(
        stderr.contains("newly retired sense T_3")
            && stderr.contains("cannot be confirmed to be a Type-valued declaration"),
        "{stderr}"
    );
    // Once the retirement is in the base, a stale or missing entry no
    // longer fails the ratchet; truth check only warns.
    git(&fixture.0, &["add", "-A"]);
    git(&fixture.0, &["commit", "-q", "-m", "drop the cache"]);
    git(&fixture.0, &["commit", "-q", "--allow-empty", "-m", "next"]);
    let again = ratchet(&fixture.0);
    assert!(
        again.status.success(),
        "{}",
        String::from_utf8_lossy(&again.stderr)
    );
}

#[test]
fn the_ratchet_lists_a_new_retirement() {
    let fixture = retired_since_base("ratchet-ok", "#1376");
    let output = ratchet(&fixture.0);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        stdout.contains(&format!(
            "newly retired sense: T_3 [{SENSE_3}] of T (not_a_meaning; #1376)"
        )),
        "{stdout}"
    );
    assert!(
        stdout.contains("linked by 1 statement(s); would mix without it: 43fd1d4c"),
        "{stdout}"
    );
    // An unchanged retirement is not new at the next revision.
    git(&fixture.0, &["commit", "-q", "--allow-empty", "-m", "next"]);
    let again = String::from_utf8_lossy(&ratchet(&fixture.0).stdout).into_owned();
    assert!(!again.contains("newly retired sense"), "{again}");
}

#[test]
fn the_ratchet_fails_a_new_retirement_without_a_decision() {
    let fixture = retired_since_base("ratchet-missing", "docs/decisions/2099-01-01-01-missing.md");
    let output = ratchet(&fixture.0);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(stderr.contains("does not exist"), "{stderr}");
}

// Permitted relabels (#2222). The base lists ARG-AD under T with T_1 and the
// still active T_3; the head may retire T_3 and rename it in that entry.

const SENSE_2: &str = "22222222-2222-4222-9222-222222222222";
const ARG_AD: &str = "43fd1d4c-2bf8-50b8-bfe2-91dfc00495f2";
const ALLOWLIST: &str = "corpus/sense-index-allowlist.json";

fn write_allowlist(root: &Path, senses: &[&str]) {
    let mut allowlist = read(root, ALLOWLIST);
    allowlist["arguments"][ARG_AD] = json!({"T": senses});
    write(root, ALLOWLIST, &allowlist);
}

/// Base: T_3 active and ARG-AD allowlisted with T_1 and T_3. Head: T_3 retired
/// as `duplicate_of` `target` (or left active when `None`) and ARG-AD listed
/// with `head_senses`.
fn relabel_fixture(name: &str, target: Option<&str>, head_senses: &[&str]) -> Fixture {
    relabel_fixture_with(
        name,
        target.map(|target| {
            json!({"category": "duplicate_of", "duplicate_of": target,
                   "reason": "Retired in the fixture: the same meaning as its target.",
                   "reference": "#2222"})
        }),
        head_senses,
    )
}

/// [`relabel_fixture`] with an arbitrary head retirement of T_3.
fn relabel_fixture_with(name: &str, retirement: Option<Value>, head_senses: &[&str]) -> Fixture {
    let fixture = fixture(name);
    git(&fixture.0, &["init", "-q"]);
    let mut disambiguation = read(&fixture.0, DISAMBIGUATION);
    disambiguation["senses"][2]
        .as_object_mut()
        .unwrap()
        .remove("retired");
    write(&fixture.0, DISAMBIGUATION, &disambiguation);
    write_allowlist(&fixture.0, &[SENSE_1, SENSE_3]);
    git(&fixture.0, &["add", "-A"]);
    git(&fixture.0, &["commit", "-q", "-m", "base"]);
    if let Some(retirement) = retirement {
        disambiguation["senses"][2]["retired"] = retirement;
        write(&fixture.0, DISAMBIGUATION, &disambiguation);
    }
    write_allowlist(&fixture.0, head_senses);
    git(&fixture.0, &["add", "-A"]);
    git(&fixture.0, &["commit", "-q", "-m", "head"]);
    fixture
}

fn added_entry(output: &Output, sense: &str) -> bool {
    String::from_utf8_lossy(&output.stderr).contains(&format!(
        "entry added to {ALLOWLIST}: {ARG_AD} / T / {sense}"
    ))
}

#[test]
fn the_ratchet_permits_a_relabel_to_the_retirement_target() {
    let fixture = relabel_fixture("relabel-ok", Some(SENSE_2), &[SENSE_1, SENSE_2]);
    let output = ratchet(&fixture.0);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let retirement = stdout
        .find(&format!("newly retired sense: T_3 [{SENSE_3}]"))
        .expect("retirement listed");
    let relabel = stdout
        .find(&format!(
            "  permitted relabel under T_3 [{SENSE_3}] (#2222): {ARG_AD} / T: {SENSE_3} -> {SENSE_2}"
        ))
        .unwrap_or_else(|| panic!("relabel not listed: {stdout}"));
    assert!(retirement < relabel, "{stdout}");
}

#[test]
fn the_ratchet_rejects_a_relabel_to_another_sense() {
    // T_3 is a duplicate of T_1, so naming T_2 in its place is an addition.
    let fixture = relabel_fixture("relabel-other", Some(SENSE_1), &[SENSE_1, SENSE_2]);
    let output = ratchet(&fixture.0);
    assert!(!output.status.success());
    assert!(
        added_entry(&output, SENSE_2),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn the_ratchet_rejects_a_relabel_without_a_retirement() {
    let fixture = relabel_fixture("relabel-unretired", None, &[SENSE_1, SENSE_2]);
    let output = ratchet(&fixture.0);
    assert!(!output.status.success());
    assert!(
        added_entry(&output, SENSE_2),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn the_ratchet_rejects_a_relabel_that_changes_other_senses() {
    // The target replaces T_3, but T_1 is dropped as well: not a pure rename.
    let fixture = relabel_fixture("relabel-reshaped", Some(SENSE_2), &[SENSE_2]);
    let output = ratchet(&fixture.0);
    assert!(!output.status.success());
    assert!(
        added_entry(&output, SENSE_2),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        !String::from_utf8_lossy(&output.stdout).contains("permitted relabel"),
        "{}",
        String::from_utf8_lossy(&output.stdout)
    );
}

#[test]
fn the_ratchet_rejects_a_relabel_under_a_not_a_meaning_retirement() {
    let retirement = json!({"category": "not_a_meaning",
                            "reason": "Retired in the fixture: a shared dictionary.",
                            "reference": "#2222"});
    let fixture = relabel_fixture_with(
        "relabel-not-a-meaning",
        Some(retirement),
        &[SENSE_1, SENSE_2],
    );
    let output = ratchet(&fixture.0);
    assert!(!output.status.success());
    assert!(
        added_entry(&output, SENSE_2),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn the_ratchet_rejects_a_relabel_to_another_terms_sense() {
    // U_1 is a sense of another term; T_3 cannot be its duplicate, so naming
    // it in T's entry is an addition, not a relabel.
    const SENSE_U: &str = "44444444-4444-4444-8444-444444444444";
    let fixture = relabel_fixture("relabel-other-term", Some(SENSE_U), &[SENSE_1, SENSE_U]);
    write(
        &fixture.0,
        "corpus/disambiguations/01-DISAMB-U.json",
        &json!({"id": "55555555-5555-4555-8555-555555555555", "label": "U", "term": "u",
                "resolution": "fixture", "term_label": "U",
                "sense_definition_ids": [DEF_Z],
                "senses": [{"id": SENSE_U, "label": "U_1", "definition_id": DEF_Z,
                            "lean_declaration": "TruthCore.Fix.fixD"}]}),
    );
    git(&fixture.0, &["add", "-A"]);
    git(&fixture.0, &["commit", "-q", "--amend", "-m", "head"]);
    let output = ratchet(&fixture.0);
    assert!(!output.status.success());
    assert!(
        added_entry(&output, SENSE_U),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    fails_with(
        &fixture.0,
        "duplicate_of must name an active sense of the same record",
    );
}

#[test]
fn a_duplicate_names_the_same_lean_declaration_as_its_target() {
    let fixture = fixture("duplicate-declaration");
    edit_sense(&fixture.0, |sense| {
        sense["retired"] = json!({"category": "duplicate_of", "duplicate_of": SENSE_1,
                                  "reason": "Retired in the fixture: the same meaning as T_1.",
                                  "reference": "#2222"});
    });
    // T_3 names FixDictionary and T_1 names fixB: distinct declarations,
    // distinct senses.
    fails_with(
        &fixture.0,
        "a duplicate_of retirement must name the same lean_declaration as its target (TruthCore.Fix.FixDictionary against TruthCore.Fix.fixB)",
    );
    edit_sense(&fixture.0, |sense| {
        sense["lean_declaration"] = json!("TruthCore.Fix.fixB");
    });
    let output = check(&fixture.0);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

// Misregistered senses (#2266): a meaning of another term registered under T
// by mistake. The entry may name a Prop-valued declaration, but its
// definition must stay an active sense of a different term.

const DISAMBIGUATION_U: &str = "corpus/disambiguations/01-DISAMB-U.json";
const SENSE_U1: &str = "44444444-4444-4444-8444-444444444444";
const SENSE_U2: &str = "55555555-5555-4555-8555-555555555555";
const SENSE_U3: &str = "66666666-6666-4666-8666-666666666666";
const DEF_V: &str = "8b2c4d6e-1f3a-4b5c-8d7e-9f0a1b2c3d4e";
const DEF_W: &str = "9c3d5e7f-2a4b-4c6d-9e8f-0a1b2c3d4e5f";

/// T_3 retired as `misregistered`; with `elsewhere`, DEF-Z is also U_1, an
/// active (or, with `u1_retired`, retired) sense of a second term U.
fn misregistered_fixture(name: &str, elsewhere: bool, u1_retired: bool) -> Fixture {
    let fixture = fixture(name);
    edit_sense(&fixture.0, |sense| {
        sense["retired"] = json!({"category": "misregistered",
            "reason": "Retired in the fixture: a meaning of u, not of t.",
            "reference": "#2266"});
    });
    if elsewhere {
        let mut u1 = json!({"id": SENSE_U1, "label": "U_1", "definition_id": DEF_Z,
                            "lean_declaration": DICTIONARY});
        for (file, id, label) in [
            ("03-DEF-V.json", DEF_V, "first reading"),
            ("04-DEF-W.json", DEF_W, "second reading"),
        ] {
            write(
                &fixture.0,
                &format!("corpus/definitions/{file}"),
                &json!({"id": id, "label": label, "term": "u",
                        "definition": "a reading of u", "basis": "stipulative", "note": "fixture"}),
            );
        }
        let mut listed = vec![json!(DEF_V), json!(DEF_W)];
        if u1_retired {
            u1["retired"] = json!({"category": "not_a_meaning",
                "reason": "Retired in the fixture.", "reference": "#2266"});
        } else {
            listed.insert(0, json!(DEF_Z));
        }
        write(
            &fixture.0,
            DISAMBIGUATION_U,
            &json!({"id": "6a1f0c4e-2d3b-4c5a-9e8f-7a6b5c4d3e2f", "label": "U",
                    "term": "u", "resolution": "one sense here, another there",
                    "sense_definition_ids": listed, "term_label": "U",
                    "senses": [u1, {"id": SENSE_U2, "label": "U_2", "definition_id": DEF_V,
                                    "lean_declaration": "TruthCore.Fix.fixB"},
                               {"id": SENSE_U3, "label": "U_3", "definition_id": DEF_W,
                                "lean_declaration": "TruthCore.Fix.fixE"}]}),
        );
    }
    fixture
}

#[test]
fn a_misregistered_retirement_keeps_its_meaning_under_another_term() {
    let fixture = misregistered_fixture("misregistered-ok", true, false);
    let output = check(&fixture.0);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn a_misregistered_retirement_needs_an_active_sense_of_another_term() {
    let fixture = misregistered_fixture("misregistered-alone", false, false);
    fails_with(
        &fixture.0,
        "sense T_3: a misregistered retirement must name a definition that is an active sense of another term",
    );
    let retired = misregistered_fixture("misregistered-retired-there", true, true);
    fails_with(
        &retired.0,
        "sense T_3: a misregistered retirement must name a definition that is an active sense of another term",
    );
}

#[test]
fn a_misregistered_retirement_may_name_a_predicate() {
    // The Type-valued guard is for not_a_meaning only.
    let fixture = misregistered_fixture("misregistered-prop", true, false);
    write_status(
        &fixture.0,
        json!({"found": true, "kind": "def", "module": "TruthCore.Fix.Solution",
               "proof": false, "type_former": false}),
    );
    let output = check(&fixture.0);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    assert!(!stderr.contains("Type-valued"), "{stderr}");
}

#[test]
fn the_ratchet_lists_a_new_misregistered_retirement() {
    let fixture = misregistered_fixture("misregistered-ratchet", true, false);
    git(&fixture.0, &["init", "-q"]);
    let mut disambiguation = read(&fixture.0, DISAMBIGUATION);
    let retired = disambiguation["senses"][2]["retired"].clone();
    disambiguation["senses"][2]
        .as_object_mut()
        .unwrap()
        .remove("retired");
    write(&fixture.0, DISAMBIGUATION, &disambiguation);
    git(&fixture.0, &["add", "-A"]);
    git(&fixture.0, &["commit", "-q", "-m", "base"]);
    disambiguation["senses"][2]["retired"] = retired;
    write(&fixture.0, DISAMBIGUATION, &disambiguation);
    git(&fixture.0, &["add", "-A"]);
    git(&fixture.0, &["commit", "-q", "-m", "retire"]);
    let output = ratchet(&fixture.0);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        stdout.contains(&format!(
            "newly retired sense: T_3 [{SENSE_3}] of T (misregistered; #2266)"
        )),
        "{stdout}"
    );
    assert!(
        stdout.contains("would mix without it: 43fd1d4c"),
        "{stdout}"
    );
}

// Declaration-only re-points (#2297). The base has T_3 active, linked from D,
// so ARG-AD mixes T_1 and T_3 and is allowlisted; the head keeps T_3's uuid
// and definition but changes its declaration and, as a re-point relinks
// statements by their type's reach, unlinks D.

const REPOINTED: &str = "TruthCore.Fix.FixDictionaryThin";
const DEF_OTHER: &str = "8e5b0f3c-6a1d-4c7e-9b2a-3f4d5e6a7b8c";

/// Base: T_3 active, ARG-AD allowlisted with T_1 and T_3, a schema-2
/// inclusion export; head: `edit` applied to T_3 and the working tree.
fn repoint_fixture(name: &str, edit: impl FnOnce(&Path, &mut Value)) -> Fixture {
    let fixture = fixture(name);
    git(&fixture.0, &["init", "-q"]);
    let mut disambiguation = read(&fixture.0, DISAMBIGUATION);
    disambiguation["senses"][2]
        .as_object_mut()
        .unwrap()
        .remove("retired");
    write(&fixture.0, DISAMBIGUATION, &disambiguation);
    write_allowlist(&fixture.0, &[SENSE_1, SENSE_3]);
    let statement = read(&fixture.0, "corpus/statements/03-STMT-D.json");
    let declaration = statement["lean_declaration"].as_str().unwrap();
    let inclusions = truth::senses::inclusions::FILE;
    write(
        &fixture.0,
        inclusions,
        &json!({"schema_version": 2, "inputs": truth::senses::inclusions::inputs(&fixture.0),
                "inclusions": {}, "spans": {}, "contexts": {},
                "records": {declaration: {"direct": [], "positive": [], "unfolded": []}}}),
    );
    git(&fixture.0, &["add", "-A"]);
    git(&fixture.0, &["commit", "-q", "-m", "base"]);
    fs::remove_file(fixture.0.join(inclusions)).unwrap();
    edit(&fixture.0, &mut disambiguation["senses"][2]);
    write(&fixture.0, DISAMBIGUATION, &disambiguation);
    git(&fixture.0, &["add", "-A"]);
    git(&fixture.0, &["commit", "-q", "-m", "head"]);
    fixture
}

fn senses_json(root: &Path, args: &[&str]) -> (bool, Value) {
    let output = Command::new(BINARY)
        .arg("--root")
        .arg(root)
        .arg("--json")
        .arg("senses")
        .args(args)
        .output()
        .unwrap();
    // A failure's JSON goes to stderr.
    let text = if output.status.success() {
        &output.stdout
    } else {
        &output.stderr
    };
    let value = serde_json::from_slice(text).unwrap_or_else(|_| {
        panic!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    (output.status.success(), value)
}

#[test]
fn the_ratchet_lists_a_declaration_only_repoint_and_the_mixing_it_removes() {
    let fixture = repoint_fixture("repoint", |root, sense| {
        sense["lean_declaration"] = json!(REPOINTED);
        let path = "corpus/statements/03-STMT-D.json";
        let mut statement = read(root, path);
        statement["definition_ids"] = json!([]);
        write(root, path, &statement);
        let mut allowlist = read(root, ALLOWLIST);
        allowlist["arguments"]
            .as_object_mut()
            .unwrap()
            .remove(ARG_AD);
        write(root, ALLOWLIST, &allowlist);
    });
    let output = ratchet(&fixture.0);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        stdout.contains("1 declaration-only re-point(s) since HEAD^, listed for review like retirements, not counted as progress"),
        "{stdout}"
    );
    assert!(
        stdout.contains(&format!(
            "re-pointed sense: T_3 [{SENSE_3}] of T: {DICTIONARY} -> {REPOINTED}; \
             mixing removed in 1 argument(s): {ARG_AD}"
        )),
        "{stdout}"
    );
    let (ok, value) = senses_json(&fixture.0, &["ratchet", "--base", "HEAD^"]);
    assert!(ok, "{value}");
    assert_eq!(
        value["repoints"],
        json!([{"path": DISAMBIGUATION, "id": SENSE_3, "label": "T_3", "term": "T",
                "definition_id": DEF_Z,
                "declaration": {"base": DICTIONARY, "head": REPOINTED},
                "mixing_removed": [ARG_AD]}])
    );
    let (ok, value) = senses_json(&fixture.0, &["report", "--base", "HEAD^"]);
    assert!(ok, "{value}");
    assert_eq!(value["repoints"][0]["mixing_removed"], json!([ARG_AD]));
    // An unchanged sense is no re-point at the next revision.
    git(&fixture.0, &["commit", "-q", "--allow-empty", "-m", "next"]);
    let again = String::from_utf8_lossy(&ratchet(&fixture.0).stdout).into_owned();
    assert!(!again.contains("re-point"), "{again}");
}

#[test]
fn the_ratchet_refuses_a_sense_uuid_given_another_definition() {
    let fixture = repoint_fixture("redefined", |root, sense| {
        write(
            root,
            "corpus/definitions/03-DEF-OTHER.json",
            &json!({"id": DEF_OTHER, "label": "Another meaning of t", "term": "t",
                    "definition": "a different meaning", "basis": "stipulative",
                    "note": "fixture"}),
        );
        sense["definition_id"] = json!(DEF_OTHER);
    });
    let output = ratchet(&fixture.0);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{stderr}");
    assert!(
        stderr.contains(&format!(
            "sense ratchet: sense T_3 [{SENSE_3}] of T changed its definition_id from {DEF_Z} to {DEF_OTHER}"
        )) && stderr.contains("retire the sense and append a new one"),
        "{stderr}"
    );
    let (ok, value) = senses_json(&fixture.0, &["ratchet", "--base", "HEAD^"]);
    assert!(!ok);
    let error = &value["error"];
    assert_eq!(
        error["refused_repoints"][0]["head_definition_id"],
        DEF_OTHER
    );
    assert_eq!(error["repoints"], json!([]));
    let (ok, value) = senses_json(&fixture.0, &["report", "--base", "HEAD^"]);
    assert!(!ok);
    assert_eq!(value["error"]["code"], "sense_redefined");
}
