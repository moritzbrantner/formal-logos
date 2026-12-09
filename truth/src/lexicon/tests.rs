//! Fixture-corpus tests of the lexicon check, allowlist and multi-sense rule.

use super::*;
use std::path::PathBuf;

const D1: &str = "11111111-1111-4111-8111-111111111111";
const D2: &str = "22222222-2222-4222-8222-222222222222";
const X: &str = "33333333-3333-4333-8333-333333333333";

struct Fixture(PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write(root: &Path, path: &str, value: Value) {
    let path = root.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, serde_json::to_string_pretty(&value).unwrap()).unwrap();
}

fn entry(root: &Path, n: u32, fields: Value) {
    let id = format!("{n:08x}-0000-4000-8000-000000000000");
    let mut fields = fields.as_object().unwrap().clone();
    fields.insert("id".into(), json!(id));
    let label = format!(
        "{} ({})",
        fields["lemma"].as_str().unwrap(),
        fields["class"].as_str().unwrap()
    );
    fields.entry("label").or_insert(json!(label));
    write(
        root,
        &format!("{DIRECTORY}/{id}.json"),
        Value::Object(fields),
    );
}

fn statement(root: &Path, id: &str, text: &str, definitions: &[&str]) {
    let mut fields = json!({"id": id, "label": format!("statement {id}"), "paraphrase": text});
    if !definitions.is_empty() {
        fields["definition_ids"] = json!(definitions);
    }
    write(root, &format!("corpus/statements/{id}.json"), fields);
}

fn fixture(name: &str) -> Fixture {
    let root = std::env::temp_dir().join(format!("truth-lexicon-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    for (id, term) in [(D1, "cause (efficient)"), (D2, "cause (final)")] {
        write(
            &root,
            &format!("corpus/definitions/{id}.json"),
            json!({"id": id, "label": term, "term": term, "definition": "That by which.", "basis": "stipulative", "note": "Fixture."}),
        );
    }
    write(
        &root,
        &format!("corpus/disambiguations/{X}.json"),
        json!({"id": X, "label": "Cause", "term": "cause", "term_label": "CAUSE", "resolution": "Two senses.",
               "sense_definition_ids": [D1, D2],
               "senses": [{"id": "44444444-4444-4444-8444-444444444444", "label": "CAUSE_1", "definition_id": D1},
                          {"id": "55555555-5555-4555-8555-555555555555", "label": "CAUSE_2", "definition_id": D2}]}),
    );
    // Strict, so violations are errors; `warn_mode_reports_without_failing`
    // covers the default.
    write(
        &root,
        CONFIG,
        json!({"schema_version": 1, "strict": true, "strict_token_coverage": 0.95}),
    );
    entry(
        &root,
        1,
        json!({"lemma": "the", "class": "function", "category": "article"}),
    );
    entry(
        &root,
        2,
        json!({"lemma": "be", "class": "function", "category": "auxiliary", "forms": ["is"]}),
    );
    entry(
        &root,
        3,
        json!({"lemma": "cause", "class": "technical", "definition_ids": [D1, D2], "disambiguation_ids": [X]}),
    );
    entry(
        &root,
        4,
        json!({"lemma": "prior", "class": "ordinary", "gloss": "Earlier in some order."}),
    );
    entry(
        &root,
        5,
        json!({"lemma": "two", "class": "function", "category": "numeral"}),
    );
    entry(
        &root,
        6,
        json!({"lemma": "sense", "class": "ordinary", "gloss": "A meaning of a word."}),
    );
    entry(
        &root,
        7,
        json!({"lemma": "that", "class": "function", "category": "determiner"}),
    );
    entry(
        &root,
        8,
        json!({"lemma": "by", "class": "function", "category": "preposition"}),
    );
    entry(
        &root,
        9,
        json!({"lemma": "which", "class": "function", "category": "determiner"}),
    );
    entry(
        &root,
        10,
        json!({"lemma": "fixture", "class": "ordinary", "gloss": "A test record."}),
    );
    Fixture(root)
}

#[test]
fn traced_and_linked_prose_passes() {
    let fx = fixture("pass");
    statement(&fx.0, "s1", "The causes are prior.", &[D1]);
    // `are` is not a form of `be` here: add it to show the forms override.
    let check = check(&fx.0);
    assert!(check.is_err(), "'are' is untraced");
    entry(
        &fx.0,
        2,
        json!({"lemma": "be", "class": "function", "category": "auxiliary", "forms": ["is", "are"]}),
    );
    let report = check_ok(&fx.0);
    assert_eq!(report.backlog_fields, 0);
}

fn check_ok(root: &Path) -> Report {
    super::check(root).unwrap().expect("lexicon present")
}

#[test]
fn untraced_word_and_unlinked_sense_fail() {
    let fx = fixture("fail");
    statement(&fx.0, "s1", "The cause is mysterious.", &[]);
    let error = super::check(&fx.0).unwrap_err();
    assert!(error.contains("untraced word: 'mysterious'"), "{error}");
    assert!(error.contains("senses linked: 'cause'"), "{error}");
}

#[test]
fn a_sense_tag_links_and_resolves() {
    let fx = fixture("tag");
    statement(&fx.0, "s1", "The cause is CAUSE_2 prior.", &[]);
    check_ok(&fx.0);
    statement(&fx.0, "s1", "The cause is CAUSE_9 prior.", &[]);
    let error = super::check(&fx.0).unwrap_err();
    assert!(error.contains("'CAUSE_9'"), "{error}");
}

#[test]
fn allowlist_grandfathers_unchanged_fields_only() {
    let fx = fixture("allow");
    statement(&fx.0, "s1", "The cause is mysterious.", &[]);
    let loaded = load(&fx.0).unwrap().unwrap();
    let seeded = needed_allowlist(&loaded.scans, None);
    fs::write(fx.0.join(ALLOWLIST), render_allowlist(&seeded)).unwrap();
    assert_eq!(read_allowlist(&fx.0).unwrap().unwrap(), seeded);
    let report = check_ok(&fx.0);
    assert_eq!(
        (
            report.backlog_fields,
            report.backlog_untraced,
            report.backlog_unlinked
        ),
        (1, 1, 1)
    );
    // A changed field must be fully traced.
    statement(&fx.0, "s1", "The cause is mysterious indeed.", &[]);
    let error = super::check(&fx.0).unwrap_err();
    assert!(
        error.contains("'mysterious'") && error.contains("'indeed'"),
        "{error}"
    );
    // Regeneration only shrinks: the changed field is not re-allowlisted.
    let loaded = load(&fx.0).unwrap().unwrap();
    assert!(needed_allowlist(&loaded.scans, Some(&seeded)).is_empty());
    // Tracing the word and linking a sense makes the entry removable; the
    // link is outside the hashed prose.
    statement(&fx.0, "s1", "The cause is mysterious.", &[D1]);
    entry(
        &fx.0,
        11,
        json!({"lemma": "mysterious", "class": "ordinary", "gloss": "Not understood."}),
    );
    let report = check_ok(&fx.0);
    assert_eq!(report.removable, 1);
}

#[test]
fn ratchet_rejects_growth() {
    let key = "statements/s1/paraphrase".to_owned();
    let base: Allowlist = [(key.clone(), "fnv1a64:01".to_owned())].into();
    assert!(ratchet(&base, &base).is_empty());
    assert!(ratchet(&base, &Allowlist::new()).is_empty());
    let rehashed: Allowlist = [(key, "fnv1a64:02".to_owned())].into();
    assert_eq!(ratchet(&base, &rehashed).len(), 1);
    let mut added = base.clone();
    added.insert("statements/s2/paraphrase".into(), "fnv1a64:03".into());
    assert_eq!(ratchet(&base, &added).len(), 1);
}

#[test]
fn schema_one_allowlists_are_read_for_their_hashes() {
    let old = r#"{"schema_version": 1, "fields": {"statements/s1/paraphrase": {"hash": "fnv1a64:01", "untraced": ["a"], "unlinked": []}}}"#;
    let parsed = parse_allowlist(old).unwrap();
    assert_eq!(parsed["statements/s1/paraphrase"], "fnv1a64:01");
    assert_eq!(parse_allowlist(&render_allowlist(&parsed)).unwrap(), parsed);
    assert!(parse_allowlist(r#"{"fields": {"k": 1}}"#).is_err());
}

fn seed(root: &Path) {
    let loaded = load(root).unwrap().unwrap();
    fs::write(
        root.join(ALLOWLIST),
        render_allowlist(&needed_allowlist(&loaded.scans, None)),
    )
    .unwrap();
}

#[test]
fn tracing_a_compound_part_keeps_an_unchanged_field_grandfathered() {
    // Regression (#1652 L1b): `negation-closure` was untraced as a whole;
    // tracing `negation` splits it and exposes the multi-sense `cause` part.
    let fx = fixture("compoundsplit");
    statement(&fx.0, "s1", "The negation-cause is prior.", &[]);
    seed(&fx.0);
    check_ok(&fx.0);
    entry(
        &fx.0,
        17,
        json!({"lemma": "negation", "class": "ordinary", "gloss": "Denial."}),
    );
    let report = check_ok(&fx.0);
    assert!(report.new_violations.is_empty());
    assert_eq!(
        (
            report.backlog_fields,
            report.backlog_untraced,
            report.backlog_unlinked
        ),
        (1, 0, 1)
    );
}

#[test]
fn a_new_multi_sense_entry_creates_no_new_violation_in_unchanged_fields() {
    let fx = fixture("newsense");
    statement(&fx.0, "s1", "The fixture is concrete.", &[]);
    seed(&fx.0);
    check_ok(&fx.0);
    entry(
        &fx.0,
        18,
        json!({"lemma": "concrete", "class": "technical", "definition_ids": [D1, D2], "disambiguation_ids": [X]}),
    );
    let report = check_ok(&fx.0);
    assert!(report.new_violations.is_empty());
    assert_eq!(report.backlog_unlinked, 1);
    // A changed field must link a sense of the new entry.
    statement(&fx.0, "s1", "The fixture is concrete indeed.", &[]);
    entry(
        &fx.0,
        19,
        json!({"lemma": "indeed", "class": "ordinary", "gloss": "In fact."}),
    );
    assert!(super::check(&fx.0).unwrap_err().contains("'concrete'"));
}

#[test]
fn ordinary_sibling_needs_separation_and_exempts() {
    let fx = fixture("sibling");
    statement(&fx.0, "s1", "The cause is prior.", &[]);
    entry(
        &fx.0,
        12,
        json!({"lemma": "cause", "class": "ordinary", "gloss": "What brings something about."}),
    );
    let error = super::check(&fx.0).unwrap_err();
    assert!(error.contains("technical_separation"), "{error}");
    entry(
        &fx.0,
        12,
        json!({"lemma": "cause", "class": "ordinary", "gloss": "What brings something about.",
                            "technical_separation": "Everyday use, not one of the CAUSE senses."}),
    );
    check_ok(&fx.0);
}

#[test]
fn schema_errors() {
    let fx = fixture("schema");
    entry(&fx.0, 13, json!({"lemma": "odd", "class": "nonsense"}));
    assert!(
        super::check(&fx.0)
            .unwrap_err()
            .contains("class must be one of")
    );
    entry(
        &fx.0,
        13,
        json!({"lemma": "odd", "class": "technical", "definition_ids": ["nope"]}),
    );
    assert!(
        super::check(&fx.0)
            .unwrap_err()
            .contains("unknown definition id")
    );
    entry(
        &fx.0,
        13,
        json!({"lemma": "Odd", "class": "ordinary", "gloss": "x"}),
    );
    assert!(
        super::check(&fx.0)
            .unwrap_err()
            .contains("lemma must be lowercase")
    );
    entry(
        &fx.0,
        13,
        json!({"lemma": "odd", "class": "ordinary", "gloss": "x", "definition_ids": [D1]}),
    );
    assert!(
        super::check(&fx.0)
            .unwrap_err()
            .contains("has no definition_ids")
    );
    entry(
        &fx.0,
        13,
        json!({"lemma": "the", "class": "function", "category": "article", "label": "the again"}),
    );
    assert!(
        super::check(&fx.0)
            .unwrap_err()
            .contains("is also an entry")
    );
}

#[test]
fn phrases_trace_their_words() {
    let fx = fixture("phrase");
    entry(
        &fx.0,
        14,
        json!({"lemma": "per se", "class": "technical", "definition_ids": [D1]}),
    );
    statement(&fx.0, "s1", "The cause is per se prior.", &[D1]);
    check_ok(&fx.0);
    // Punctuation breaks the phrase, leaving `se` untraced.
    statement(&fx.0, "s1", "The cause is per, se prior.", &[D1]);
    assert!(super::check(&fx.0).unwrap_err().contains("'se'"));
}

#[test]
fn no_lexicon_directory_means_no_check() {
    let fx = fixture("absent");
    fs::remove_dir_all(fx.0.join(DIRECTORY)).unwrap();
    assert!(super::check(&fx.0).unwrap().is_none());
}

#[test]
fn compound_parts_are_checked_separately() {
    let fx = fixture("compound");
    // `by` is a function word; it must not exempt the technical `cause`.
    statement(&fx.0, "s1", "The by-cause is prior.", &[]);
    let error = super::check(&fx.0).unwrap_err();
    assert!(error.contains("senses linked: 'cause'"), "{error}");
}

#[test]
fn single_letter_compound_parts_are_variables() {
    let fx = fixture("lettercompound");
    // `D` in `D-prior` is a variable, skipped like a standalone letter.
    statement(&fx.0, "s1", "The D-prior sense is prior.", &[]);
    check_ok(&fx.0);
    statement(&fx.0, "s2", "The D-mysterious sense is prior.", &[]);
    let error = super::check(&fx.0).unwrap_err();
    assert!(error.contains("untraced word: 'd-mysterious'"), "{error}");
}

#[test]
fn forms_of_a_phrase_are_indexed() {
    let fx = fixture("phraseform");
    entry(
        &fx.0,
        15,
        json!({"lemma": "per se", "class": "technical", "definition_ids": [D1], "forms": ["per-se"]}),
    );
    statement(&fx.0, "s1", "The cause is per-se prior.", &[D1]);
    check_ok(&fx.0);
}

#[test]
fn an_ordinary_phrase_sibling_exempts_regardless_of_file_order() {
    let fx = fixture("phrasesibling");
    entry(
        &fx.0,
        16,
        json!({"lemma": "per se", "class": "technical", "definition_ids": [D1, D2], "disambiguation_ids": [X]}),
    );
    statement(&fx.0, "s1", "The fixture is per se prior.", &[]);
    assert!(super::check(&fx.0).unwrap_err().contains("'per se'"));
    for n in [1u32 << 31, 0x0f] {
        entry(
            &fx.0,
            n,
            json!({"lemma": "per se", "class": "ordinary", "gloss": "Of itself.", "technical_separation": "Everyday use."}),
        );
        check_ok(&fx.0);
        fs::remove_file(fx.0.join(format!(
            "{DIRECTORY}/{n:08x}-0000-4000-8000-000000000000.json"
        )))
        .unwrap();
    }
}

#[test]
fn warn_mode_reports_without_failing() {
    let fx = fixture("warn");
    write(
        &fx.0,
        CONFIG,
        json!({"schema_version": 1, "strict": false, "strict_token_coverage": 0.5}),
    );
    statement(&fx.0, "s1", "The cause is mysterious.", &[]);
    let report = check_ok(&fx.0);
    assert!(!report.strict);
    assert_eq!(
        report.new_violations.len(),
        2,
        "{:?}",
        report.new_violations
    );
    assert!(report.new_violations[0].contains("1 untraced word: 'mysterious'"));
    assert!(report.new_violations[1].contains("'cause'"));
    assert!(
        report.summary().contains("threshold reached"),
        "{}",
        report.summary()
    );
    assert_eq!(read_config(&fx.0).unwrap().scope, Scope::All);
    // Without the file: warn mode at the default threshold.
    fs::remove_file(fx.0.join(CONFIG)).unwrap();
    assert_eq!(read_config(&fx.0).unwrap(), Config::default());
    assert!(check_ok(&fx.0).summary().contains("warn mode"));
    // Schema errors stay errors in warn mode.
    entry(&fx.0, 13, json!({"lemma": "odd", "class": "nonsense"}));
    assert!(super::check(&fx.0).is_err());
}

#[test]
fn config_errors() {
    let fx = fixture("config");
    for bad in [
        json!({"strict": "no", "strict_token_coverage": 0.9}),
        json!({"strict": true, "strict_token_coverage": 1.5}),
        json!({"strict": true, "strict_token_coverage": 0.9, "extra": 1}),
        json!({"strict": true, "strict_token_coverage": 0.9, "strict_scope": "diff"}),
    ] {
        write(&fx.0, CONFIG, bad);
        assert!(super::check(&fx.0).unwrap_err().contains(CONFIG));
    }
}

/// The scanned field hashes of the fixture as it stands: the base.
fn base_hashes(root: &Path) -> BTreeMap<String, String> {
    field_hashes(&Corpus::load(root).unwrap())
}

fn gate_now(root: &Path, base: &BTreeMap<String, String>) -> Gate {
    let loaded = load(root).unwrap().unwrap();
    let allowlist = read_allowlist(root).unwrap().unwrap_or_default();
    gate(&loaded.scans, &allowlist, base, &read_config(root).unwrap())
}

fn changed_scope(root: &Path, strict: bool) {
    write(
        root,
        CONFIG,
        json!({"schema_version": 1, "strict": strict, "strict_token_coverage": 0.95, "strict_scope": "changed"}),
    );
}

#[test]
fn the_gate_judges_only_fields_new_or_changed_since_the_base() {
    let fx = fixture("gate");
    changed_scope(&fx.0, true);
    // Base: s1 untraced and unlinked (not allowlisted), s2 fully traced.
    statement(&fx.0, "s1", "The cause is mysterious.", &[]);
    statement(&fx.0, "s2", "The cause is prior.", &[D1]);
    let base = base_hashes(&fx.0);
    // Scope `changed`: `truth check` only warns about s1.
    let report = check_ok(&fx.0);
    assert_eq!(report.new_violations.len(), 2);
    assert!(report.summary().contains("strict on changed fields"));
    let unchanged = gate_now(&fx.0, &base);
    assert_eq!((unchanged.changed, unchanged.earlier_fields), (0, 1));
    assert!(!unchanged.failed(), "{}", unchanged.format("BASE"));
    // A link outside the prose does not make the field changed.
    statement(&fx.0, "s1", "The cause is mysterious.", &[D2]);
    assert_eq!(gate_now(&fx.0, &base).changed, 0);
    // A new field and a changed one with findings fail; their words are
    // listed per field, as errors.
    statement(&fx.0, "s2", "The cause is prior indeed.", &[D1]);
    statement(&fx.0, "s3", "The cause is odd.", &[]);
    let failing = gate_now(&fx.0, &base);
    assert_eq!(
        (
            failing.changed,
            failing.failing,
            failing.untraced,
            failing.unlinked
        ),
        (2, 2, 2, 1)
    );
    assert!(failing.failed());
    let text = failing.format("BASE");
    assert!(text.contains("FAILED"), "{text}");
    assert!(
        text.contains(
            "error: lexicon: corpus/statements/s2.json: paraphrase: 1 untraced word: 'indeed'"
        ),
        "{text}"
    );
    assert!(
        text.contains("s3.json: paraphrase: 1 multi-sense technical word"),
        "{text}"
    );
    // Tracing and linking pass the gate.
    statement(&fx.0, "s2", "The cause is prior.", &[D1]);
    statement(&fx.0, "s3", "The cause is CAUSE_1 prior.", &[]);
    let passing = gate_now(&fx.0, &base);
    assert_eq!((passing.changed, passing.failing), (1, 0));
    assert!(!passing.failed() && passing.format("BASE").contains("passed"));
}

#[test]
fn the_gate_warns_when_not_strict_and_spares_allowlisted_text() {
    let fx = fixture("gatewarn");
    changed_scope(&fx.0, false);
    statement(&fx.0, "s1", "The cause is mysterious.", &[]);
    seed(&fx.0);
    let legacy = base_hashes(&fx.0);
    statement(&fx.0, "s1", "The cause is mysterious indeed.", &[]);
    let base = base_hashes(&fx.0);
    // Reverting to the allowlisted legacy text is not judged.
    statement(&fx.0, "s1", "The cause is mysterious.", &[]);
    let revert = gate_now(&fx.0, &base);
    assert_eq!((revert.changed, revert.failing), (1, 0));
    // Not strict: the findings of a changed field are warnings.
    statement(&fx.0, "s1", "The cause is mysterious again.", &[]);
    let warned = gate_now(&fx.0, &legacy);
    assert_eq!(warned.failing, 1);
    assert!(!warned.enforced && !warned.failed());
    assert!(warned.format("BASE").contains("warning: lexicon:"));
    // Scope `all` with strict fails `truth check` itself, as before.
    write(
        &fx.0,
        CONFIG,
        json!({"schema_version": 1, "strict": true, "strict_token_coverage": 0.95, "strict_scope": "all"}),
    );
    assert!(super::check(&fx.0).is_err());
    assert!(gate_now(&fx.0, &legacy).failed());
}

fn claim(root: &Path, id: &str, interpretation: &str, attribution: &str, definitions: &[&str]) {
    // No parent statement: nothing is inherited.
    let mut fields = json!({"id": id, "label": format!("claim {id}"), "statement_id": "s0", "source_id": "src", "locator": "1",
        "status": "candidate", "interpretation": interpretation, "attribution": attribution});
    if !definitions.is_empty() {
        fields["definition_ids"] = json!(definitions);
    }
    write(root, &format!("corpus/claims/{id}.json"), fields);
}

#[test]
fn the_scout_report_lists_findings_left_in_the_unchanged_fields_of_edited_records() {
    let fx = fixture("scout");
    changed_scope(&fx.0, true);
    statement(&fx.0, "s1", "The cause is prior.", &[D1]);
    // Base: k1's attribution is untraced and its interpretation fine; k2 is
    // untraced in both fields; s2 untraced and allowlisted.
    claim(&fx.0, "k1", "The cause is prior.", "Murky wording.", &[D1]);
    claim(&fx.0, "k2", "Murky prose.", "Odd wording.", &[]);
    statement(&fx.0, "s2", "The cause is mysterious.", &[]);
    seed(&fx.0);
    let base = base_hashes(&fx.0);
    let quiet = gate_now(&fx.0, &base);
    assert_eq!((quiet.scout.records, quiet.scout.fields), (0, 0));
    assert!(
        quiet.format("BASE").contains(
            "scout (advisory; AGENTS.md scout's rule): 0 records with prose new or changed since BASE; 0 still have"
        ),
        "{}",
        quiet.format("BASE")
    );
    // A change to link fields alone lists nothing.
    claim(&fx.0, "k2", "Murky prose.", "Odd wording.", &[D1]);
    assert_eq!(gate_now(&fx.0, &base).scout.records, 0);
    // Editing k1's interpretation (traced, passes the gate) lists the
    // untraced words left in its unchanged attribution, without failing.
    claim(
        &fx.0,
        "k1",
        "The cause is prior; prior.",
        "Murky wording.",
        &[D1],
    );
    // Editing s2's allowlisted field: s2 has no other field, nothing listed.
    statement(&fx.0, "s2", "The cause is prior.", &[D1]);
    let gate = gate_now(&fx.0, &base);
    assert!(!gate.failed(), "{}", gate.format("BASE"));
    assert_eq!(
        (
            gate.scout.records,
            gate.scout.records_with_findings,
            gate.scout.fields,
            gate.scout.untraced,
            gate.scout.unlinked
        ),
        (2, 1, 1, 2, 0)
    );
    let text = gate.format("BASE");
    assert!(
        text.contains(
            "scout: lexicon: corpus/claims/k1.json: attribution: 2 untraced words: 'murky', 'wording'"
        ),
        "{text}"
    );
    assert!(!text.contains("k2.json"), "{text}");
    assert!(
        text.contains("2 records with prose new or changed since BASE; 1 still has findings in unchanged prose fields (1 field, 2 untraced words, 0 unlinked multi-sense words): fix those"),
        "{text}"
    );
    // An allowlisted unchanged field is listed too, and unlinked senses
    // count; the scout report never fails the gate.
    claim(&fx.0, "k2", "Murky prose.", "The cause is prior.", &[]);
    let gate = gate_now(&fx.0, &base);
    assert!(gate.failed(), "the new attribution leaves 'cause' unlinked");
    assert!(
        gate.scout.lines.iter().any(
            |line| line.contains("k2.json: interpretation: 2 untraced words: 'murky', 'prose'")
        ),
        "{:?}",
        gate.scout.lines
    );
    claim(&fx.0, "k2", "Murky prose.", "The cause is prior.", &[D1]);
    assert!(!gate_now(&fx.0, &base).failed());
    // Removing a prose field makes its record edited.
    claim(&fx.0, "k1", "The cause is prior.", "Murky wording.", &[D1]);
    write(
        &fx.0,
        "corpus/claims/k2.json",
        json!({"id": "k2", "label": "claim k2", "statement_id": "s0", "source_id": "src",
               "locator": "1", "status": "candidate", "interpretation": "Murky prose."}),
    );
    let removed = gate_now(&fx.0, &base);
    assert_eq!((removed.scout.records, removed.scout.fields), (2, 1));
    assert!(
        removed.scout.lines[0].contains("k2.json: interpretation:"),
        "{:?}",
        removed.scout.lines
    );
}

const D5: &str = "66666666-6666-4666-8666-666666666666";

/// The `cause` entry (fixture entry 3) with these definitions and a note.
fn cause_entry(root: &Path, definitions: &[&str], note: Option<&str>) {
    let mut fields = json!({"lemma": "cause", "class": "technical", "definition_ids": definitions, "disambiguation_ids": [X]});
    if let Some(note) = note {
        fields["note"] = json!(note);
    }
    entry(root, 3, fields);
}

#[test]
fn widening_a_shared_entry_reports_what_it_clears_and_fails_unreviewed() {
    let fx = fixture("widen");
    changed_scope(&fx.0, true);
    // D5 bundles existence with causal dependence; 22 statements link it
    // for some other word and say "cause" unlinked.
    write(
        &fx.0,
        &format!("corpus/definitions/{D5}.json"),
        json!({"id": D5, "label": "existence and causal dependence", "term": "existence and causal dependence", "definition": "That by which.", "basis": "stipulative", "note": "Fixture."}),
    );
    for n in 0..22 {
        statement(&fx.0, &format!("u{n:02}"), "The cause is prior.", &[D5]);
    }
    let base = base_hashes(&fx.0);
    let base_lexicon = load(&fx.0).unwrap().unwrap().lexicon;
    let changes = |root: &Path| {
        let loaded = load(root).unwrap().unwrap();
        let mut gate = gate_now(root, &base);
        gate.sense_changes = sense_changes(&loaded, &base_lexicon, &base);
        gate
    };
    // Unchanged lexicon: nothing to report.
    assert!(changes(&fx.0).sense_changes.is_empty());
    // Adding D5 to `cause` silently clears all 22 findings, 21 of them in
    // fields the change does not touch (u00 is rewritten): it fails.
    cause_entry(&fx.0, &[D1, D2, D5], None);
    statement(&fx.0, "u00", "The cause is prior; prior.", &[D5]);
    let gate = changes(&fx.0);
    let [change] = gate.sense_changes.as_slice() else {
        panic!("{:?}", gate.sense_changes)
    };
    assert_eq!(
        (
            change.cleared,
            change.cleared_unchanged,
            change.added_findings,
            change.examples.len()
        ),
        (22, 21, 0, 5)
    );
    assert_eq!(change.added, ["existence and causal dependence [66666666]"]);
    assert!(change.removed.is_empty() && change.failed());
    assert!(gate.violations.is_empty() && gate.failed());
    let text = gate.format("BASE");
    assert!(
        text.contains("error: lexicon: corpus/lexicon/00000003-0000-4000-8000-000000000000.json: entry 'cause' [00000003]: an added sense clears unlinked-sense findings in 21 prose fields unchanged since BASE (more than 20) with no recorded review")
            && text.contains("record \"sense review: 21 unchanged fields\" in the entry's note"),
        "{text}"
    );
    assert!(
        text.contains("review: lexicon: corpus/lexicon/00000003-0000-4000-8000-000000000000.json: entry 'cause' [00000003]: senses added: existence and causal dependence [66666666]; removed: none; this change alone clears the unlinked-sense finding for 'cause' in 22 fields (21 unchanged since BASE) and adds it in 0; e.g. corpus/statements/u01.json: paraphrase"),
        "{text}"
    );
    // A note with another count does not count as reviewed; the exact count
    // does, and the review line stays.
    cause_entry(
        &fx.0,
        &[D1, D2, D5],
        Some("Fixture; sense review: 20 unchanged fields."),
    );
    assert!(changes(&fx.0).failed());
    cause_entry(
        &fx.0,
        &[D1, D2, D5],
        Some("Fixture; sense review: 21 unchanged fields."),
    );
    let reviewed = changes(&fx.0);
    assert!(!reviewed.failed(), "{}", reviewed.format("BASE"));
    assert!(
        reviewed
            .format("BASE")
            .contains("the note records \"sense review: 21 unchanged fields\"")
    );
    // At or below the threshold the change is reported, not failed.
    for n in 2..22 {
        statement(
            &fx.0,
            &format!("u{n:02}"),
            "The cause is prior; prior.",
            &[D5],
        );
    }
    cause_entry(&fx.0, &[D1, D2, D5], None);
    let small = changes(&fx.0);
    assert_eq!(small.sense_changes[0].cleared_unchanged, 1);
    assert!(!small.failed() && small.format("BASE").contains("review: lexicon: "));
    // Removing a sense reports the findings it adds and never fails.
    let fx = fixture("narrow");
    changed_scope(&fx.0, true);
    statement(&fx.0, "s1", "The cause is prior.", &[D2]);
    let base = base_hashes(&fx.0);
    let base_lexicon = load(&fx.0).unwrap().unwrap().lexicon;
    // `cause` drops D2 and the disambiguation, and takes D5.
    write(
        &fx.0,
        &format!("{DIRECTORY}/00000003-0000-4000-8000-000000000000.json"),
        json!({"id": "00000003-0000-4000-8000-000000000000", "label": "cause (technical)", "lemma": "cause", "class": "technical", "definition_ids": [D1, D5]}),
    );
    write(
        &fx.0,
        &format!("corpus/definitions/{D5}.json"),
        json!({"id": D5, "label": "cause (formal)", "term": "cause (formal)", "definition": "That by which.", "basis": "stipulative", "note": "Fixture."}),
    );
    let loaded = load(&fx.0).unwrap().unwrap();
    let [change] = sense_changes(&loaded, &base_lexicon, &base)
        .try_into()
        .unwrap();
    assert_eq!((change.cleared, change.added_findings), (0, 1));
    assert!(!change.failed() && change.removed.len() == 2, "{change:?}");
}

/// The gate against the base captured by `base` and `base_lexicon`, with
/// the entry review filled as [`revision_gate`] does.
fn reviewed_gate(root: &Path, base: &BTreeMap<String, String>, base_lexicon: &Lexicon) -> Gate {
    let loaded = load(root).unwrap().unwrap();
    let mut gate = gate_now(root, base);
    gate.sense_changes = sense_changes(&loaded, base_lexicon, base);
    gate.trace_changes = trace_changes(&loaded, base_lexicon, base);
    gate
}

#[test]
fn a_new_entry_reports_the_legacy_fields_it_newly_traces_and_fails_unreviewed() {
    let fx = fixture("newentry");
    changed_scope(&fx.0, true);
    // 22 legacy statements say "timeless", untraced at the base.
    for n in 0..22 {
        statement(&fx.0, &format!("t{n:02}"), "The cause is timeless.", &[D1]);
    }
    statement(&fx.0, "p", "The cause is prior.", &[D1]);
    let base = base_hashes(&fx.0);
    let base_lexicon = load(&fx.0).unwrap().unwrap().lexicon;
    assert!(
        reviewed_gate(&fx.0, &base, &base_lexicon)
            .trace_changes
            .is_empty()
    );
    // A new entry for it traces all 22 at once: reported and failed.
    let timeless = |note: Option<&str>| {
        let mut fields =
            json!({"lemma": "timeless", "class": "ordinary", "gloss": "Without time."});
        if let Some(note) = note {
            fields["note"] = json!(note);
        }
        entry(&fx.0, 20, fields);
    };
    timeless(None);
    let gate = reviewed_gate(&fx.0, &base, &base_lexicon);
    let [change] = gate.trace_changes.as_slice() else {
        panic!("{:?}", gate.trace_changes)
    };
    assert_eq!(
        (change.what.as_str(), change.fields, change.unchanged),
        ("new ordinary entry", 22, 22)
    );
    assert!(change.failed() && gate.failed() && gate.violations.is_empty());
    let text = gate.format("BASE");
    assert!(
        text.contains("error: lexicon: corpus/lexicon/00000014-0000-4000-8000-000000000000.json: entry 'timeless' [00000014]: new ordinary entry; words newly trace to it in 22 prose fields unchanged since BASE (more than 20) with no recorded review")
            && text.contains("review: lexicon: corpus/lexicon/00000014-0000-4000-8000-000000000000.json: entry 'timeless' [00000014]: new ordinary entry; words newly trace to it in 22 fields (22 unchanged since BASE); e.g. corpus/statements/t00.json: paraphrase ('timeless')"),
        "{text}"
    );
    // The exact reviewed count in the note passes it.
    timeless(Some("Fixture; sense review: 22 unchanged fields."));
    assert!(!reviewed_gate(&fx.0, &base, &base_lexicon).failed());
    // Prose this PR writes is not counted as unchanged.
    timeless(None);
    for n in 0..2 {
        statement(
            &fx.0,
            &format!("t{n:02}"),
            "The cause is timeless; prior.",
            &[D1],
        );
    }
    let small = reviewed_gate(&fx.0, &base, &base_lexicon);
    assert_eq!(
        (
            small.trace_changes[0].fields,
            small.trace_changes[0].unchanged
        ),
        (22, 20)
    );
    assert!(!small.failed(), "{}", small.format("BASE"));
}

#[test]
fn an_added_form_reports_only_the_uses_it_newly_traces() {
    let fx = fixture("newform");
    changed_scope(&fx.0, true);
    for n in 0..22 {
        statement(&fx.0, &format!("e{n:02}"), "The cause is earlier.", &[D1]);
    }
    for n in 0..3 {
        statement(&fx.0, &format!("p{n}"), "The cause is prior.", &[D1]);
    }
    let base = base_hashes(&fx.0);
    let base_lexicon = load(&fx.0).unwrap().unwrap().lexicon;
    // `prior` (entry 4) gains the form "earlier": the 22 fields that say it
    // are counted, the three that say "prior" are not.
    entry(
        &fx.0,
        4,
        json!({"lemma": "prior", "class": "ordinary", "gloss": "Earlier in some order.", "forms": ["earlier"]}),
    );
    let gate = reviewed_gate(&fx.0, &base, &base_lexicon);
    let [change] = gate.trace_changes.as_slice() else {
        panic!("{:?}", gate.trace_changes)
    };
    assert_eq!(
        (change.what.as_str(), change.fields, change.unchanged),
        ("forms added: 'earlier'", 22, 22)
    );
    assert!(
        change.examples[0].ends_with("('earlier')"),
        "{:?}",
        change.examples
    );
    assert!(gate.failed() && gate.sense_changes.is_empty());
    entry(
        &fx.0,
        4,
        json!({"lemma": "prior", "class": "ordinary", "gloss": "Earlier in some order.", "forms": ["earlier"], "note": "sense review: 22 unchanged fields"}),
    );
    assert!(!reviewed_gate(&fx.0, &base, &base_lexicon).failed());
    // A form that newly traces nothing is reported with zero fields.
    entry(
        &fx.0,
        4,
        json!({"lemma": "prior", "class": "ordinary", "gloss": "Earlier in some order.", "forms": ["anterior"]}),
    );
    let none = reviewed_gate(&fx.0, &base, &base_lexicon);
    assert_eq!((none.trace_changes[0].fields, none.failed()), (0, false));
}

fn record(root: &Path, kind: &str, id: &str, fields: Value) {
    let mut fields = fields.as_object().unwrap().clone();
    fields.insert("id".into(), json!(id));
    fields.insert("label".into(), json!(format!("{kind} {id}")));
    write(
        root,
        &format!("corpus/{kind}/{id}.json"),
        Value::Object(fields),
    );
}

fn scan_of<'a>(scans: &'a [FieldScan], kind: &str, id: &str) -> &'a FieldScan {
    scans
        .iter()
        .find(|scan| scan.kind == kind && scan.id == id)
        .unwrap()
}

#[test]
fn derivation_prose_inherits_its_statements_links_for_review() {
    let fx = fixture("inherit");
    changed_scope(&fx.0, true);
    statement(&fx.0, "p", "The cause is prior.", &[]);
    statement(&fx.0, "c", "The cause is prior.", &[D1]);
    record(
        &fx.0,
        "arguments",
        "a",
        json!({"inference_ids": ["i"], "premise_statement_ids": ["p"], "conclusion_statement_id": "c", "meaning": "The cause is prior."}),
    );
    record(
        &fx.0,
        "inferences",
        "i",
        json!({"input_statement_ids": ["p"], "output_statement_id": "c", "assumption_statement_ids": [], "discharged_statement_ids": [], "rule": "mp", "meaning": "The cause is prior."}),
    );
    record(
        &fx.0,
        "results",
        "r",
        json!({"argument_id": "a", "challenge_module": "C", "solution_module": "S", "theorem": "t", "comparator_config": "c.json", "status": "verified", "description": "The cause is prior."}),
    );
    record(
        &fx.0,
        "arguments",
        "bare",
        json!({"inference_ids": ["i"], "premise_statement_ids": ["p"], "conclusion_statement_id": "p", "meaning": "The cause is prior."}),
    );
    let loaded = load(&fx.0).unwrap().unwrap();
    // The conclusion's link to CAUSE_1 is available to the argument, the
    // inference and (through its argument) the result, and listed for review.
    for (kind, id, from) in [
        ("arguments", "a", "conclusion statement c"),
        ("inferences", "i", "output statement c"),
        ("results", "r", "argument's conclusion statement c"),
    ] {
        let scan = scan_of(&loaded.scans, kind, id);
        assert!(scan.unlinked.is_empty(), "{kind}");
        let notes: Vec<&String> = scan.inherited["cause"].iter().collect();
        assert_eq!(notes.len(), 1, "{kind}: {notes:?}");
        assert!(
            notes[0].contains("cause (efficient) [11111111]") && notes[0].contains(from),
            "{notes:?}"
        );
    }
    // No parent links a sense: still unlinked; inheritance asserts nothing.
    let bare = scan_of(&loaded.scans, "arguments", "bare");
    assert!(bare.unlinked.contains("cause") && bare.inherited.is_empty());
    // A statement inherits from nothing.
    assert!(
        scan_of(&loaded.scans, "statements", "p")
            .unlinked
            .contains("cause")
    );
    // The gate passes the new argument and lists the inherited use for review.
    let gate = gate_now(&fx.0, &BTreeMap::new());
    assert!(
        gate.inherited
            .iter()
            .any(|line| line.contains("arguments/a.json: meaning: 'cause' is linked only through")),
        "{:?}",
        gate.inherited
    );
    assert!(
        gate.format("BASE")
            .contains("review: lexicon: corpus/arguments/a.json")
    );
    // Prose that uses another sense links it itself: its own link wins and
    // nothing is inherited.
    record(
        &fx.0,
        "arguments",
        "a",
        json!({"inference_ids": ["i"], "premise_statement_ids": ["p"], "conclusion_statement_id": "c", "meaning": "The cause is prior.", "definition_ids": [D2]}),
    );
    let loaded = load(&fx.0).unwrap().unwrap();
    let own = scan_of(&loaded.scans, "arguments", "a");
    assert!(own.unlinked.is_empty() && own.inherited.is_empty());
}

fn definition(root: &Path, id: &str, label: &str) {
    write(
        root,
        &format!("corpus/definitions/{id}.json"),
        json!({"id": id, "label": label, "term": "cause", "definition": "That by which.", "basis": "stipulative", "note": "Fixture."}),
    );
}

#[test]
fn a_definition_label_tag_resolves_only_when_unique_and_unregistered() {
    let fx = fixture("deftag");
    definition(&fx.0, D1, "EFFICIENT_CAUSING_1: That by which.");
    statement(&fx.0, "s1", "The cause is EFFICIENT_CAUSING_1 prior.", &[]);
    // The tag traces to D1 and links its sense of `cause`.
    check_ok(&fx.0);
    let loaded = load(&fx.0).unwrap().unwrap();
    let scan = scan_of(&loaded.scans, "statements", "s1");
    assert!(scan.occurrences.contains(&(
        "EFFICIENT_CAUSING_1".into(),
        Trace::DefinitionTag(D1.into())
    )));
    // Two definitions with the same leading tag: no guess, untraced, and the
    // message says how to fix it.
    definition(
        &fx.0,
        D2,
        "EFFICIENT_CAUSING_1: That for the sake of which.",
    );
    let error = super::check(&fx.0).unwrap_err();
    assert!(
        error.contains("'EFFICIENT_CAUSING_1'")
            && error.contains("unknown sense tag must be replaced by a registered one"),
        "{error}"
    );
    // A registered sense label wins over a definition label.
    definition(&fx.0, D2, "CAUSE_1: That for the sake of which.");
    let loaded = load(&fx.0).unwrap().unwrap();
    assert!(!loaded.senses.definition_tags.contains_key("CAUSE_1"));
    assert_eq!(loaded.senses.definition_tags["EFFICIENT_CAUSING_1"], D1);
}
