# Lexicon

Owner direction (2026-11-15, #1652): "create the necessary infrastructure for
us to have a proper dictionary or glossary or something alike, so that we can
make sure that every single word we use in prose can be traced and explained."

The lexicon is `corpus/lexicon/`, one JSON record per lemma, checked by
`truth check`. It traces each word in corpus prose to an entry. It also
requires a record that uses a technical word with several senses to link
one of those senses. The schema is in [the corpus model](corpus-model.md#lexicon).

**Boundaries.** A gloss explains how the corpus uses a word. It is neither
evidence nor a source claim. Load-bearing technical terms keep their
`DEF-…`/`DISAMB-…` records under the existing definition and review rules: a
technical entry only points at them. Lexicon status never changes proof,
source or frontier closure.

## What is scanned

| Kind | Fields |
| --- | --- |
| statements | `paraphrase` |
| claims | `interpretation`, `attribution` |
| inferences, arguments | `meaning` |
| results | `description` |
| definitions | `definition`, `note` |
| disambiguations | `resolution` |
| attempts | `summary`, `blocker` |

The list is `lexicon::SCANNED` in `truth/src/lexicon/mod.rs`. Slice L4 extends
it to `docs/notes/` and Lean doc comments.

## Tokens

The tokenizer is deterministic and rule-based (`truth/src/lexicon/tokenize.rs`).
It skips the following, which are not words of prose:

- code spans in backticks and URLs;
- uuids and hex id prefixes (`7a63a3fe`);
- legacy ids (`STMT-CATHOLICISM-TRUE`);
- dotted names and locators (`Profile.grounds`, `q.104`);
- identifiers with an inner capital (`hBridge`, `TruthCore`) or a lowercase
  underscore (`definition_ids`);
- any token containing a digit or other numeric character (`#1590`, `w₀`);
- `#`/`@`/`$`/`\` references;
- single letters other than `a` and `I`, and a single letter's possessive
  (`x's`), which belongs to a variable just as the bare letter does.

An upper snake case token with an underscore (`PRIOR_1`, `SIMPLY_PRIOR_1`,
`WELL_FOUNDEDNESS`) is a sense or term tag. It is traced to the disambiguation
whose sense label or `term_label` it is. Otherwise, when it is the leading
`TAG:` of exactly one definition's label (`HAS_INTELLECT_1: …`), it is traced
to that definition, which names itself so. Any other tag is reported as
untraced, including a short form of a registered label, a tag that two
definition labels share, and a retired sense label no record still carries.
The fix is to write a registered label. Never pick a sense from the tag's head
word: `POTENCY_2` in a motion-model passage is not a sense of the *potency*
definition.

A dotted abbreviation (`e.g.`, `i.e.`) is one token. A hyphenated compound is
traced as a whole, or else part by part; a single-letter part other than `a`
and `I` is a variable and is skipped (`D-directed`, `R-dep`). Punctuation between two words ends a
multi-word lemma.

## Lemmas

A word resolves through these steps:

1. **Exact match.** The lowercase word is a lemma or an explicit `form` of an
   entry. Explicit forms override every rule. Irregular inflections such as
   `is`, `are` and `was` → `be` are forms.
2. **Lemmatizer candidates.** Otherwise the lemmatizer tries these rules in
   order:
   - possessive `'s`/`s'`;
   - plural `-ies`→`y`, `-s`, `-es`, `-ves`→`f`/`fe`, except after `-ss`,
     `-us` or `-is`;
   - past `-ied`→`y`, `-ed`→`e`/∅ or an undoubled final consonant;
   - participle `-ing`→∅/`e`, an undoubled consonant, or `-ying`→`ie`.

   A candidate counts only when the lexicon has it and it is at least three
   letters long. The rules therefore never invent a lemma: `being` does not
   fall back to `be`.

There are no comparative or `-ly` rules, because they mis-fire (`former` →
`form`, `only` → `on`). Such words need their own entry or a form.

A multi-word technical lemma (`per se`, `existential inertia`) traces each of
its words when they appear in sequence with no punctuation between them. The
last word may be inflected.

## The two rules

1. **Untraced word.** Every token resolves to an entry.
2. **Unlinked sense.** A word that resolves only to technical entries, one of
   which has several senses (two or more definitions, or a disambiguation),
   needs a link to one of those senses. The record's **own** links are:
   - its `definition_ids` or `disambiguation_ids`;
   - for a definition or disambiguation, the record itself;
   - a sense or term tag in its label or scanned prose, or a definition-label
     tag (above).

   A record also **inherits** the `definition_ids` and `disambiguation_ids` of
   the records whose content its prose describes (its parents):

   | Kind (field) | Parents |
   | --- | --- |
   | claim (`interpretation`, `attribution`) | the statement it reads |
   | argument (`meaning`) | its conclusion, premise and commitment statements |
   | inference (`meaning`) | its output, input, assumption and discharged statements |
   | result (`description`) | its argument, and that argument's conclusion, premise and commitment statements |

   Only a parent's own links are inherited, never what a parent inherits.
   Statements, definitions and disambiguations have no parents. A parent's link
   says which sense the parent uses. It is made available to the child's
   prose, not asserted of it: the parent may use another sense of the word than
   the child's prose does. So a word that passes **only** through an inherited
   link is listed for review (`truth lexicon check --base`, `review: lexicon:`
   lines; `truth lexicon show WORD`, `linked only through …`). If the prose
   uses another sense, link that sense on the record itself. An own link
   always wins.

   Every judged kind can carry its own links. `truth check` validates the
   `definition_ids` and `disambiguation_ids` of statements, claims, arguments,
   inferences and results. Attempts have no link fields and are exempt from
   this rule.

A word that also has an `ordinary` or `function` entry is exempt from rule 2.
That entry must state `technical_separation`, saying how the everyday use
differs from the technical senses. This exemption is deliberate and needs
review: add such an entry only when the everyday reading is common and really
separable. Review means the independent wording review of the PR plus its
Codex review; the owner does not sign off each entry (owner decision
2026-12-02, #2269). The function word `one` is an example. Do not add one merely to
silence the rule for a word such as *necessary* or *being*.

## Technical entries for load-bearing words (L2b)

Load-bearing philosophical words get no ordinary gloss: their meaning comes
from `DEF-…`/`DISAMB-…` senses. Their technical entries are authored, not
bootstrapped, and follow these rules:

- **Reuse existing senses.** An entry lists existing definitions and
  disambiguations. It creates no new definition for a term that already has
  one, and it does not merge disambiguations of different topics into one.
- **Derived words share the base word's senses.** A noun, adjective or adverb
  of a defined word (*truth* of *true*, *causal* of *cause*, *necessity* of
  *necessary*) is its own lemma. It lists the same senses as the base entry,
  and its `note` names the base.
- **A `note` says which senses the entry lists and why.** The list explains
  how the corpus uses the word. It does not claim to be exhaustive, and the
  rule-2 link of each record still says which sense that record uses.
- **An ordinary sibling only for a separable workflow sense.** Examples are
  *existing* (already in the repository), *move* (a step in an argument) and
  *composition* (of verified results). Technical inflections are explicit
  forms of the technical entry (`moved`, `moves`, `moving`), so only the
  ordinary lemma is exempt from rule 2.
  Exception (owner decision 2026-12-02, #2269.Q2): when the everyday use
  of a word is mainly inflected (*given*, *gives* of a premise or step;
  *withheld* assent), its ordinary sibling may list those forms too, so they
  are exempt like the lemma; the technical entry still lists every defined
  sense.
- **A word with no suitable definition stays untraced.** Examples are *nature*,
  *matter*, *privation* and *becoming*. Such a word waits for a definition
  under the existing definition rules; it gets no gloss as a stand-in.

## Backfill batches

Lessons from the first backfill batch (#2224). They govern every later batch
of ordinary, name and derived technical entries.

- **About 100 entries per PR.** A batch must stay small enough to read every
  use of every entry.
- **Withdraw rather than guess.** An untraced word only stays pending; a
  wrong gloss or a false technical link hides a defined sense. When a check
  below is unclear, leave the word untraced.

Run all of these checks before the first push:

1. **Definition and stem rule.** Match each new `ordinary`/`name` lemma and
   form mechanically against every disambiguation `term` and `term_label`
   (lowercased, underscores as spaces), every definition `term` and label, and
   the words of each definition's Lean declaration name. Then strip the
   prefixes `non-`, `un-`, `in-` and `self-` and the suffixes `-er`, `-ness`,
   `-ity`, `-ly`, `-ion` and `-ive`, and match the stem against the technical
   lemmas and the words deliberately left untraced. Also withdraw the entry
   when any use of the word, in any form, sits in a record that links a
   definition or disambiguation sharing its stem. A hit means the word is
   technical (reuse those records), gets a reviewed ordinary sibling with
   `technical_separation`, or stays untraced; it never gets a bare ordinary
   gloss. Dismiss a hit only when the word is not derived from that base in
   meaning (`respective` from *respect*); `inform`, which looked like such a
   case, is the scholastic "inform" of a formal principle.
2. **Synonyms of sensed terms.** Check whether the word is a synonym,
   morphological relative or near-translation of a term with senses
   (movement and motion, purpose and end, conserve and preservation,
   induce and cause, veridical and true). If its uses sit in records linking
   those senses, link them or leave the word untraced.
3. **Mathematical glosses.** A gloss for an order, topology, algebra,
   measure, probability, logic or set-theory term must be correct in general
   for the Mathlib or Lean definition its uses rely on, not only for one
   example domain (an automorphism has an inverse; compactness is the
   open-cover property).
4. **Read every use.** Generate all contexts of every new entry (not a
   sample) and read them. Rewrite a gloss only when a broader gloss honestly
   covers every use (*charge* as accusation, commission and electric charge;
   *ray* as a successor path); otherwise withdraw the entry.
5. **Part-wise fallback.** A withdrawn hyphenated word must not still be
   traced part by part (`stand-in` as `stand` and `in`).

Lessons from the review of batches 2–4 (#2274, #2275, #2280) add four
checks:

6. **Every inflection, every term.** Run check 1 on all regular inflections
   of the lemma (`-s`, `-es`, `-ed`, `-ing`, with `e`-drop and `y`→`ies`),
   not only the forms that happen to be untraced (`minimizing` in "wholly
   good (outcome-minimizing)"). A hit in a definition or disambiguation
   term, label, term label, sense label or Lean name is dismissed only when
   it is a person's name, a cited work's title or a count (`Dasgupta`,
   "Hume, Treatise I.3.6", "full-eighteen-input"). A same-meaning word is
   never dismissed as a mere modifier (`pragmatic` in "pragmatic adoption",
   `risk` in `tokenRisk`).
7. **No stronger gloss than the definition.** A scientific, mathematical or
   logical gloss states the defining condition and nothing more: no extra
   law, sufficient condition or side property (entropy does not decrease in
   an *isolated* system, not a closed one; a sharp bound cannot be
   improved, but need not be attained; a Lean `Decidable` instance may be
   noncomputable). An everyday word is glossed by its own meaning, not a
   stronger neighbour (*invisible* is not *imperceptible*).
8. **Positions keep their open premises open.** A gloss of a position or
   school (*intuitionism*, *positivist*) must not assert a thesis that the
   corpus records as a separate or open premise about that position. Search
   statements and claims naming the position before writing the gloss;
   when its characterization is itself contested there, withdraw.
9. **Read enough to fix the sense.** When a short context does not show
   which sense a use takes, open the record (`column` in "the one-sided case
   of a column" is Aristotle's pillar, not a table column). A load-bearing
   logical commitment with formal uses (*bivalence*) stays on the
   technical path even when an everyday gloss looks accurate.
10. **Whole Lean paths and hidden technical senses.** Check 6 splits every
    component of a Lean declaration path, namespaces included, not only the
    last name (`JustificationIntrospection`, `DeonticFutureBoundary`,
    `Fission1397`). The person-name, title and count exceptions still apply
    (`Fitch`, `Theaetetus`). For every everyday word, also look for a
    mathematical use or a second school sense among its uses. Examples are
    a *sharp* bound, a *divergent* series and metaphysical as well as
    epistemic *foundationalism*. The gloss covers that use, or the entry is
    withdrawn.

## Ratchet

`corpus/lexicon-allowlist.json` is generated. It grandfathers whole fields.
Each line maps a legacy prose field (`kind/id/field`) to the `fnv1a64` hash of
its text when it was allowlisted. It lists no words (#1652 L1b).

- **An unchanged field is legacy backlog.** While the text hash matches, every
  current finding in the field counts as backlog, never as new. Findings are
  untraced words and unlinked senses, whatever the current lexicon makes of
  them, so the lexicon can grow without creating new violations in old prose.
  For example:
  - a newly traced part of a hyphenated compound (`negation-closure` → `closure`)
    can expose a multi-sense part;
  - a new multi-sense technical entry (*concrete*, *cause*) can turn ordinary
    old uses into unlinked senses.

  `truth check` reports the backlog as one `warning: lexicon: …` summary line,
  with the counts computed live.
- **A new field, or a changed field whose hash no longer matches, must be fully
  traced.** Each finding is reported per field with its count and words. In
  `truth check` these are `warning: lexicon: …` lines unless `strict_scope` is
  `all`. The pull-request gate fails them when the field is new or changed
  since the base (below).
- **The allowlist may only shrink, field by field.** CI runs
  `truth lexicon ratchet --base HEAD^1` on pull requests. It fails when a field
  is added or listed again with a different hash. Fields only disappear:
  - when they are fully traced and `truth lexicon allowlist --write` removes
    them;
  - when their text changes. A changed field is never re-listed.

  This mirrors the sense-index allowlist (#1233).
- **Regenerate with `truth lexicon allowlist --write`.** When the file exists,
  regeneration keeps only listed fields with an unchanged hash that still have a
  finding. It seeds the file only when it is absent. Stale entries are harmless,
  and `truth check` counts them as removable. After a merge conflict in the
  file, take either side and rerun the generator. The ratchet reads the older
  schema-1 file (with word lists) for its hashes.
- **Live worklists.** Coverage numbers and the `untraced` worklist are
  computed from the current scan, not from the allowlist.

## Enforcement: strict on changed prose

The owner's decision on #1652 is "warn now, strict later". The switch is
`corpus/lexicon-config.json`:

```json
{"schema_version": 1, "strict": true, "strict_token_coverage": 0.95, "strict_scope": "changed", "note": "…"}
```

Token coverage passed the 95% threshold (96.3% on 2026-12-09), so `strict`
is set. It is scoped to the prose a pull request writes, because the rest
is not yet traced: besides the allowlisted backlog, thousands of fields
outside the allowlist (written after it was seeded) still have findings,
and the ratchet forbids allowlisting them. A strict `truth check` over the
whole corpus would therefore fail on `main`.

- **`strict_scope: "changed"` (the current setting).** The pull-request gate
  `truth lexicon check --base <BASE>` fails when a scanned prose field is new
  since the base or its text changed, and it has an untraced word or an
  unlinked multi-sense term. It lists each such field with its words.
  - A field whose text the base already had is not judged, whatever its
    findings. A lexicon or link change can add findings to unchanged prose;
    those stay backlog.
  - A field the allowlist grandfathers (a revert to its legacy text) is not
    judged either.
  - `truth check` keeps reporting the findings outside the allowlist as
    warnings; it cannot tell which of them a branch wrote.
  - CI runs the gate on every pull request against `HEAD^1`, the base of
    the merge commit. `scripts/preflight.sh` runs it against the merge base
    with `origin/main`.
- **`strict_scope: "all"` (the default when the key is absent).** Every
  finding outside the allowlist is a `truth check` error. This is the
  global flip. It becomes feasible once the fields outside the allowlist are
  traced.
- **`strict: false`.** Every finding is a warning, and the gate passes with
  its list printed as warnings.
- **Enforced in every mode.**
  - Schema and config validation errors.
  - The allowlist ratchet: the allowlist may never grow.

To pass the gate, trace every word of the new or changed prose. Add
lexicon entries or forms under the rules above, or rephrase with traced
words. Link the sense of every multi-sense technical word (rule 2), on the
record itself or through a parent that links it; the gate lists each use
that passes only through a parent for review. Replace an unknown sense tag
with a registered label. The gate does not lower the entry rules: a word
that has no honest entry yet is better rephrased than glossed.

`truth lexicon coverage` prints the token coverage against the threshold.
The `truth check` summary states the mode.

### No new debt; scout's rule (owner direction, 2026-12-09)

The gate above is the "no new debt" half: new or changed prose passes in
full, the allowlist only shrinks, and no finding is silenced by an
allowlist entry, a sense link that does not match the use, or a weakened
config ([AGENTS.md](../AGENTS.md#no-new-debt-scouts-rule-owner-direction-2026-12-09)).
The other half refines the backlog bit by bit:

- **The scout report.** For every record with a scanned prose field new,
  changed or removed since the base, `truth lexicon check --base` lists the
  findings left in that record's **unchanged** prose fields, allowlisted or
  not, as `scout: lexicon:` lines, then one `scout (advisory; …)` summary
  line with the counts. For example:

  ```text
  scout: lexicon: corpus/claims/<uuid>.json: attribution: 2 untraced words: 'murky', 'wording' (add lexicon entries or forms; docs/lexicon.md)
  scout (advisory; AGENTS.md scout's rule): 2 records with prose new or changed since BASE; 1 still has findings in unchanged prose fields (1 field, 2 untraced words, 0 unlinked multi-sense words): fix those whose sense is clear; name the rest in the PR body (docs/lexicon.md)
  ```

  A record whose only change is outside the scanned prose (a link field, a
  label) is not listed. The report never changes the exit code; the JSON
  output carries it as `scout` (`records`, `records_with_findings`, `fields`,
  `untraced`, `unlinked`, `lines`). `scripts/preflight.sh` repeats the lines
  at its end.
- **What to do.** Fix each listed finding whose right sense is clear: add
  or extend a lexicon entry, rephrase with traced words, or link the sense
  the prose uses on the record itself (rule 2). Where the sense is not
  clear, leave the field and name it in the PR body; never guess a link.
  Fixing a field changes its text, so the gate then judges it in full, and
  `truth lexicon allowlist --write` drops it from the allowlist.
- **Exempt:** purely mechanical edits (generated-file regeneration, bulk
  link backfills, renames).
- **No gate-passing that hides meaning.** Two rewrites pass the gate while
  losing what rule 2 protects; both are forbidden:
  - *Adding a sense to a shared entry.* Rule 2 accepts any linked sense of
    the entry, so a sense added to `cause` makes every record that links it
    (for any word) pass for *cause*, whatever its prose means. In the #2399
    challenge one bundled definition (existence and causal dependence)
    added to `cause` and `causal` cleared 395 findings in 316 unrelated
    fields. Link the sense the prose uses on the record itself, or name the
    formal relation (a code span such as `` `Causes` ``).
  - *An ordinary synonym the entry excludes.* A word that traces only to an
    ordinary entry whose `technical_separation` excludes the use (*existing*
    for "exists at a world", #2423 challenge) hides the technical word.
    Restore the technical word and link its sense.

  Gate-passing rewrites made after an independent semantic challenge get
  their own short delta review.
- **Entry sense changes are counted.** For every lexicon entry whose sense
  list (its definitions, disambiguations and their sense definitions)
  differs from the base entry with the same id, `truth lexicon check --base`
  rescans the fields that use the word with the base entry's senses and
  prints one `review: lexicon:` line: the senses added and removed, how
  many fields' unlinked-sense findings for the word the change alone clears
  (how many of them unchanged since the base) and adds, and up to five
  example fields. JSON: `sense_changes`. Copy each such line into the PR
  body.
  - The gate **fails** (while `strict` is set) when the change clears
    findings in more than 20 unchanged fields (`SENSE_REVIEW_THRESHOLD`)
    and the entry's `note` does not contain the exact marker the error line
    prints, `sense review: N unchanged fields`. Write it only after reading
    those uses (`truth lexicon show WORD`) and judging that each means an
    added sense; otherwise link senses on the records instead. A merge that
    changes N makes the gate print the new count; update the note.
  - The derived-word rule (an inflection or noun lists its base word's
    senses) is a legitimate widening; it is counted and reviewed the same
    way.
- **New entries and forms are counted.** A new entry or an added form
  re-traces old prose just as silently (#2421 challenge: a new `timeless`
  entry with ETERNAL_1 traced 61 legacy fields that mean *tenseless*; a new
  ordinary `impersonal` traced 91 fields and settled an open question in
  its gloss; the form `live` added to *life* traced 162 fields of the
  adjective). For every entry new since the base (by id), every entry whose
  lemma changed, and every form added to an existing entry, the gate counts
  the fields in which a word newly traces to the entry: for a new entry or
  lemma, every field that uses it; for added forms, every field with a word
  the head resolves to the entry and the head without those forms does not.
  It prints one `review: lexicon:` line with the count (how many unchanged
  since the base) and up to five example fields with the word (JSON
  `trace_changes`), and fails above the same threshold, with the same
  `sense review: N unchanged fields` marker in the entry's `note`. Read
  the uses before recording the count; narrow the entry or drop the form
  where some uses mean something else. A backfill batch records the marker
  per entry.
- **Deliberate cleanup** takes records on root paths first
  (`truth frontier --reaching-root`) and the most frequent multi-sense
  terms first (`truth lexicon untraced`, `truth lexicon show WORD`). Never
  bulk-link a sense without judging each use.
- **Advisory for now.** The scout report is reported, not blocking; the
  owner may make it blocking later.

## Formal status (L3)

A technical entry points at `DEF-…` records, and Lean settles what it can of
their meaning: see [formal status of
definitions](corpus-model.md#formal-status-of-definitions). The lexicon shows
that boundary; it does not compute it.

- **`lexicon show WORD`** prints, under each definition and each
  disambiguation sense, the trace word → sense → definition → Lean
  declaration with its computed status, constant kind and reason, its
  one-step unfolding (`unfolds to`, `uses`), and, where Lean does not settle
  the meaning, the prose: the `formal_gap` block, or the `definition` text
  with the reason it is the fallback (no Lean declaration, status not
  computed, or a backlog record without `formal_gap`). `--json` adds a
  `formal` object to every definition and sense.
- **`lexicon coverage`** splits technical tokens by what settles their
  meaning: a Lean definition; a Lean primitive or constraint with
  `formal_gap` prose; one without prose (the backlog); a definition without
  a Lean declaration; a technical entry without a definition; a status not
  computed. A token counts in the weakest status over the definitions its
  entries reach (an entry's definitions and its disambiguations' senses, or
  a sense tag's senses), because the scan does not know which sense a use
  takes. Ordinary, function and name tokens are prose only. The JSON key is
  `formal_status`.

## Commands

```bash
target/release/truth lexicon show WORD [--limit N]     # entries, senses, uses
target/release/truth lexicon untraced [--limit N]      # worklist by frequency (L2)
target/release/truth lexicon coverage [--limit N]      # token/type coverage
target/release/truth lexicon check                     # the lexicon part of check
target/release/truth lexicon check --base REV          # the PR gate on changed prose, scout report
target/release/truth lexicon bootstrap [--write]       # generated entries
target/release/truth lexicon allowlist [--write]       # shrink-only regeneration
target/release/truth lexicon ratchet --base REV        # CI shrink check
```

`--json` gives machine-readable output.

**Bootstrap.** `bootstrap` is in Rust, not Python, so that it normalizes lemmas
with the same code the check uses. It creates two kinds of entry:

- **Function entries** come from the reviewed closed-class list
  `truth/src/lexicon/function_words.txt`. Edit the list, not the generated
  records.
- **Technical entries** come from short definition and disambiguation terms:
  - parentheticals are dropped and the term is lowercased;
  - a term of at most three words, each of two or more letters, qualifies;
  - definitions are grouped by that lemma;
  - the entry links the disambiguations that name the term, or whose senses
    all fall in the group.

It keeps ids and hand-added fields and only adds links. It never deletes an
entry and never writes an ordinary gloss: ordinary glosses are slice L2,
authored in frequency order from `untraced`.

The lexicon check runs in `truth check`.
