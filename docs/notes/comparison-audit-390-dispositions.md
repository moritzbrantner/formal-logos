# Comparison audit #390: dispositions of the unresolved findings (#1558)

Triage of every finding of audit C
[#390](https://github.com/moritzbrantner/truth-core/issues/390) (comparison, causality,
modal, Hume, Russell, hiddenness, teleonomy) that the audit did not mark fixed, against
`main` at 8b9d86100 (2026-11-28) and the branch `consistency/comparison-audit-1558`.
Finding IDs are the audit's legacy names. "Fixed" means the defect the audit names is
gone from the current record; "partly fixed" means some of it is. The audit's
successful results and its section 6 connections are delivered evidence and are not
rerun. Owners: #1214 (transcription classifier), #1114 and #1233 (definition use, sense
coverage, labels), #338 (infinity and supertasks, Mathlib), Lane B (resurrection; its
research phase is deferred by the 2026-11-17 focus on God's existence). Items without
another owner stay with #1558. Frozen Challenges are not edited (invariant 12): Lean
defects in legacy statements are served by sense-specific or typed sibling statements
and new results.

The attempt record for this triage is the `corpus/attempts/` entry "Comparison audit
#390 dispositions, sense-split moral error and typed Hume cause (#1558)".

## The four settled owner choices (owner decision of 2026-10-26 on #390)

| # | Choice | State | Evidence and change |
|---|---|---|---|
| N1 | Split robust and minimal `TruthApt`; one question per moral-error row | fixed by sense-split revision (legacy frozen) | `TruthCore.Comparison.MoralError.Sig` already had both predicates (`TruthApt`, `RobustlyTruthApt`); what was missing was one question per row and one reading of the aptitude tag. **Reading made consistent:** TRUTH_APT_1 (DEF-TRUTH-VALUE, O'Connor's "the kind of sentence that can be true or false") is neutral aptitude, as its sourced definition states; DISAMB-TRUTH-APT's resolution and DEF-TRUTH-ROBUST's O'Connor sentence no longer identify it with robust aptness. Robust aptness (`RobustlyTruthApt`, DEF-TRUTH-ROBUST) reaches aptitude only through the new open, unattributed bridge aa8fb5ca (`RobustAptnessIsAptitude`: every robustly truth-apt sentence can be true or false). **New constants** in `TruthCore.Metaethics.ErrorSenses`: `NoRobustMoralError`, `NoRobustGenuineMoralContradiction`, `SomeMinimalMoralError`, the bridge, and the control proposition. **New results** (spec `specs/comparison-audit-1558-moral-error.toml`), so that each robust row has one statement and every column cites it: robust error fb612068 from quasi-realism (59b36e65) and from O'Connor's denial of truth value plus the bridge (32c8cef3); robust contradiction 0e3d0129 likewise (8cd8ef5c, 830d2140). The quasi-realist premise is its own TRUE bridge in the premise-internal form (documented in `docs/corpus-model.md`, #1376 rule). The O'Connor bridge passes from TRUE_4 robust aptness to TRUTH_APT_1 aptitude in the direction used (contrapositively); the records file those senses under different terms, so no per-term `sense_bridges` entry can be declared and the bridge is an ordinary listed premise; non-triviality: an omission control (emotivism holds, the bridge fails, a robust error occurs) is checked by Comparator. Re-presentation probe (#2190) for 59b36e65: acceptance and truth are fixed by the world, and at fixed values the conclusion is strictly weaker than the premise, so it does not restate its conclusion. **Minimal row:** premise-free control result e460d7de (its statement names the TRUTH_APT_3 parameter tags that carry the minimal sense) (`RobustExclusionMissesMinimalError`, `sense_mixing_control`, `tests` fb612068) shows robust and minimal error come apart; it is the cited V for quasi-realism's 3M. **O'Connor's reading fork** encoded as strong and weak sibling statements (open analyst readings, attribution deferred), joined by a `strengthens` relation backed by result 898cc0e8: the any-sense reading a9e69bda (no moral sentence robustly or minimally truth-apt) and the robust-only reading d57dc81e (no moral sentence robustly truth-apt). d57dc81e follows from his denial with the bridge aa8fb5ca (result 8e7467e4), so row 6 (robust truth) is V through the named bridge on both readings (was S, which read his aptitude denial as a robust answer). a9e69bda needs the further open bridge 67aca4f7 (a minimally truth-apt sentence can be true or false; result aac4ada3, a within-term TRUTH_APT_1/TRUTH_APT_3 sense bridge with an omission control); since no claim chooses the reading, 3M and 4M stay U and cite both siblings (Codex review of PR #2219). Parameter-level sense tags (#1784) added where the declaration's text fixes the sense: TRUE_4 on the robust binders of `QuasiRealistMinimalTruthAptReading`, `NoRobustMoralError`, `NoRobustGenuineMoralContradiction`, `RobustAptnessIsAptitude`; TRUTH_APT_3 on the minimal binders of `QuasiRealistMinimalTruthAptReading` and `SomeMinimalMoralError`; TRUTH_APT_1 on the aptitude binders of `RobustAptnessIsAptitude` and `MoralStatementsLackTruthValueReading`. The Catholic 3R/3M cells are U by the same rule that routes O'Connor through the bridge: affirming aptitude entails neither robust nor minimal aptness. DISAMB-TRUTH-APT is linked from the four emotivism arguments. Remaining: QUASI-REALISM-ADMITS-MORAL-ERROR keeps its allowlisted TRUTH_APT_1/TRUTH_APT_3 mixing (a revised consistency result cannot list its quasi-realist commitment as the TRUE bridge, since commitments are not premises); the control result replaces it as the cited witness. |
| N2 | Count O'Connor's and the Catholic evil-premise cells by the same, stricter rule | fixed | One rule, stated above the map: V and C count only what follows from the theory's own bundle. O'Connor's cell C to U (POE-EXTERNAL-PREMISE-VS-EMOTIVISM needs his 2016 commitment STMT-MAN-MADE-EVIL-PREMISE-SAYS-SOMETHING-BAD, not a conjunct of `OConnorEmotivism`; cited, not counted); Catholic stays U (POE-CATHOLIC-ENTAILS-EVIL-PREMISE uses two readings outside `CatholicNaturalLaw`). The map also records that the two results concern different sentences (moral-evil premise; general premise "there is evil"). `docs/naturalistic-moral-realism.md` already used the bundle-only rule. |
| N3 | Unsourced S cells to U until a sourced claim exists | fixed | Rule stated in both maps: S only when a recorded claim's own statement gives the answer; analyst inferences are U, each with its re-upgrade condition. (a) Railton Q-MORAL-DISAGREEMENT S to U. (b) Catholic Q-MIND-INDEPENDENCE S to U. (c) Catholic Q-ROBUST-TRUTH S to U in both maps. (d) Railton Q-MORAL-EPISTEMOLOGY stays S on the claimed pp.193–195 (RAILTON-193-FALLIBLE-LEARNING); the unclaimed pp.179–182 and p.171 citations are withdrawn. (e) Q-MORAL-LANGUAGE-VALIDITY, one rule for both maps: S where a claim states the account's semantics (Railton and Boyd descriptive truth; quasi-realism's compositional content, claim SEP-MORAL-COGNITIVISM-2-5-GIBBARD-CONTENT-INVARIANT, with constant meaning, STMT-EXPRESSIVIST-MORAL-MEANING-INVARIANT, §2.4, U to S), U for Catholic natural law, whose only claim is truth-aptness (naturalistic map S to U). Same rule applied beyond the named cells: quasi-realism and Catholic Q-MORAL-DISAGREEMENT in the minimal sense (was S, inferred from truth-aptness) to U; Catholic Q-MORAL-DISAGREEMENT in the naturalistic map S to U. New counts: Metaethics map O'Connor 3/1/6/0 (row 6 now V through the bridge, see N1), Stevenson 0/1/9/0, quasi-realism 4/2/4/0, Catholic 0/3/7/0 (ten rows); naturalistic map Railton 1/7/2/0, Boyd 1/8/1/0, Catholic 1/4/5/0. Counts are not scores. |
| N4 | Give Hume's cause a typed carrier | fixed by typed carrier (legacy frozen) | New `TruthCore.Modern.Hume.CauseCarrier` over the shared `CausalityFrame` (#1784): relata and their history from the frame; Hume's primitives `contiguous`, `resembles`, `determines`; priority defined by onset (`Precedes`); `PhilosophicalCause` (priority, contiguity, constant conjunction) and `NaturalCause` (priority, contiguity, felt determination), which imply the existing VII.29 readings `RegularCause` and `MentalCause` (reuse lemmas). Contiguity is an analyst component, attribution deferred (no witness read; Treatise I.3.2/I.3.14 named for navigation only). New definitions 3c4983de, b8ac5bac, b2aec427. New premise-free result d48d0678 (spec `specs/hume-cause-carrier.toml`): on any temporal history a beginning fixes neither a CAUSE_OF_BEING_1 originating cause nor a Hume cause, and when something begins earlier the same history admits a cause in all three senses. It holds by the frame's design (being-giving is a primitive independent of presence): a model-theoretic analogue of Hume's separability claim, not a reconstruction of his conceivability argument, and the second carrier's cause need not be concrete; a `tests` relation places it at the root-path premise b90c4dd1 (beginnings have a concrete originating cause), which had no recorded objection or diagnostic; it shows the premise is not settled by the history, not that it is false. Comparator also checks `typedCauseNeverMutual`: Hume's asymmetry maxim (I.3.6 §7) holds of both typed relations on a linear order of moments, from priority alone; a fact about the carrier, not a proof of STMT-HUME-NO-MUTUAL-CAUSE for Hume's uninterpreted relation. The legacy I.3.3 interface (NarrowWithholding) and its frozen Challenges are unchanged; DEF-HUME-TEST-PRODUCTIVE-CAUSE and DEF-HUME-TEST-BEGINNING now point to the carrier. |

## Section 1: overclaims and gaps between Lean and prose

| # | Finding | State | Owner | Evidence |
|---|---|---|---|---|
| 1 | SCOTT-GOD-LIKE-NECESSARILY-EXISTS `premisesJointlySatisfiable` "one world" | fixed in records; frozen doc remains | none (frozen) | SCOTT-PREMISES-SATISFIABLE-WITH-WORLD carries `Nonempty World`; the frozen Challenge doc of `Results/Isabelle/GoedelGod/GodLikeNecessarilyExists` still says "with one world" (line 25). Not editable (invariant 12); the revised result is the record. |
| 2 | SUPERTASK-UNIT-COST-UNBOUNDED: general real cost `c > 0` | still open (option) | #338 | Wording narrowed by the audit; no Mathlib statement for every real `c > 0` exists in `Causality/Supertasks.lean` or `MathlibBridges.lean`. |
| 3 | STMT-TELEONOMY-BIOLOGICAL-NONLIVING-SCOPE: conjuncts share no parameter, "nonliving" not encoded | still present | #1558 | `BiologicalToNonlivingFails` is still a conjunction over `selectionExample` and separate `isBody` predicates. Shared-parameter re-formalization. |
| 4 | MoralError `Sig.TruthApt` carries three aptness senses | fixed | #1558 | N1. |
| 5 | Q-EVIL-PREMISE row: two sentences, two rules | fixed | #1558 | N2. |
| 6 | S cells without sourced claims (a)–(e) | fixed | #1558 | N3. |
| 7 | STMT-HUME-INDUCTION-TESTS, -CONCEIVABILITY-TESTS, -CONCEPTION-MODES: conjuncts share no parameter | still present | #1558 | `Induction.Checks` still has `NoDemonstration False ∧ ¬ EveryNextAllowed …`; `SelfApplication` still pairs `NarrowWithholding (fun _ : Unit => False) ()` with an unrelated `StrongBridge`; the conceivability paraphrase still says "narrow withholding can coexist with a bridge". The typed carrier (N4) supplies typed beginnings for a shared-parameter rewrite; not done. |
| 8 | STMT-FINITE-GRIM-REAPER-SCHEDULE-CONSISTENT frozen doc | fixed in records; frozen doc remains | none (frozen) | Paraphrase now separates the forced assignment from the type; the frozen Challenge doc still describes the witness ("the one with the first deadline acts"). |
| 9 | STMT-HIDDENNESS-NONTHEISTIC-DEVELOPMENT-CONSISTENT; STMT-HUME-REGULARITY-MODELS: witness properties as type content | partly fixed | #1558 | Regularity models: paraphrase now says each fragment is satisfiable separately, not one shared world, but still describes witnesses ("in a fork", "forward chain"); hiddenness: "varies with time" is still prose, the type has time-indexed `HasConcept` but no variation conjunct. |
| 10 | `docs/notes/hume-self-application.md` dead-end transitivity; `docs/russell-existence.md` "same number" | still present | #1558 | `ScopeCountermodels` has no `Transitive oneStep` conjunct; `CardinalityBoundary` states `count singleA = 1` but singleB's count only in `#guard`. |
| 11 | `BestSystemTest` reflexive conjunct; `BeliefWithoutAcceptancePossible` trivially satisfiable | still present | #1558 | `BestSystemReading selectedTheorem selectedTheorem` unchanged; `BeliefWithoutAcceptancePossible` unchanged. |
| 12 | `InfiniteLocalTransmissionModel`: transmission not over `causesAsCaused` | still present (note only) | #1558 | No note added. |
| 13 | `docs/modal-*`, STMT-MODAL-S5-COUNTERMODELS: extra frame conditions; non-S5 `deadEnd` | partly fixed | #1558 | `Countermodels` now states `¬ S5Frame deadEnd.frame` and the paraphrase calls it a nonreflexive sink; the P3 frame-condition wording was not rechecked. |

All other section 1 rows were fixed by #392 and remain fixed on current records (spot-checked:
Kant local causality, supertask endpoint, oscillation, power-existence scope, GoedelGod
doc, no-dead-end, Catholic natural-law consistency, POE meanings, `CommittedAt`, Russell
cardinality prose, hiddenness, QuasiRealism header, pilot opinions, regress doc).

## Section 2: transcriptions and opaque atoms

| # | Finding | State | Owner | Evidence |
|---|---|---|---|---|
| 14 | Labels disagree with tooling (HUME-INDUCTION-SELF-APPLICATION, -PRACTICE, -SELECTIVITY, HIDDENNESS-GAP-HAS-DEVELOPMENTAL-ACCOUNT, RESURRECTION-ANSWER-MAPS-CORRECT) | fixed (tooling) | #1214 | Each result now declares `transcription` (`instantiation` or `assembly`), which frontier and orphans read (#411). Whether the three Hume critiques are short derivations rather than transcriptions is a classifier question for #1214. |
| 15 | HIDDENNESS-GAP-HAS-REASON unlabelled | fixed | #1214 | Declares `transcription: instantiation`, description names the shared shape. |
| 16 | Typed re-formalization candidates | partly fixed | see evidence | `Conceivability.NarrowWithholding`: a typed carrier for cause and beginning exists (N4), the legacy reading is unchanged (#1558). `Induction.NoDemonstration`, `UnprovedExtension`, `AgentPhilosopher`: still bare `Prop` (#1558). Resurrection `godCausesWorld`, `authorityVindicated`: still unconstrained fields (Lane B, deferred); the "15/15 entailed" figure is gone from `docs/resurrection-pilot.md`. Vitalism `SubstantialUnity`, `SoulAsForm`: still opaque `Phase → Prop` fields; #336 is closed without typing them (#1558). |
| 17 | INTUITIONIST-THEORY-CONSISTENT: undecided proposition is `True`; closed conjunct | still present | #1558 | Argument meaning has no such note. |

## Section 3: theory bundles and answer maps

| # | Finding | State | Owner | Evidence |
|---|---|---|---|---|
| 18 | Quasi-realism "V: minimal error (model)" vs "V, possibility" | fixed | #1558 | The Metaethics map now uses "V, possibility" for consistency results, as the naturalistic map does. |
| 19 | Catholic Q-MORAL-GROUNDING answers with ontological good | fixed | #1558 | Cell now carries the DISAMB-GOOD-PRACTICAL-AND-ONTOLOGICAL caveat, as the naturalistic map does. |

## Section 4: definitions and disambiguations

| # | Finding | State | Owner | Evidence |
|---|---|---|---|---|
| 20 | Hume "cause" (I.3.3) has no typed carrier | fixed | #1558 | N4. |
| 21 | Wrong `lean_declaration`: DEF-HUME-TEST-METAPHYSICAL-POSSIBILITY (StrongBridge), DEF-HUME-TEST-FRAME (ComponentLaw) | fixed | #1558 | Now `TruthCore.Isabelle.AFP.GoedelGod.Dia` and `TruthCore.Modal.Frame`; the CONCEIVABILITY_POSSIBILITY_DEMONSTRABILITY_4 sense declaration likewise moved to `Dia`. Remaining for #1233: senses _3 and _6 of that disambiguation share `NarrowWithholding`. |
| 22 | "Modal collapse" in two senses; no DEF for `GoedelGod.ModalCollapse` | partly fixed | #1233 | DISAMB-MODAL-S5-COMPONENT-GLOBAL separates component collapse from global identity; no definition names `GoedelGod.ModalCollapse`, and the fixture's root-relative `MC` (DEF-MODAL-FIXTURE-MC) is not disambiguated against it. |
| 23 | STMT-MODEL-HAS-NO-WORLD should link DEF-MODAL-FIXTURE-FRAME | still present | #1114 | Links only DEF-HOML-ACTUALIST-NECESSITY. |
| 24 | DISAMB-NECESSARY omits DEF-KANT-MODAL-NECESSITY | fixed | #1233 | Now among its 15 sense definitions. |
| 25 | Emotivism arguments do not link DISAMB-TRUTH-APT | fixed | #1558 | N1. |
| 26 | Hume induction arguments copy one 14-item `definition_ids` list | still present | #1114 | HUME-INDUCTION-SELF-APPLICATION, -PRACTICE, -SELECTIVITY each still list 14. |
| 27 | STMT-NO-INFINITE-PER-SE-EFFICIENT-CAUSE-SERIES should link DISAMB-NO-INFINITE-REGRESS-READING | still present | #1114 (Lane A file) | Links DISAMB-CAUSAL-SERIES only. |
| 28a | (found in this triage) DEF-MORAL-ERROR named `SomeMoralError`, which `NoMoralError` and the robust questions do not reach | fixed | #1558 | Now names `TruthCore.Metaethics.Errs`, the error relation every moral-error question unfolds to (type-lint `definition_not_in_type`). |
| 28 | Statements carrying provenance: STMT-NATURALIST-APPRAISER-INDEPENDENCE, STMT-BOYD-NATURAL-SEMANTIC-REPLY, STMT-BOYD-MORAL-ERROR-PROGRESS | still present | #1233 | Labels still read "The naturalist realists take…", "Boyd treats…", "Boyd permits…". |

## Section 5: reuse and Mathlib

| # | Finding | State | Owner | Evidence |
|---|---|---|---|---|
| 29 | Bridge lemmas `Modal/MathlibBridge.lean` (Std.Refl, IsTrans, Equivalence) | still present | #1558 | No such module. |
| 30 | Duplications: modal collapse three times, `branching` twice, re-proved S4/B/T laws, `GoedelGod.Box/Dia` vs `Holds`, finite underdetermination twice, `QuasiRealistRobustTruthAnswerDeviates` vs `Matches`, two `GodExists` without relation, Russell `ExistsPred ∧ AtMostOne` vs `ExistsUnique` | still present | #1558 | `GoedelGod.ModalCollapse`, `Conceivability.Collapse`, `ResearchFixture.MC`; `Conceivability.branching`, `ResearchFinite.branching`; no `ExistsUnique` in `Modern/Russell`. |
| 31 | `SupertaskMoment` ≅ `WithTop ℕ`; `UnitCostSeriesUnbounded ↔ Tendsto` | partly fixed | #338 | The `Supertasks.lean` doc states the `WithTop ℕ` shape (reason for the hand-rolled type); no isomorphism or `Tendsto` bridge. |

## Section 6: open candidate connections

| # | Candidate | State | Owner |
|---|---|---|---|
| 32 | Converse grounding lemma (`Acc` plus one-directional transmission gives `FinitelyGroundedPower`) | open | #1558 |
| 33 | Catholic (and Railton, Boyd) Q-MORAL-DISAGREEMENT by the one step from truth-aptness | open; now also the re-upgrade test for the cells downgraded in N3 | #1558 |
| 34 | Platonic bundles nested: one model for all four | open | #1558 |
| 35 | Scott NE at w equivalent to full collapse at w, from SCOTT-NE-WORLD-ISOLATION and MODAL-K-LAWS | not rechecked | #1558 |
| 36 | STMT-RUSSELL-DESCRIPTION-UNIQUE as the forward direction of STMT-RUSSELL-EXISTENCE-DESCRIPTION | still no relation | #1558 (needs a `formalizes`/`equivalent` predicate) |
| 37 | `attacks` from STMT-HIDDENNESS-NO-GOD to STMT-GOD-EXISTS | still none (only a `qualifies`) | #1558 |
| 38 | Kant necessity and tertia via necessity | closed by the audit (senses differ; no relation warranted) | none |
| 39 | A ∀◇→◇∀ modal statement for `FinitePrefixesFitSeparatelyNotUniformly` | open | #1558 |

## Counts

Named owner choices: 4 implemented (two by sense-split or typed revision with the
legacy frozen). The other 40 rows (rows 1–39 and 28a; several group more than one
record): fixed 14 (4–6, 20 and 25 restate N1–N4; 1 and 8 leave a frozen doc comment),
partly fixed 5, still present or open 19, closed by the audit 1, not rechecked 1.
Owners, one per row: #1558 27 (row 16 counted here; its resurrection part is Lane B),
#1114 3, #1233 3, #1214 2, #338 2, none (frozen docs or closed) 3.

## Next discriminating tests

- **Catholic error and robust truth (N1/N3).** A sourced claim that q.94 a.4's
  "veritas vel rectitudo practica" is more than minimal truth would re-upgrade Catholic
  rows 3R, 4R and 6 at once; a sourced minimal reading would re-upgrade 3M and 4M.
- **O'Connor minimal rows (N1).** A claim fixing whether "no truth value at all" is
  meant in any sense, with the parallel bridge that a minimally truth-apt sentence can
  be true or false, would answer 3M and 4M.
- **Minimal disagreement (N3).** The one-step derivation from minimal truth-aptness to
  genuine contradiction over the minimal predicate (quasi-realism), and from a
  sourced minimal-aptness bridge (Catholic), would re-upgrade rows 4M.
- **Hume (N4, item 7).** Restate the I.3.3 tests over the typed carrier with a shared
  history, so that conceivability, withholding and the beginnings premise b90c4dd1 are
  about the same beginnings.
- **Problem-of-evil connection.** The new moral-error statements carry a plan to
  STMT-GOD-EXISTS through the external problem of evil; it is blocked until a verified
  problem-of-evil argument to the negation of STMT-GOD-EXISTS states which truth sense
  its evil premise needs.
