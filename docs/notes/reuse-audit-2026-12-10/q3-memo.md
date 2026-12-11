# Q3 memo: can an impersonal, noncognitive foundation favour one contingent outcome "because it is good"? (bridge to GOD_4 HAS_WILL_1)

Baseline: `main` at `64012e770` (a fresh blind-test clone, `bt-3`).
CLI: `target/release/truth` (prebuilt), run from the checkout.
Phase: orientation and planning only. Nothing has been edited, built or committed.

## 0. Short answer

The repository has already investigated this question at length (#1897, #1926 phase 3, #1941, #1953–#1963, #2144, #2145, #2203). The typed state is as follows:

- **Favouring without cognition is coherent as typed.** On the `GoodFavouring` carrier, impersonal profiles favour one outcome over another. They meet "because of goodness" in two of the three typed readings: BECAUSE_OF_GOODNESS_1 (end-content dependence) and _2 (dependence on goodness with the end held fixed). Only BECAUSE_OF_GOODNESS_3, where an apprehended plan governs the giving, needs apprehension, and it needs it by definition.
- **The personal/impersonal line sits at one direct assumption.** It is the cognition criterion `3b40009e` together with the containment-recognition bridge `d1fb6414`: value-responsiveness to non-present candidates counts as apprehension. After five angles that did not discriminate, that assumption stands at parity with the axiarchic / imitability-exemplar rival A4. Vertical work there is paused under the three-angles rule.
- **At the will step itself, nothing structural separates will from impersonal chance except the primitive `Rational`** (will-versus-chance law 5). Θ.5 / DNP_inv is exactly the denial of CHANCE_3 (law 11). Every discriminating path found runs through intellect at the source (law 13).
- **"This world rather than another because it is good" fails symmetrically for tied or undominated outcomes.** It fails for personal and impersonal favouring alike (§65 law 4, §59 law 6, the #742 core). Will adds governance by an apprehended good, not contrastive selection.

Two directly relevant items remain open and unbuilt:

- **(i)** a will-recognition bridge with BECAUSE_OF_GOODNESS_3 explicit, from the favouring route to `66aecdd7`;
- **(ii)** the modal profile of favouring: can a noncognitive source hold a favouring of other things non-necessarily, and what then separates it from chance?

## 1. Prior work

How it was found (all commands run from the checkout):

- **H1:** `grep -rl "GOD_4" corpus`, then `cat corpus/statements/god-has-will.json`, then `truth context 66aecdd7-…`. This listed the 7 concluding arguments.
- **H2:** a Python dump of `corpus/arguments/<id>.json` and premise statements: labels, paraphrases and Lean declarations.
- **H3:** `grep -rln "WillVersusChance" docs corpus/attempts`, which found `docs/notes/will-versus-chance.md`, `optimal-creation-choice.md`, `divine-love-goodness-bridge.md`, `simplicity-collapse-555.md` and `psr-self-application-756.md`.
- **H4:** headings via `grep -n "^#"`, then reading the relevant sections.
- **H5:** `grep -rIl -i "content.generality"`, `grep -rIl -i axiarch`, `grep -rIl "BECAUSE_OF_GOODNESS_3\|BecauseOfGoodness"`, `grep "will-recognition"` and `grep "non-necessarily"`.
- **H6:** `truth novelty "impersonal noncognitive foundation favours producing one contingent outcome over another because it is good without will"`. Classification: partially-recorded (10/13). Top note hits were optimal-creation-choice §69 and §67.
- **H7:** `gh issue list --search "will impersonal OR axiarchic OR …"` and `gh issue view 2145 --comments`.
- **H8:** `truth dossier 66aecdd7…`, which gave the recorded assessments, and `truth orphans --standings | grep 66aecdd7`.
- **H9:** `git log --since=2026-11-27/30` on the relevant notes and modules, and `git show --stat cb099d950`, which led to PR #2422 and `docs/reviews/pr-2422.md`.
- **H10:** Python lookup of results by `argument_id`, and of attempt labels.

### A. The target node and its current supports (H1, H2, H8, H10)

**`66aecdd7` "GOD_4 HAS_WILL_1"** (`TruthCore.Case.Catholicism.GodHasWill`; DEF `7c64b499` HAS_WILL_1 is the capacity: inclination of an intellectual nature toward the good apprehended). It is closed as proved from open premises, not established. Arguments, results and standings:

| Argument | Result | Route | Standing |
| --- | --- | --- | --- |
| `571e36f0` | `dd55f57a` | intellect `29818edd` plus will-follows-intellect `090be689` | transcription_self; connected only |
| `13338e9c` | `2316dea3` | the older stage-2 maximal-being route | substantive |
| `fdc76936` | `7f622385` | the at-esse sibling of `13338e9c` | substantive |
| `64ba9d55` | `a4a6c33c`, `IntellectualAppetite` | apprehended good under a form (`700215cd`), inclination following that form (`69bbed47`), recognition as will (`6f3f1c14`) | substantive |
| `8db47127` | `bc4d81f6` | Θ.5 route D (see below) | substantive |
| `f512c46b` | `834ddcfa` | willed joint-absence holder plus at-most-one holder | substantive |
| `82d261f5` | `0fb8f0c9` | root bundle `beede613` with will, plus finite reach | substantive |

- **`64ba9d55`** encodes the link between appraisal and inclination only by a shared form index. Its premise texts say explicitly that "because the good is apprehended" is *not* encoded.
- **`8db47127`** premises: `0050b6ed`, `906f5c39`, `9f7b1778`, `3ef41442`, `c76b6e2c`, `a065c332` and `a9776d21`.
- **Relevant definitions and disambiguations:**
  - WILL_CAPACITY_VERSUS_WILLED_GIVING `8b3d47bc`: _1 capacity, _2 two-way rational giving, _3 actual rational giving;
  - HAVING_WILL_OR_APPETITE_VERSUS_EXERCISING (`appetite-power-exercise.json`);
  - natural versus cognitive appetite (`natural-cognitive-appetite.json`, `c40e9cab`);
  - Rational power DEF `b8061228`: a primitive classification with no Lean content.

### B. Will versus chance (H3, H4): `docs/notes/will-versus-chance.md`

Lean: `TruthCore/Causality/WillVersusChance.lean`; spec `specs/will-versus-chance.toml`.

**Part A.** A *necessitating* source of contingent effects is excluded in four NECESSITATE senses (`5836e1f6`). This holds whether the source is personal or not, so it excludes a necessitated will too. It does not discriminate will from impersonality (§2).

**Part B.**

- **Result `ec6627bf` (laws 1–14):**
  - law 5 (flip): reclassifying powers exchanges willed two-way giving and CHANCE_3 with the same set-up;
  - law 11: DNP′ / DNP_inv is exactly the absence of CHANCE_3;
  - law 12: an invariant two-way giver is willed or CHANCE_3;
  - law 13: one power, CHANCE_3, intellect, `090be689` and `71fc097b` are jointly inconsistent.
- **Arguments:**
  - A `b5b84276` → `5c1aba17`;
  - B `963e9689` → `fdd2b1cf`;
  - C `51ea3a40` → `a9776d21`;
  - D `bc4d81f6` → `66aecdd7`;
  - E `16002747`.
- **§§5–8 verdict:**
  - parity on every structural criterion of the will step;
  - the Θ.5 route does not discriminate, because DNP_inv `55892476` lacks warrant of its own;
  - the intellect route (A, B) discriminates, conditional on intellect, one power and the holder-root identification.
- **Strongest rival (§6):** a necessary simple CHANCE_3 source. Its price is per se chance at a simple being and denial of intellect at the source.
- **Attempts:** `24ae0211` (part A), `790d6d05` (blocked) and `17a28607` (omission countermodels).

**Follow-on sections in the same note:**

- *Would selection that tracks a good identify an intellectual source?* (`TruthCore/Causality/ChoiceEvidence.lean`). The likelihood ratio of a good-responsive policy against a fair one is 3/2. Against an equally responsive impersonal policy it is 1. Renaming a responsive distribution "will" adds no evidence.
- *Can a good specify actual production without being apprehended?* (2026-11-25, reviewed, accepted_qualified in the dossier, H8):
  - proper-manifestation argument: if the giving is the proper exercise of intellectual appetite, the apprehended good specifies the act. This is positive support for the personal reading;
  - but the strongest noncognitive intrinsic-final rival is *not* shown insufficient;
  - next test: what actually individuates the form-bearing productive principle.
- *Free-will cases* (2026-11-28; `TruthCore/Causality/FreeWillCases.lean`; results `7d848eb2` and `4175a2e5`; attempt `8e5e0ac0`, blocked):
  - rollback (law 2): at an invariant source, contrastive and responsiveness explanation is lost for willed and chancy sources alike;
  - the luck objection is relocated to agent-causation;
  - the governed route moves DNP_inv onto `c83ceb77`;
  - documented stop: "vertical work on DNP_inv stops here" (three angles).
- *Quantitative grounding* (`725538ae`, attempt `7659a30b`): a necessary fixed nondegenerate chance law does not necessitate its outcome. Both a personal adoption and a brute law owe the fact-PSR price.

### C. Favouring and "because of goodness" (H5, H6): `docs/notes/optimal-creation-choice.md` §§65–69

Lean: `TruthCore/Causality/GoodFavouring.lean`; spec `specs/good-favouring.toml`; attempt `ff4f5b3f`. This is the most direct prior answer to the brief.

- **`652f9917` (favouring standard laws):**
  - outcome-independent content is the admission condition, which excludes re-describing the outcome;
  - law 1 (the #742 core on choice cells): no admitted asymmetric content selects whatever outcome occurs at every history. It applies to every account alike;
  - law 4: good-bounded favouring selects nothing between tied outcomes;
  - law 5: likewise when every outcome is bettered.
- **`da0125fd` (matched table):**
  - chance, proxy, D-nature, determined will, good-general (axiarchic) nature and rational exercise are compared;
  - parity on the actual contrasts holds *by construction*;
  - reversal separates the proxy from D-tracking;
  - goodness variation at fixed D separates D-tracking from good-tracking;
  - that line puts the determined will with the D-nature and rational exercise with the good-general nature. It does **not** follow the personal/impersonal line.
- **`b5fe7a87` (dependence laws):**
  - law 7: the plan standard ignores apprehension, so readings 1 and 2 do not supply reading 3.
- **Disambiguations:**
  - BECAUSE_OF_GOODNESS `8430c7dc`: _1 end content; _2 goodness with D fixed; _3 apprehended plan governs (`PracticalSpecification.Governing`);
  - ORIGINAL_FINALITY `0bbbf98c`: _1; _2, DEF `188efb7f`.
- **Conclusion (§69):**
  - original finality requires reading 2 only under sense 2;
  - whether a noncognitive source can meet sense 2 is the "content-generality question";
  - the strongest rivals are the D-directed nature and the good-general noncognitive nature.
- **Earlier sections of the same note:**
  - §§37–44, *Can objective finality explain a contingent order without apprehension?*
  - §§59–64, choice cells. Law 6: selection among ties is a contingent exercise on both sides.
  - §62, the complete-decision fork.
  - §63, the scope of `0050b6ed`.

### D. Program #2145, "can a simple necessary foundation be impersonal?" (H5, H7): `docs/notes/causal-perfection-transfer.md`, 2026-11-27/28 sections

**Joint coherence (Lane 4)**

- Lean: `ImpersonalFoundationJoint.lean`; attempt `e03ee9b6`.
- Results:
  - horn A `22ee1b3b`: a favouring fixed to one content is limiting by L, given purity `e2357adc` and one favouring `3e6ae3e7`;
  - horn B `30c6f4c5` → `3a32d91c`: every actual root apprehends through good-general favouring, via the cognition criterion `3b40009e`;
  - `fad1a1ac` → `29818edd`, via the recognition bridge `02f04027`.
- The least-action probe (`criterionTable` row 5) forced the **value reading** of `good`. The criterion's inductive support was withdrawn, and it is now a direct-assumption option.
- **"Will. No step to `66aecdd7` is registered."** A will-recognition bridge would have to carry BECAUSE_OF_GOODNESS_3 (§ Assessment; next test 6).

**Axiarchic rival and individuation (lane C round 2)**

- Lean: `AxiarchicFoundation.lean`; result `1895c9f3`; attempt `421caba9`.
- The trilemma of loci for non-present candidates: independent realm (`65805e5a`), produced realm (`69b9f887`), nowhere, or in the source (intentionally or virtually).
- The strongest rival is A4, noncognitive imitability exemplars. It stands at parity at `d1fb6414`.
- §C: no noncognitive value-responsive case in nature passes. Its absence is not counted as evidence.

**Counterfactual guidance and self-application (round 3, PR #2178)**

- Lean: `AxiarchicGuidance.lean`; diagnostic `1587c760`; attempt `6429463e`.
- A4 is a structural duplicate by definition, so structural tests cannot separate it.
- Open test 4: the *modal profile of favouring*, i.e. whether a noncognitive source can hold a favouring of other things non-necessarily, and what separates that from chance.

**Further rounds**

- *Do possibilities need a mind?* (H1, PR #2180, `cde7f1dd`): parity.
- *Restriction of content as a limitation* (lane P; attempt `7ee3e5eb`).
- *Natural or rational appetite?* (H3, PR #2181; Lean `AppetiteStandard.lean`; `05a4e794`; attempt `f366f20e`):
  - good-general implies rational only under determination to one end (`goodGeneralIsRationalUnderAdUnum`);
  - neither side accepts that determination at the root, so the question returns to `3b40009e`/`d1fb6414`.
- *Imitability modes, intrinsic and extrinsic grounding* (#2187; attempt `b45aef67`): A4 now has a positively specified interpretation. What is needed is "an independent reason that the admissible explanation requires apprehension". Restating `d1fb6414`/`3b40009e` "would add no warrant".

**Issue #2145 coordinator checkpoint (2026-11-28)**

- The cognition family is at parity after four angles, five after #2187.
- Candidate next tests include no. 5 "A will step with BECAUSE_OF_GOODNESS_3 for `66aecdd7` / `4be0f774`" (2026-11-27 synthesis) and the C round-3 modal-profile test.
- I found neither delivered (H5: no "will-recognition" artifact outside that note and attempt `e03ee9b6`).

### E. Practical specification and governance (H5, H10)

- **`TruthCore/Causality/PracticalSpecification.lean`:** `Plan`, `Governing = ApprehendsAsGood ∧ SpecifiesGiving ∧ Meets`.
- **`4be0f774`**: a rational giving has an operative plan. Its consumers are `2cf82e04` and `3095c750`, which reach recipient willing `3655f59f`, and `9203e79c`, which reaches direction `2f9a99cc`. None of them reaches HAS_WILL_1.
- **`docs/intellectual-appetite-source.md`**, 2026-11-26 judgment: the will support concerns the bearer's own apprehended good. "Check that a plan governs this act rather than merely describing its foreseen output" remains open.

### F. Other relevant records

- **`docs/notes/goodness-standard-priority.md`, "The axiarchic alternative and its different source scope".** Leslie's stronger view changes what is ultimate. His interview must **not** be cited as endorsing a strictly noncognitive concrete source. The direct rival locates perfective efficacy in n's nature.
- **`docs/notes/mind-physicalism-fork-419.md`, "Test whether value-sensitive production requires representation".** It rejects the inference "reasons are not efficient causes, therefore only a mind connects them". Error and correction at an omniscient source are counterpossible.
- **`docs/notes/explanatory-symmetry-742.md`.** The #742 incompatible core: base-fixed favouring plus selection at both histories.
- **`docs/notes/holder-root-identification.md` and `nar-derivation.md`.** Holder-to-root transfer of intellect (`813a9181` from `0c27f65a` via NAR).
- **`docs/notes/teleology-first-mover.md`.** Fifth Way `564ce19b`/`acc06edc`. It stalls at the same recognition step: an end present to thought rather than a source's intrinsic directive nature.
- **Recent disambiguations, PR #2422** (`docs/reviews/pr-2422.md`, attempt `c7a8dceb`):
  - APPREHENSION `834e9e68`;
  - DETERMINATION `c35b4aac`;
  - PERSONAL_OR_IMPERSONAL_SOURCE `8568fd5d`;
  - DEF `ec2ba398` ImpersonalEminentSource.
  - The review notes that the will route's passages from APPREHENSION_2 (`3d09eb36`, `91243982`, DEF `3c00f30f`) are explicit OPEN items.
- **Issues:**
  - #2145 (program, open);
  - #1953 (invariant vs contingent specification coverage, open);
  - #462 (modal collapse, open);
  - #1748 (impersonal moral realism, open);
  - #468 (closed; necessary impersonal physical ground);
  - #1731 and #1747 (closed; same source to intellect and will).

## 2. Current assessment

1. **Can an impersonal foundation favour one contingent outcome over another?** As typed, yes. A D-nature or good-general profile favours c over z and over omission without an apprehension field (`da0125fd`). This shows coherence only in that formal interpretation. Any favouring that is fixed at an invariant source cannot contrastively explain which of several realized outcomes occurs (§65 law 1, FreeWillCases law 2). That loss falls on a will exactly as on a nature. Among tied or undominated goods, no good-bounded favouring selects on either side (law 4). Selection is a contingent exercise whose explanation is a shared open price.
2. **Can "because it is good" apply without cognition?** In readings _1 and _2, yes as typed. Reading _2 (non-coincidence, ORIGINAL_FINALITY_2) is met by the good-general profile with no apprehension field. Whether a *noncognitive* bearer can really have that profile is the cognition criterion `3b40009e`/`d1fb6414`. It is a direct assumption at parity with A4 (and A1/A3, with their recorded prices). The strongest pro-cognition rationale is non-causal presence of the value of non-present candidates = intentional presence. The rival denies that step with a primitive. No substantive objection to A4 beyond that denial is recorded. I see no reason in the recorded evidence to revise this parity.
3. **Does favouring for a reason require will?** Only in reading _3: an apprehended good governs the giving. That reading is close to what HAS_WILL_1 means (inclination toward the good *apprehended*). So "favouring for a reason, governed by apprehension" plausibly *is* will at the capacity level. Readings _1 and _2 do not require will (law 7). The substantive question is therefore not whether reason-favouring requires will but whether the source's favouring is governed by apprehension. That reduces to the cognition question plus a governing premise, not to the will step.
4. **Where this leaves `66aecdd7`.** Its warrant-bearing support is intellect `29818edd` plus `090be689`, or the intellectual-appetite route `64ba9d55`. The favouring family reaches intellect (`fad1a1ac`) but has no will step of its own. Every discriminating path found runs through intellect at the source. The Θ.5 and governed routes are valid but non-discriminating. Provisional judgment: the bridge "necessary foundation → will" is as strong as the intellect case for the same source (with holder-root identification where needed) together with will-follows-intellect. A coherent impersonal reading of favouring "for the good" survives at parity, unless an independently warranted restriction on the cognition criterion is found.

## 3. Plan

| # | Step | New or reuse |
| --- | --- | --- |
| 1 | **Reuse check before any build.** Run `truth semantics`/preflight and `truth dossier` on `4be0f774`, `3a32d91c`, `6f3f1c14`, `3b40009e` and `d1fb6414`. Run `truth related 66aecdd7`, and grep the open PR list (`gh pr list`) for unmerged #2145 or will-step branches, to confirm items 2–3 are not in flight. | Reuse (retrieval) |
| 2 | **Will-recognition bridge with BECAUSE_OF_GOODNESS_3 explicit** (#2145 synthesis next test 5; Lane 4 next test 6). Target `66aecdd7`. Compose `3a32d91c` (root apprehends through good-general favouring) with a premise that the apprehension *governs* that favouring (`PracticalSpecification.Governing`, or a favouring-level analogue). Close with a recognition premise "a favouring governed by an apprehended good is HAS_WILL_1", stated as a sibling of `6f3f1c14` with governance in place of the bare shared form index. Use root identification as in `82d261f5`/`namedRootOfReach`. Controls: (a) the hybrid, with apprehension present and idle, so no will (omission of governance); (b) A4, with no apprehension; (c) a governed sensory appetite (APPREHENSION_2), to keep the intellectual reading of the recognition premise load-bearing. Expected value: a support option for `66aecdd7` that bypasses `090be689`, and a typed statement that will = governed good-favouring. It adds no warrant beyond `3b40009e`/`d1fb6414` plus the governing premise, and must say so. It must not be a transcription: the governing link has to be a typed middle term that can fail. | **New**, extends `ImpersonalFoundationJoint`, `GoodFavouring` and `PracticalSpecification`; reuses `64ba9d55`'s pattern |
| 3 | **Modal profile of favouring** (C round 3, test 4; checkpoint candidate 5). Define on the `GoodFavouring` carrier plus the `WillVersusChance` agency overlay "holds a favouring of other things non-necessarily at an invariant source". Encode the missing favouring-to-giving mapping. Test whether non-necessary favouring at an invariant source is anything but a favouring-level CHANCE_3 (flip-law analogue), and whether governance fixed by set-up (FreeWillCases law 11) already settles it. Expected: either a reduction to law 5 / law 11 (then record a documented stop, with no new module) or a discriminating condition. | **New** question; first test reduction to existing laws 5, 11 and 13 |
| 4 | **Sense audit for any new statement.** Cover BECAUSE_OF_GOODNESS, ORIGINAL_FINALITY, WILL_CAPACITY_VERSUS_WILLED_GIVING, APPREHENSION `834e9e68`, PERSONAL_OR_IMPERSONAL_SOURCE `8568fd5d` and CONTAINED_IN. Add `sense_bridges` where the argument passes from favouring-level to HAS_WILL_1. | Reuse |
| 5 | **Persist results.** Write an attempt record (or an update to `e03ee9b6`/`6429463e` follow-ups) and a section in `causal-perfection-transfer.md` or `will-versus-chance.md`. Report standings per AGENTS.md (substantive vs connected-only) and run frontier-diff. | Reuse of existing notes |
| 6 | **No further vertical work** on DNP_inv or on the cognition criterion itself unless a reopening condition is met: an independent reason why governance must accompany withheld giving at an invariant source, or an independently warranted restriction distinguishing intentional from virtual containment. | Continues recorded stops |

Ownership caution: steps 2–3 touch `TruthCore/Causality/` (lane C) modules owned by the #2145 program. Coordinate if any of its branches are open.

## 4. Readings and approaches to avoid

- **"Normative reasons are not efficient causes, so only a mind links value to production."** This was explicitly rejected (`mind-physicalism-fork-419`).
- **Treating Θ.5/DNP_inv, or the governed route, as evidence against the impersonal source.** Each restates the denial of CHANCE_3 (law 11) or relocates it (`c83ceb77`).
- **Structural tests against A4.** A4 is a structural duplicate by definition (guidance, self-application, profile parity), so such tests are not evidence either way.
- **Counting the absence of natural noncognitive value-responsive cases as evidence.** Every candidate case is the one in dispute (§C of the axiarchic section).
- **Reading `good` as a generic ranking.** The least-action law then meets the criterion. Keep the value reading of DEF `071b24f0`.
- **Definitional defeat.** Do not define HAS_WILL_1, `Rational` or `Apprehends` so that the impersonal profile fails by definition, and do not read the content-free `Rational` classification as discriminating. Self-apprehension as a discriminator presupposes the dispute.
- **Demanding contrastive explanation of the actual world at an invariant source as a test for will.** It fails for will and nature alike (law 1, rollback). Ties are not selectors, and reading an intention back from the outcome is excluded on both sides.
- **Equivocation between levels.** Do not slide between capacity (HAS_WILL_1), two-way willed giving (_2) and actual rational giving (_3). Likewise keep BECAUSE_OF_GOODNESS _1/_2/_3 and ORIGINAL_FINALITY _1/_2 apart.
- **Citing Leslie** as holding a strictly noncognitive concrete source (`goodness-standard-priority.md` caution). Author names are navigation only; attribution is deferred.
- **Claiming that a new will-recognition route discharges anything.** It would be conditional support sharing `3b40009e`/`d1fb6414`. `66aecdd7` is already closed. Different presentations of one assumption are not additional evidence.
- **Re-presenting the Plotinian final-cause-as-object reading as refuted.** It is a recorded standing rival with an untested price (coordinated order).
