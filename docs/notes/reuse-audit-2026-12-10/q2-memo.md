# Q2 memo: could the ultimate foundation be an impersonal value principle (axiarchism) rather than intellect and will?

Checkout: a fresh blind-test clone (`bt-2`), main `64012e770`. Read-only orientation; nothing built, edited or committed.
Target nodes: `29818edd` GOD_4 HAS_INTELLECT_1 (`corpus/statements/god-has-intellect.json`), `66aecdd7` GOD_4 HAS_WILL_1 (`god-has-will.json`).

## 1. Prior work found

### How it was found (exact commands, run from the checkout)

- S1 `grep -rli "axiarch" --include=*.json --include=*.lean --include=*.md --include=*.toml .`
- S2 `truth brief --question "Could the ultimate foundation be an impersonal value principle (axiarchism, goodness requiring what exists) rather than intellect and will?" --limit 25`
- S3 `grep -rliE "axiarch|leslie|rescher|creative requiredness|ethical requiredness" corpus/attempts docs/notes docs/reviews docs/decisions explorations`
- S4 `grep -rlE "d1fb6414|3b40009e|cde7f1dd|65805e5a|objective.eminence|ObjectiveEminence" docs corpus/attempts specs explorations`, then a Python dump of each attempt's `current_assessment`
- S5 `gh issue list --search "axiarchism OR axiarchic OR Leslie OR \"impersonal foundation\" OR \"cognition criterion\"" --state all`; `gh pr list --search "axiarchic OR axiarchism OR \"cognition criterion\"" --state all`; `gh issue view 2145`
- S6 `truth index search abstract ground`; `truth index search causally inert`; `grep -rliE "causally inert|abstract (object|value|principle)s? (cannot|...)" docs/notes`
- S7 `truth dossier 29818edd-9f5a-5414-baa2-9a7d0c8abf18 --limit 5`
- S8 `grep -rn` for the Lean declarations named below; a label scan of `corpus/disambiguations/*.json` for GOOD, REQUIR, EXPLAIN and CONCRETE.

### A. The core axiarchic work: program #2145, lane C and Lane 4 (all merged 2026-11-27)

| Item | What it establishes | Found by |
|---|---|---|
| Issue **#2145** "Research program: can a simple necessary foundation be impersonal?" (open; the program's one handoff) | The question is whether a foundation can be (a) simple and unlimited, (b) necessary and underived, (c) wholly noncognitive, (d) productive of contingent beings, (e) originally responsible for finality, judged under identical standards. Graph destinations are `29818edd`, `66aecdd7` and PSR `608a262d`. | S5 |
| Attempt **`e03ee9b6`** (Lane 4, PR #2172). Note `docs/notes/causal-perfection-transfer.md` §"Joint coherence…" (l.4997–5662). Spec `specs/impersonal-foundation-joint.toml`. Results `22ee1b3b`, `30c6f4c5`, `fad1a1ac`. | **Horn A:** under purity of good-generality `e2357adc` and one-favouring realization `3e6ae3e7`, an actual root's favouring is good-general (`7fca65ec`). **Horn B:** with the cognition criterion **`3b40009e`** ("whatever has a good-general favouring apprehends some content"), every actual root apprehends (`3a32d91c`), and from there `fad1a1ac` gives `29818edd`. The criterion's inductive support was withdrawn: the least-action control is `criterionTable` row 5, and the value reading of good is DEF `071b24f0`. The criterion is now a direct-assumption option. The **axiarchic good-general noncognitive foundation** (`apprehensionControls` row 4) is recorded as the standing rival of horn B, **at parity** on the criterion. "No substantive objection to the axiarchic primitive has been identified beyond the criterion itself." §C's selection/omission table (l.5334) separates **categorical from permissive** accounts, not personal from impersonal ones: total refraining (d2) needs a permissive scope on both sides. | S1, S2, S3 |
| Attempt **`421caba9`** (lane C, PR #2175). Note §"Individuating non-present candidates: the axiarchic rival and the cognition criterion" (l.6033–6674). Lean `TruthCore/Causality/AxiarchicFoundation.lean`, `Results/Causality/AxiarchicFoundation/Solution.lean`. Spec `specs/axiarchic-foundation.toml`. Review `docs/reviews/pr-2175.md`. | The rival splits into **A1** creative requiredness (Leslie-type; independent value-facts), **A2** value-grounded favouring, **A3** aligned powers and **A4** imitability exemplars. Registered result **`1895c9f3`** (`goodGeneralFavouringIsApprehensionOfIndividuation`, zero-axiom main theorem) derives `3b40009e` from excluded middle `ee4ab504` plus five open premises: realization `633d5c29`, irreflexivity `3ca01752`, own-favouring bridge **`65805e5a`** (no independent stand-in), source-of-differences bridge `69b9f887`, and containment-recognition bridge **`d1fb6414`**. This is a **localization, not a warrant gain**: given the rest, `d1fb6414` is strictly stronger than the criterion (`criterionDoesNotGiveRecognition`). A1 is localized at `65805e5a`. Its price is that at a root the foundation is "not the sole ultimate at the inclusive scope" (plural, or value-first). That price is **conditional on an unregistered inclusive reading of (b)**, because `ActualRoot` excludes only *concrete* grounds. A3 pays a coincidence price on the witnessed pairs only (`witnessOnlyAlignment`). A4 is the strongest standing rival, at parity. The survey of natural cases (§C) found no noncognitive case meeting the value mark, and that absence is not counted as evidence. Next test 5, "register the inclusive sole-foundation reading of (b)", is **still undone**: a grep for "inclusive sole" finds only `65805e5a` and the spec. | S1, S3, S4, S5 |
| Attempt **`6429463e`**: guidance and self-application (spec `specs/axiarchic-guidance.toml`; result **`1587c760`** `guidanceTable`, a placed diagnostic `tests d1fb6414`). Note l.6675–7085. | Counterfactual guidance separates good-tracking favouring from blind and fixed favouring. It is **blind to A4 vs personal by construction**. No change at `d1fb6414`. | S1, S4 |
| Attempt **`0d8b9153`** (lane H1, PR #2180). Lean `PossibiliaContent`, result **`19d5872a`** `simpleRootGoodGeneralFavouringIsApprehension`. Spec `specs/possibilia-content.toml`. Note l.7086–7735. | Conceptualist premise **`cde7f1dd`** ("what is contained without being a real constituent is apprehended"). It gives a second route to `3a32d91c` that bypasses `3b40009e` and `d1fb6414`, but it **re-presents the same dispute**. Parity. A4's price is a mind-independent non-real plurality of modes (a Scotist-type formal distinction). The personal price is a non-real plurality of objects of one act, plus the Euthyphro dilemma for ideas. | S1, S4 |
| Attempt **`7ee3e5eb`** (lane P, PRs #2177/#2299). Lean `PurityCriteria`, result `da9f2d3c`. Note l.7736–8425. | Lean-only **`noBestSelectionAgainstFavouring`** / `noBestNat`: with no best creatable option, a value-tracking root, **personal or axiarchic**, selects against its own favouring. The D-nature does not face this (`endRealizerUndominated`). In the comparison table (l.8325) the axiarchic nature matches the personal root in every column except selection among ties: the personal root takes an extrinsic-decree account there, and an axiarchic permissive nature has a contingent exercise. | S1, S3 |
| Attempts `f366f20e` (natural vs rational appetite), `b45aef67` (imitability-mode grounding), `82832441` (constituency and intentional unity), `10c7a5c6` (noncognitive semantic grounding), `58750abd` (objective eminence ≠ intentional understanding) | Later A4 continuations. Each ends at parity or with an open discriminator: a constructive account of mode-sensitive intrinsic structure that explains non-composition, under the same identity standards on both sides. | S4, S7 |

### B. Earlier prose comparisons of value-first accounts

| Item | What it establishes | Found by |
|---|---|---|
| `docs/notes/goodness-standard-priority.md` §"The axiarchic alternative and its different source scope" (l.409–449) | Leslie (interview; navigation only) **distinguishes value-guided creation from creatively effective requiredness**. On the stronger view even a divine person is explained by value. **His wider picture includes infinite minds**, so it must not be cited as a noncognitive concrete source. If requiredness explains n, n is not the complete ultimate source at that scope: "a consequence … not an incoherence". Maximizing axiarchism plus a uniquely best realization removes contingency. Several good realizations do not select one. The personal account faces the parallel issue if perfect goodness necessitates. | S1, S3 |
| `docs/notes/mind-physicalism-fork-419.md` §§"Compare explanations of the order at the same scope" and "Test whether value-sensitive production requires representation" (l.630–710). Attempt **`9ee981ac`**. | Direct creative value (Leslie) and Nagel's value-directed law are substantive rivals. **Rejected inference:** "normative reasons are not efficient causes, therefore only a mind connects them to production". Varying value-relevant circumstances does not identify a representing source. Personal explanation gets a *limited prima facie* consideration from familiar action for understood goods, qualified by the embodied-to-ultimate extrapolation. No overall advantage over the strongest impersonal completions. | S2, S3 |
| `docs/notes/optimal-creation-choice.md` §§37–44 "Can objective finality explain a contingent order without apprehension?" (l.2607–3003), §§59–69 (#2145 Lanes 2/2b, l.3807–4666), row l.4277 and l.4590–4610 | Matched personal, impersonal good-directed and contemplative candidates on one explanandum H. **Stopping parity:** under a nonnecessitating standard either side may stop at a primitive exercise; under an exhaustive standard both owe the differentiator. No unconditional ranking (§44). The good-general noncognitive nature has the same profile as rational exercise. Its price is "good-generality without apprehension" (the content-generality question) plus Leslie's change of scope. | S1, S3 |
| `docs/notes/contingency-receptivity-c2.md` l.1370–1390 | Pittard's "Deceptive Worlds, Skepticism, and Axiarchism" (navigation): a fundamental order toward goodness as a reason against skepticism. The same circularity test applies to a personal or an impersonal guarantor. | S3 |
| Attempt `24ae0211`; `docs/notes/will-versus-chance.md` §2 | The PSR-collapse family (`ModalSenseSupport` `NecessaryActStrictlyYieldsContingent`; `PSRStrength.necessitating_reason_contingent`, the fact-level analogue) excludes any necessitating source of contingent effects, **indifferent to personality**. | S2 |
| `docs/notes/ultimate-adequacy-integration-735.md` §"One demand at a time, applied without personal or impersonal exemptions" (l.124–150) | `ExplanatoryAdequacy.law_closed`: an **impersonal necessary fact meets reason closure**. `core_contrast`: strict contrast conflicts with founded closure for a contingent target, singular necessary ground included. `StoppingPoints.foundationNormTest` applies the stopping burden equally. The personal-agency axis is a signature limitation, "not explanatory equivalence". | S2 |

### C. Root-route premises an abstract value principle would have to deny (gap found)

| Item | What it establishes | Found by |
|---|---|---|
| `82eeeb3c` "Whatever causes the esse of anything is concrete" (`corpus/statements/esse-causes-are-concrete.json`). `docs/notes/esse-root-leaves.md` (f) row 6 (l.332), (e) l.178, revision list l.498–500. | Row 6 says: "**No substantive objection identified.** No abstract cause of esse is established or argued on file … [a rival must] explain how what has no esse in re gives esse; **no record does the latter**." Its sense (CONCRETE_AND_ABSTRACT_5 analytic vs _6 derivable from `4ccb319f`) is unfixed. | S6 |
| `ae68972c` Eleatic principle; (f) row 1 | Platonism about inert abstracta is treated only as a scope boundary. | S6 |
| Disambiguations `goodness-unrestricted-due-and-ultimate.json` (`f5b1a1e9`), `concrete-abstract-criteria.json` (`623ddbf6`), `causal-concreteness-capacity.json` (`63162530`), `8430c7dc` (produced because of its goodness), `0bbbf98c` (original finality); DEF `071b24f0` (value reading) | The existing sense machinery for "good", "concrete" and "because of goodness". | S8 |

Not found: no attempt, statement, Lean module or issue treats **an abstract or non-concrete value principle as the foundation itself**, i.e. replacing a concrete root (Rescher-type optimalism, or Leslie's requiredness without a concrete necessary being). No `requiredness`/`optimalism` vocabulary exists, deliberately: lane C declined an unconstrained "requiredness" predicate as a flag. Leslie and Rescher sources are not pinned (navigation URLs only).

## 2. Current assessment given this prior work

1. **"Impersonal value principle" names three configurations. Prior work covers only one of them thoroughly.**
   - **X3: a concrete necessary root with a good-general noncognitive nature** (A3/A4; "axiarchic in the broad sense").
     - Worked to **parity**. The live dispute is localized at `d1fb6414` and `cde7f1dd`; A4 is the strongest rival.
     - Structural tests (guidance, self-application, individuation) cannot separate A4 from the personal source, because A4 is defined as its structural duplicate.
     - The open discriminator is the coherence of a mind-independent, non-composing plurality of value-ranked modes (#1879/#1892).
   - **X2: Leslie's own view.** Requiredness explains a reality that includes infinite minds.
     - This is **not a rival to intellect.** It rivals aseity / sole ultimacy, i.e. the inclusive reading of (b).
     - That reading is unregistered, so A1's price is only conditional (lane C next test 5, still open).
   - **X1: an abstract value principle as the sole foundation**, with no concrete root, explaining the contingent concrete world directly (optimalism).
     - Largely **unexamined**. The esse-root-leaves audit explicitly records that "no record" argues for an abstract cause of esse.
     - X1 is the configuration the brief's wording ("goodness itself requiring or selecting what exists") most directly names.
2. **Coherence of X1 is not yet testable in the repository.** Its explanatory relation (requiredness → existence) has no fixed meaning, structural properties or distinction from `CausesIn`, `GivesAt`, grounding and law-governance.
   - The standing in-repo objection would be `82eeeb3c` / `4ccb319f` ("a cause of esse is in act as to being").
   - Against X1 this is **not yet a substantive objection**: X1 denies that its relation is efficient causation of esse. The mind-physicalism note already rejected the parallel inertness inference.
   - What X1 owes is a positive account of how a non-concrete fact makes something exist. What the root route owes is a reason why only in-act causes of esse can terminate the explanation of existence.
3. **Contingency.** The existing results already give a sharp, personality-neutral frame that should transfer to X1.
   - *Categorical* requiredness with necessary value facts and a unique best collapses the contingent world (`necessitating_reason_contingent`; the §C categorical row).
   - With ties or incomparability, it leaves selection unexplained, the same shared price as the personal source.
   - With no best (`noBestSelectionAgainstFavouring`), it selects against its own favouring, as the personal root does.
   - *Permissive* requiredness leaves a contingent residue, like permissive free choice (§39 stopping parity).
   - **One possibly discriminating difference, not yet tested and not to be presumed:** X1 has **no bearer** whose contingent exercise could be the stopping point. The favouring framework types every favouring as `Has b (favours φ)`. Under a permissive X1, the residual contingent fact may be the bare obtaining of W, which looks like `ExplanatoryAdequacy.brute_open` rather than a primitive *exercise*.
   - Whether that difference survives the Substantive Objection Standard (target `608a262d` or the stopping norm, mechanism, independent justification) is the first open question.
4. **Overall provisional assessment (unchanged from the recorded state):**
   - X3 at parity at `d1fb6414`/`cde7f1dd`.
   - X2 orthogonal to intellect.
   - X1 an unexamined rival on the God-existence stage, which bears on the *concrete-root* premises (`82eeeb3c`, the `ActualRoot` concreteness, `608a262d`) before it bears on intellect and will.
   - No premise discharged; no ranking.

## 3. Plan (each step marked NEW or REUSE)

1. **NEW (definitions, no proof):** fix the senses.
   - Separate X1, X2 and X3 as sibling configurations.
   - Map "goodness itself" through the existing GOOD disambiguation `f5b1a1e9` and the value reading DEF `071b24f0`. This keeps the Thomist "God is goodness itself" (subsistent esse) apart from the axiarchic "value requires existence".
   - Draft a DEF for the axiarchic explanatory relation (REQUIRES_EXISTENCE_n) per the semantic-grounding requirements: ordinary meaning; examples and non-examples; whether it is factive, irreflexive, well-founded or self-applicable (Rescher-type "optimality is optimal"); and its distinction from `CausesIn`, `GivesAt`, grounding and natural law.
   - Check first with `truth related` / `truth index search` against the existing `Explains`/grounding senses, to reuse before inventing.
2. **REUSE + NEW (Lean, logic-first):** build a small module that encodes X1 as a law over the shared `CausalityFrame` worlds. It has a value ordering on candidate histories, a requirement predicate defined from that ordering (not an opaque flag), and a categorical vs permissive realization law. Prove which root-route premises X1 jointly contradicts: expected `82eeeb3c` + `4ccb319f` + the concrete-root existence step, or the `CausesIn` reading of `608a262d`. Name the minimal incompatible core, and add a finite model of X1 satisfying the rest. This continues esse-root-leaves (f) row 6 and its revision list.
3. **REUSE (lane C next test 5):** register the inclusive sole-foundation reading of (b) as a sibling statement of `ActualRoot`'s underivedness. This makes A1's price and X2's classification unconditional or exposes them as open.
4. **REUSE (transfer test):** apply `necessitating_reason_contingent`, `ModalSenseSupport` `RivalNegations`, the §C categorical/permissive table, `noBestSelectionAgainstFavouring` and #742's incompatible core to X1 through an explicit adapter. Either a bearer-free profile, or the principle as a degenerate "bearer" with that choice disclosed. Then check that the verdicts are personality-neutral as before.
5. **NEW (the candidate discriminator):** test the *bearer* question.
   - Is a permissive X1's residual contingency an exercise-type primitive stop (parity, §39) or a brute contingent obtaining (`brute_open`)?
   - Run the same test on the personal source and on X3, using `StoppingPoints.foundationNormTest` and `ExplanatoryAdequacy`.
   - Report only an objection that meets the Substantive Objection Standard; otherwise record "no substantive objection identified".
6. **REUSE (horizontal, lower priority):** the evil/"required world" prediction for categorical X1 against permissive theism. Reuse the existing evil-objection modules rather than new ones, and check for double counting with the categorical horn of step 4. Pittard's anti-skeptical argument is horizontal support for value-ordered foundations in general, not discriminating; record it as such.
7. **REUSE only (no new work):** for X3, cite the A4 parity and its open discriminators (`b45aef67`, `82832441`, `10c7a5c6` next tests). Do not reopen.
8. Persist the outcome in the existing notes (`causal-perfection-transfer.md` after l.6674, or `goodness-standard-priority.md` §409), plus one attempt record and the connection plan to `29818edd`/`66aecdd7` via the concrete-root premises. Then run the independent semantic challenge before any PR.

## 4. Readings and approaches to avoid

- **"Abstract objects are causally inert, therefore axiarchism fails."** This begs the question against a view whose relation is not efficient causation. The repository already rejected the parallel inference (mind-physicalism-fork-419 l.683–691), so it fails the Substantive Objection Standard unless an independent mechanism is supplied.
- **An opaque `Requiredness : Prop` flag or a transcription** (invariant 16). Lane C explicitly declined this. The relation must be built from a value ordering and a realization law so that encodings can fail.
- **Re-running structural tests against A4** (guidance, self-application, individuation). They are blind to A4 by construction (`6429463e`). Further structural rows would be different presentations of one assumption.
- **Counting the absence of natural noncognitive value-responsive cases as evidence** (lane C §C; recorded as not independent).
- **Treating categorical axiarchism's modal collapse as a personal-account advantage.** The collapse family is indifferent to personality (`24ae0211`), and the no-best and ties prices are shared (`7ee3e5eb`).
- **Citing Leslie as a noncognitive-foundation proponent.** His picture includes infinite minds (goodness-standard-priority l.417–420). Attribution stays deferred, and the interview is navigation only.
- **Equivocating on "goodness itself"** between subsistent esse/God (classical) and value-requiredness (axiarchic), or between the value and actuality senses of GOOD. Use `f5b1a1e9` and `071b24f0`.
- **Pricing A3 by whole-order alignment.** This was overstated before (Codex P1 on #2175); only witnessed-pair coincidence is established.
- **Reporting counts of premises or results as progress.**
