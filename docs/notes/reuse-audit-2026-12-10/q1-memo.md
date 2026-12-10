# Q1 memo: Can possibilities exist without a mind? (orientation and plan only)

Checkout: a fresh blind-test clone (`bt-1`) at main `64012e770`. CLI: prebuilt `truth`. Nothing was built, edited or committed.
Target: the bridge from a necessary, simple ultimate foundation to `29818edd` GOD_4 HAS_INTELLECT_1 (God-existence stage).

## 1. Prior work found

### How I searched
- `truth novelty "possibilities exist without a mind; ultimate foundation simple necessary grounds plurality of possible creatures requires intellect" --limit 25`. Classification "partially-recorded" (13/14). The top attempt hits led to the lineage below.
- `truth dossier 29818edd-…` gave the current assessment and the consumers. A Python scan of `corpus/arguments/*.json` for `conclusion_statement_id == 29818edd…` found the six direct routes.
- `truth inspect 19d5872a…`. `truth --json orphans --standings` gave the standings of the relevant results.
- grep over corpus/docs/TruthCore for `eternal truths`, `Monadology`, `divine ideas`, `possibilit… (require|need) … mind`, `Plantinga`, `Pruss`, `fact-unifier`, `repugnan|absolute possibility`, `haecceit|thisness`, and `bare possibility|favouring-free|modal plurality`.
- A label scan of `corpus/statements` for possibility/power/ground statements.
- `gh issue list` and `gh pr list --search "possibilities …"` (read-only), and `gh issue view 2145`.

### A. Direct prior work: lane H1 of program #2145, "Do possibilities need a mind?"
- **Attempt `0d8b9153`** (2026-11-27, PR #2180 merged). Note: `docs/notes/causal-perfection-transfer.md` §"Do possibilities need a mind? Conceptualism and non-real plurality at a simple root" (lines ~7086–7735). Review record: `docs/reviews/pr-2180.md`. Lean: `TruthCore/Causality/PossibiliaContent.lean`, `TruthCore/Results/Causality/PossibiliaContent/{Challenge,Solution}.lean`, `specs/possibilia-content.toml`. It establishes the following.
  - Lean-only `simpleBearerHasNonRealStandIn` (zero axioms). Take a constitutively simple bearer (at most one real constituent, DEF `d6912ecb`) with a *good-general favouring* over non-present candidates. Then some stand-in is contained in it without being a real constituent (`NonRealContained`, DEF `45d04b45`). This "shared demand" binds the personal source and the impersonal rival A4 alike. Lean-only `realStandInsGiveNoGoodGeneralFavouring` excludes real directed powers (Molnar) and real ideas at a simple, patientless root.
  - Registered `19d5872a` `simpleRootGoodGeneralFavouringIsApprehension`. Its premises are lane C's five premises, root simplicity `f4180d0c`, no present candidates `fce9e0a3`, the conceptualist premise `cde7f1dd` (non-real contained items are apprehended by their bearer) and the content premise `5a3a1432`. Its conclusion is the root cognition criterion `b371638a`.
  - Further results: `83b91c73` (`3b40009e` strengthens `b371638a`) and `419e24af` (gives `3a32d91c`). The route continues through argument `c5b14912` (with `02f04027` and `75974d26`) to `29818edd`.
  - Standing (`orphans --standings`): `19d5872a`, `419e24af` and `83b91c73` are reaching and `conditionally_supported` (substantive).
  - Assessment: **parity**. Against A4 the route is a *relocation*: A4 denies `cde7f1dd` and the conclusion on the route's instances. Given the rest, the root criterion is equivalent only to the weakened existential form `NonRealStandInYieldsApprehension`, and `cde7f1dd` is strictly stronger (`rootCriterionWithoutConceptualism`).
  - Table A places the rivals:
    - Platonism, Lewis and Zalta fall on horn 1 (the independent locus, priced at `65805e5a`).
    - Ersatz worlds have derived aboutness.
    - Cognitive-act theories leave no stand-ins before creatures.
    - Powers-based modality runs into Bird's relata problem and lands on horn 1 or on non-real tracks.
  - Table E (a domain survey covering negations, possibilia, propositions, relations to non-existents, and distinctions within one thing) found no discriminating domain-general warrant for `cde7f1dd`. Its finding E1: the strongest mind-independent account of modal *truths* has truths without items.
  - Rejected there: Brentano's thesis as a bridge, factivity against A4, hyperintensional grain, Aristotle's rational powers, A4's unusualness counted as a price, and induction from identified non-real items (selection effect).
  - **Open next tests** (no later record performs them; a grep of later sections and attempts found none):
    - 4: the dictum-faithful sibling ("apprehended by *some* apprehender" plus a root bridge);
    - 5: a pair-restricted `fce9e0a3`;
    - 6: counterfactual matching versus aboutness;
    - 7: one human act with several non-real objects without plural real representations.
- **Attempt `b45aef67`** (2026-11-28, PR #2187). Note §"Intrinsic and extrinsic grounding of imitability modes" (~9604–9950). Lean: `ImitabilityGrounding`, `ImitabilityPlurality`. It performs H1 tests 1–2 and part of 3.
  - `28f1b4f2` identityAndRankingLaws: simplicity collapses modes only given realizer injectivity, and a symmetric description cannot ground an asymmetric ranking (open completeness premise `RankingRespectsDescriptionSymmetries`).
  - `7e026e27`: effect-grounded modes are excluded by strict priority.
  - `422f9341` availabilityControl: two rigid possible recipients absent in one world keep distinct mode facts.
  - `d77ef09e`, `c34e1b3e`: matched personal and A4 controls.
  - Verdict: A4 is an elaborated candidate, neither defeated nor established. No cognition premise is established.
- **Attempt `82832441`** (2026-11-28; note §"Constituency, intentional unity and formal determinations"). It gives a constituency criterion, act individuation and the plurality questions (subject, operation, objects). Status: blocked; no simplicity advantage is demonstrated.
- **Attempts `421caba9`** (lane C individuation trilemma, PR #2175, result `1895c9f3`) and **`6429463e`** (reasons tests, PR #2178, result `1587c760`). These are the favouring-based ancestors. They located the dispute at `d1fb6414` and `3b40009e` and found "same demand, different proposed payments".

### B. The modal and eternal-truths family
- `docs/notes/modal-grounding-priority-950.md` §"Eternal truths and an actual concrete foundation" (2026-11-11, line 165). Leibniz Monadology §§43–44 was read from pinned `LEIBNIZ-MONADOLOGY-31-45` (`corpus/passages/leibniz-monadology-en.json`).
  - Finding: objective necessary truth does not discriminate an intellect from structural essence or abstract realism. Structural realism is the strongest rival.
  - The discriminating question is recorded as "whether intrinsic determinate content can be specified independently of an actual act of understanding".
  - The Leibniz §44 bridge (the reality of possibilities needs an actual ground) is unbuilt.
- Same note, §"One undrawn Euclidean right triangle" (#1790, closed; line 443; Lean `TruthCore/German/Kant/TrianglePossibility.lean`). It found no reason to require an intellect for *correctness*. Real possibility (realizability) does call for an actual ground with specified powers. The formal bridge P is stated in prose: Real(w,E) → an existing g grounds E's real possibility. Its stopping condition: reopen only on "which intrinsic feature of a proposed intellect is indispensable … beyond exemplifying or grasping".
- `docs/notes/intrinsic-existence-reason-1595.md` ~line 311: the Leibniz §§44–45 a priori route.
- Power-grounded possibility (PGP) and Pruss's Aristotelian modality:
  - `docs/notes/modal-grounding-frameworks.md` (attempt `5ee2cbef`), `foundational-absence-warrant.md` (attempts `d067722e`, `c2e6cfda`), `pruss-power-premises.md`.
  - Statements `94393b5b`, `95bf8780`, `84d02356`, `f6f956a1` (essence-grounded possibility for root profiles).
  - Bridge `813a9181` ("whatever has power for the joint absence … HAS_INTELLECT_1"; open, a consumer of existing intellect routes via `docs/notes/holder-root-identification.md`).
  - These concern possible *absence* of contingents and the root's necessity, not the positive plurality of possible creatures.
- Vallicella's external fact-unifier argument (Capturing Christianity #84): statements `cc100-84-*` (`d51ef0b5`, `a6b651f4`: "a fact-unifier … must be a mind"). These are intake only (`corpus/attempts/capturing-christianity-100-intake-20261031.json`, `docs/notes/ultimate-adequacy-integration-735.md` ~2309). No formalization.
- `docs/notes/concrete-abstract.md`, adopted sense (owner, 2026-11-06): an abstract item has no esse in re and "at most" being in the intellect. That is an upper bound, not conceptualism (noted at line ~85).

### C. Other routes to `29818edd` (for horizontal context)
Argument scan:
- `01a7d598`: pure-act root noesis `00d02e10` plus `8ba44d60`.
- `44b3ed96` and `26e368d3`: q.14 immateriality, via `180f5ad2`.
- `b8394dbb`: Fifth Way.
- `4846bde5`: same-witness root intellect `beede613`.
- `c5b14912`: the favouring/apprehension route above.

The dossier's current assessment (interactivism, `docs/notes/interactivist-apprehension.md`) leaves the comparison of personal and impersonal foundations undetermined. Program handoff: issue #2145 (open).

## 2. Current assessment

1. The repository already asked "do possibilities need a mind?", but **only inside the favouring framework**. Possibilities entered as *value-ranked candidates* of a good-general favouring. The shared-demand theorem uses value-dependence, realization and irreflexivity of a favouring to get two distinct stand-ins. So the brief's question, the bare plurality of what could have existed, has **no favouring-free formal treatment** (grep for favouring-free or modal-plurality work found none).
2. I expect bare modal plurality to be *weaker* for the personal side than the favouring version. Reasons:
   - (a) H1's finding E1 (truths without items) is harmless against favouring, since favouring needs distinct items. Against bare possibility it may be a full answer: one nature, or one power whose range is fixed by the creatures' own compossibility, can make every "x could exist" true with one stand-in.
   - (b) For bare possibility, horn 1 (Platonist propositions or essences co-necessary with an impersonal root) loses the price lane C charged at `65805e5a`. That price was "no *own favouring* has an independent stand-in". Nothing analogous is registered for possibility. Absent an inclusive-ultimacy premise, which is unregistered and the very thing in dispute, Platonism plus an impersonal root looks coherent.
   - (c) The triangle finding already says that correctness needs no intellect.
3. Where the personal side may regain ground, the strongest candidates are these:
   - (i) **The determinacy of the range.** Something must fix *which* non-present creatures are possible, and that x is possible while z is impossible. This is an asymmetric contrast. By the logic of `28f1b4f2`'s symmetry law it cannot be grounded by an undifferentiated item, so it needs determinate contents somewhere: in the root, independent, or nowhere.
   - (ii) **The structure of the possibility space.** It is compositional, Boolean and generative: joint compossibility, negation, unbounded recombination from a finite basis. This might be a mark of representational content that a manifestation profile lacks. Untested.
   - (iii) **H1's open tests 6 and 7**, which bear directly on whether A4's "template" is aboutness under another name.
4. Net provisional view, before any new work: the bridge from "simple, necessary ground of all possibilities" to intellect is at best at the same parity H1 recorded, and probably weaker once Platonism is unpriced. The discriminating question is **not** "can possibilities exist unthought". It is whether the determinate content of non-actual possibilities can be located in a simple, noncognitive, necessary root (or independently of it) without either a real plurality or a non-real plurality that is aboutness in all but name. No warrant change is claimed.

## 3. Plan (for coordinator review; nothing built yet)

1. **Favouring-free shared demand (NEW, Lean; reuses `PossibiliaContent`, `AxiarchicFoundation` stand-ins and loci, and `ImitabilityPlurality` symmetry laws).**
   - Replace the good-general favouring with a modal carrier. Some content x is possible and some z is not, both non-present, under a possibility-maker relation that factors through stand-in items.
   - Derive non-real containment at a simple root only from:
     - (a) a contrast premise: an x/z modal difference must be grounded in different stand-ins, the modal analogue of the ranking-symmetry law;
     - (b) the two locus bridges restated for possibility-makers;
     - (c) simplicity.
   - Expected outcome: the derivation succeeds *only* with (a) and a new modal locus bridge.
   - Controls to build:
     - a single-nature "truths without items" model in which everything but (a) holds;
     - a Platonist row in which only the modal locus bridge fails.
   - This shows exactly which premise carries the weight for bare possibility.
2. **Price horn 1 for possibility (NEW record and premise; reuses `65805e5a` and the unregistered inclusive reading of (b) from lane C).**
   - State the modal counterpart of `65805e5a`, "no possibility of a root-producible creature has an independent maker", and its warrant candidates: ultimacy over abstracta, the Leibniz §44 actual-ground bridge, and Kant 1763 "data" (reusing the triangle note's P).
   - Apply the negated-premise test: what discriminates Platonism plus an impersonal root from the personal root.
   - Prose plus one typed premise. No attribution (logic first).
3. **Determinacy test (NEW, Lean).** Can one power with a range fixed by "non-repugnance of terms" (navigation: Aquinas ST I q.25 a.3, which is *not* in the corpus) ground the x/z contrast without contents being anything?
   - Formalize "range determined by the contents' own consistency" and show which content carrier it presupposes.
   - This tests H1's finding E1 at the bare-modal scope.
4. **Structure-of-content discriminator (NEW, exploratory).** Specify, independently of either side, the closure properties of a possibility space: Boolean combinations, compossibility and generative recombination.
   - Test whether a noncognitive manifestation profile on one simple nature can carry them without a compositional representational system.
   - The guard: neither account is defined as a structural duplicate of the other (see §4).
5. **Continue H1 next tests 6 and 7 (CONTINUES `0d8b9153`).**
   - Test 6: counterfactual matching versus aboutness (DEF `3ece6dfe`).
   - Test 7: one human act with several non-real objects. These are the existing named discriminators and apply unchanged to bare possibility.
6. **Dictum-faithful sibling (CONTINUES `0d8b9153`, next test 4).** "Non-real items are apprehended by some apprehender" plus the root bridge. This is needed so that the bare-modal route does not rest on the bearer-indexed `cde7f1dd`, which has candidate counterinstances off the root.
7. **Reconnect (REUSES argument `c5b14912`, `419e24af`, `3a32d91c`).** Any new conclusion should target `b371638a`, `3a32d91c` or a modal sibling with a connection plan to `29818edd`. Record outcomes in a new attempt, cross-linked to `0d8b9153` and `b45aef67`, and in a new note section beside H1. Run the relocation probe and the negated-premise test before reporting.

Order: steps 1 and 2 first, since they decide whether the bare-modal question is worth pursuing beyond H1. Then 3. Steps 4–6 only if 1–3 leave a live asymmetry.

## 4. Readings and approaches to avoid
- **Re-running H1 under a new name.** A favouring-based route, or a restated recognition or cognition criterion, is "a further equivalent recognition criterion", which `b45aef67` explicitly says does not qualify.
- **Defining A4 (or a powers rival) as a structural duplicate and then reporting parity as evidence.** `6429463e` and `b45aef67` warn that this is a tie by construction.
- **"Possibility = being thought" by definition**, and Brentano's thesis as the bridge. Both are direct assumptions the rival denies; H1 rejected them.
- **Equivocation on "simple".** DEF `d6912ecb` (at most one real constituent) is not linked to SIMPLE_4 (DEF `85f7f569`) or to #2153's simplicity (gap recorded for #216). Fix one sense and register any bridge.
- **Equivocation on "possibility".** Keep apart: logical consistency, real possibility (realizability, the triangle note's Real), de re possibility of a non-actual individual, and qualitative possibility of a kind. De re possibilities of non-actual individuals add a contested haecceity or singular-content problem that should not be smuggled in.
- **Arguing from correctness of eternal truths.** This was settled as non-discriminating in the 2026-11-11 note and the triangle note; do not repeat it.
- **Induction from "every non-real item we identify is thought of".** It has the selection-effect objection (H1 E4).
- **Counting Platonism's or A4's unusualness as a price** (Substantive Objection Standard; H1 E5).
- **Treating a finite control model as a metaphysical possibility or impossibility.**
- **Source work as a prerequisite.** Logic first. Aquinas q.25 a.3 and q.15, Leibniz, Pruss and Kant are navigation only unless the coordinator selects attribution.
