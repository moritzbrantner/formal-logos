# Logic library audit (read-only)

Checkout `main` 64012e770, 2026-12-10. Nothing in the repository was edited. Counts come from a scripted import graph over all 4449 `TruthCore/**/*.lean` files and a heuristic declaration parser (namespace stack plus `def|theorem|structure|…` lines). Treat declaration counts as approximate (±a few); import edges are exact. Lake behaviour was checked with three throwaway Lake projects on the pinned toolchain v4.35.0 (see §4.1).

## 0. Bottom line

* **A small, genuinely general core exists.** It is the Kripke family: `Modal.FrameBoxCore`, `Modal.Kripke` and `Modal.Cube`, the Mathlib adapters `Modal.GraphBridge` and `Modal.Convergence`, plus `Modal.Examples` as a test. Their import closure is Mathlib-only, and the core three import nothing at all. A few other modules are also pure: `Modal.CounterfactualSelection`, `Modal.DesignatedValidity`, `Logic.FirstOrderFamily`, `Causality.StructuralCausalModel` and `Modern.Fine.PureLogicOfGround`.
* **Most of the "logic-family" wave is mixed.** This covers the #2050–#2071 wave and the earlier epistemic and research modules. Each has a general semantic core followed by case controls, certificates and corpus sense labels, or it is case research that uses a logic.
* **A separate Lake package cannot keep the `TruthCore.*` module names.** The spike reproduced this. Lake 4.35 resolves a module to the first package whose lib claims its prefix, and the root package is searched first. The root lib `TruthCore` claims every `TruthCore.*` module. So a path-dependency package that provides `TruthCore.Modal.Kripke` fails with "bad import". A separate package therefore needs a new module prefix plus permanent shim modules at the old names, because frozen Challenges import those names.
* **Recommended mechanism, step 1: a second `lean_lib` in the same package, with no files moved.** For example `[[lean_lib]] name = "TruthLogic"`, `roots = []`, `globs = [explicit module list]`, declared after `TruthCore`. Add an import-purity gate, an axiom-tier check and a library CI job. This changes no Challenge, no import line, no Comparator config and no tool. It already gives `lake build TruthLogic` as a separately built and tested target.
* **A physical `logic/` package is a later, optional step.** It touches about a dozen tools that map module to `./<path>.lean` or treat non-`TruthCore` modules as pinned externals: the axiom walker, affected-results selection, the NanoDa scope, definition-status hashing, the explorer, CI caches, worker seeding and the Comparator sandbox. Decide it only if standalone distribution is actually wanted.

## 1. Inventory and classification

Classes:

* **PURE**: closure is Mathlib/Init only, the content is general, and the module has no case premises or opaque flags. PURE-core means library material now.
* **PURE-research**: pure closure, but the declarations are research deliverables: `Certificate`/`Controls` Prop bundles, `Fin 3/4` or `Bool` countermodels, or issue-specific scopes.
* **MIXED**: a general core plus application declarations or imports.
* **APPLICATION**: case research that uses a logic. It stays in TruthCore.

Column guide:

* "Rev deps" gives direct importers as non-Results vocabulary modules / Challenges / Solutions, then the transitive importer count (all module kinds).
* "Defs" counts `corpus/definitions` records whose `lean_declaration` is in the module.
* Every module with Defs > 0 also appears in the generated `corpus/sense-inclusions.json` and `corpus/definition-status.json`.
* Result standing comes from `truth --json orphans` at this revision.

### 1.1 Modal core (Kripke family): owner's original "modal logic library" (2026-08-27, `a645a8a52`, `f7ea2f635`, `e501d5868`; FrameBoxCore split 2026-12-01, #2277 slice A)

| Module | Lines | TruthCore imports | Class | Rev deps (vocab/Chal/Sol; transitive) | Defs | Notes |
|---|---|---|---|---|---|---|
| `Modal.FrameBoxCore` | 58 | none | PURE-core | 2/0/0; 2147 | 2 (NECESSARY_17; `Frame`) | `Frame` and `FrameBox.FrameNecessaryAt` (`@[reducible, simp]`). Docstring carries the corpus sense labels NECESSARY_11/17. |
| `Modal.Kripke` | 169 | FrameBoxCore | PURE-core | 16/1/1; 2146 | 2 | `Formula` (atom, falsum, imp, box, diamond), `Valuation`, `Holds`, `Valid`, five frame conditions, K/T/D/B/4/5 validity, and frame-condition implications. No Mathlib, no classical axioms. 1850 of 3133 results reach it; 1267 of those are zero-axiom, and 257 are zero-axiom with a Mathlib-free closure. |
| `Modal.Cube` | 117 | Kripke | PURE-core | 7/0/0; 314 | 1 | `System` (15 nodes), `FrameSatisfies`, inclusion theorems. Cited by name in `specs/modal-frame-strength.toml` (`s5_implies_s4`). |
| `Modal.Examples` | 69 | Cube | PURE-core (test) | 0/0/0 | 0 | A 3-world S4 example with no importers. It is test material. |
| `Modal.GraphBridge` | 40 | Kripke + Mathlib Digraph, Quiver, `Relation` | PURE-core | 3/1/1; 218 | 1 | `toDigraph`, `ofDigraph`, `toQuiver`. Its 11 lemmas live in `Results/Modal/GraphBridge/Solution.lean`. |
| `Modal.Convergence` | 36 | GraphBridge | PURE-core | 1/1/1; 206 | 2 | `iterBox`, `iterDiamond`, `ExactPath`, `Convergent`, `convergenceFormula`. Its 10 correspondence theorems live in `Results/Modal/Convergence/Solution.lean`. |
| `Modal.StandardCorrespondenceCertificate`, `…GraphBridgeCertificate`, `…ConvergenceCertificate` | 19–41 | the above | PURE-research | 1/1/1 each | 0–1 | Prop delivery bundles for results; `transcription: assembly`. StandardCorrespondence and Convergence reach the root as `transcription_self`; GraphBridgeCertificate is unplaced. |
| `Modal.DesignatedValidity` | 64 | Kripke | PURE-core (defs only) | 1/0/0; 5 | 9 | Two-dimensional (designated/evaluation) validity notions. Its certificate (`DesignatedValidityCertificate`) imports application modules (`ActualistDomainsCertificate`, `Explanation.ActualWorldGap`). Result unplaced. |
| `Modal.AccessibilityComponents` | 31 | `Results.Modal.GraphBridge.Solution`, Mathlib | PURE-research | 0/1/1 | 2 | Strongly/weakly connected components (SCC/WCC). It imports a Solution: library lemmas are trapped in Results. Placed as diagnostic. |
| `Modal.FrameBox` | 284 | FrameBoxCore, `Causality.ModalSenseSupport`, GoedelGod (closure 155 modules) | APPLICATION | 0/1/1 | 0 | Relations between the NECESSARY senses. |

### 1.2 Modal research on collapse and frames (#261/#262, 2026-10-25)

| Module | Class | Why | Rev deps | Defs | Standing |
|---|---|---|---|---|---|
| `Modal.ResearchFixture` | APPLICATION | Modal-collapse domains (`MC`, `Domain` over `GoedelGod.MProp`). Imports `Logic.ExcludedMiddle` and `Modern.Hume.Conceivability`. | 2/0/0; 354 | 5 | 1 unplaced |
| `Modal.ResearchFinite` | MIXED | General: `Model` (finite lists), `eval` (Boolean evaluator), and `eval = Holds` correctness. Application: imports ResearchFixture for `Domain`/`MC`. | 5/1/1; 121 | 2 | |
| `Modal.KResearch`, `TResearch`, `BResearch`, `S4Research`, `S5Research`, `DResearch.*` | APPLICATION | Collapse laws per system, with Hume `Contingent` and the root world. | 0–4 vocab, 1–6 Chal each | 1–6 each | mostly unplaced; 1–2 diagnostic each |

### 1.3 Deontic, conditional, agency, temporal

| Module | Lines | Imports | Class | General decls | Application decls | Rev deps | Defs | Standing |
|---|---|---|---|---|---|---|---|---|
| `Modal.DeonticFutureBoundary` (2026-10-28) | 59 | Kripke | MIXED-lite | `Ought`, `Can`, `compatibility` (ought-implies-can ↔ overlap) | `goal`/`ideal`/`broad`/`blocked` Bool frames, `Certificate`; Carneades/Kant prose | 3/1/1; 155 | 2 | unplaced |
| `Modal.CounterfactualSelection` (#2052/#2089, 2026-11-26) | 149 | Kripke + Mathlib Set/Order | PURE-core | `Selector`, `Would`, Success/Centered/NormalFirst, accessible/single/least selections, `LewisWould`, `lewis_iff_least_of_hasSelection` | none (`Classical.em` in one proof) | 3/0/0; 20 | 1 | no own result |
| `Modal.RetainedDuty` (+`Local`) | 168 | `Results.Modal.DeonticFutureBoundary.Solution`, `Logic.Configuration` | APPLICATION | | the #1035 crash case, stage readings | 2/1/1 | 3 | 9 unplaced |
| `Modal.DyadicDeontic` (#2060, 2026-11-29) | 407 | CounterfactualSelection, RetainedDuty, Mathlib | MIXED | lines ~1–130: `Ideality`, `COught`, `COughtDefined`, `CPerm`, `FreeChoice`, `ordering`, `reduction`, `contextFrame`, `NormProfile`/`ProTanto`/`AllThings`/`Binding` | lines ~131–407: Chisholm, retained-duty and contrary-assertion exception models, `CoreLaws`/`Controls`/`RetainedApplication`/`ExceptionBoundary`; CONDITIONAL_OBLIGATION_n labels | 0/1/1; 4 | 14 | 3 planned, 1 diagnostic |
| `Modal.ChoiceContext` (2026-10-28) | 74 | SelectedEffectBridge → … → `German.Kant.CosmologicalInference` | APPLICATION | | a stipulated free-will decision table | 2/1/1 | 4 | unplaced |
| `Modal.STIT` (#2059/#2090, 2026-11-26) | 108 | ChoiceContext, DeonticFutureBoundary, Mathlib Setoid | MIXED | `BranchingFrame`, `Necessary`, `Cstit`, `Dstit`, `Independent`, `NoChoiceBetweenUndivided`, cstit laws, `historical`, `CanEnsure`, `ought_can_iff`, `dstit_of_canEnsure_not` | `choiceContext_settled` (the only use of ChoiceContext; it pulls in the Kant chain) | 3/0/0; 126 | 1 | no own result |
| `Modal.TemporalHistory` (2026-10-28) | 37 | Kant `Ontic`, Mathlib order | MIXED | `History`, `EverlastingAt`, `BeginsAt` | it is built on `Kant.CosmologicalInference.Ontic` (frame + `ExistsAt` + `Causes`) | 9/0/0; 694 | 3 | — |

The temporal history also carries the shared causality frame: `Causality.Frame.CausalityFrame.history : TemporalHistory.History`.

### 1.4 Epistemic, doxastic, justification (2026-10-28 → 2026-11-29)

| Module | Lines | Imports | Class | General | Application | Rev deps | Defs | Standing |
|---|---|---|---|---|---|---|---|---|
| `Logic.JustificationIntrospection` | 51 | Kripke | PURE-research | `Knows` (via `Holds … .box`) | `IntrospectionTransfer`/`…Boundary` Prop bundles | 4/1/1; 85 | 2 | diagnostic |
| `Logic.FitchKnowability` (#1053) | 130 | JustificationIntrospection | PURE-research | `Context`, `Moore`, `PossibleKnown`, laws, `RestrictedKnowability` | `AtomInvariant` controls | 2/1/1; 25 | 3 | 6 unplaced |
| `Logic.KnowabilityCompatibility` | 92 | FitchKnowability | PURE-research | `relationalContext`, `Included` | `Fin 4` survivors | 1/2/1 | 1 | 3 unplaced, 1 diagnostic |
| `Logic.IntuitionisticKnowability` (#1065) | 115 | KnowabilityCompatibility, Mathlib `UpperSet` (Heyting) | PURE-research | Heyting contents on `(UpperSet W)ᵒᵈ` | everything is fixed to `Fin 3` | 0/1/1 | 2 | 2 unplaced |
| `Logic.CommonKnowerScopes` | 51 | none | APPLICATION | | CC100 item 124 scopes | 1/0/0 | 2 | — |
| `Logic.DistributedKnowledge` | 99 | FitchKnowability, CommonKnowerScopes | MIXED | `Known` (∃ agent, time) | scope theorems tied to CommonKnowerScopes | 1/0/0 | 0 | — |
| `Logic.Doxastic` (#2057/#2102, 2026-11-27) | 228 | Cube, DistributedKnowledge, `BeliefReasonWitness`, `AssertionRetorsion` (closure includes EpistemicAuthority, CogitoSubject, ExcludedMiddle) | MIXED | `Context`, `Believes`/`Withholds` (via `Holds`), KD45 laws, `fixed`, `biased` controls | `distributedKnownImpliesBelieved`, Moore-assertion theorems using `AssertionRetorsion.AssertedContentIsBelieved`, `beliefInJustificationControl` (BeliefReasonWitness). Uses `Classical.byContradiction` without Mathlib (see §5). | 3/0/0; 14 | 1 | — |
| `Logic.JustificationLogic` (#2054, 2026-11-29) | 503 | Doxastic | MIXED | lines ~1–235: `Term`, `Formula`, `Model`, `Sat`, `ConstSpec`, `JModel`, `Proves` (Hilbert-style), `soundness`, `factive_of_reflexive`, `introspection_sound`, `Generated`/`generatedModel`/`generated_least` | lines ~239–503: evidence nihilism, `EvidenceReasonBridge`, `W3`/Bool controls, `ThreeCases`, `F6Boundary`, `Certificate`, EVIDENCE_FOR_BELIEF_1 | 0/1/1 | 2 | diagnostic |

### 1.5 Truth, negation, many-valued/paraconsistent, intuitionistic, excluded middle

| Module | Imports | Class | Notes | Rev deps | Defs | Standing |
|---|---|---|---|---|---|---|
| `Logic.PluralClosureBoundary` (#1084, K3/LP) | none | PURE-research | Fixed two-atom language and `Value := Bool × Bool`. It says itself "not a new general proof platform". The only many-valued code in the repo. | 0/1/1 | 3 | unplaced |
| `Logic.TruthPilot`, `TruthComposition`, `TruthNontriviality` | TruthPilot ← Relativism ← SelfApplication | APPLICATION | The objective-truth floor; STMT references. | TruthPilot 3/10/10 | 8, –, 6 | 14 + 3 unplaced |
| `Logic.NegationGapGlut` (2026-12-10) | TruthPilot, TruthNontriviality | APPLICATION | NEGATION_1/2 senses and the floor's rivals; the general `ExpressedNegation` structure is sense-tagged. | 0/1/1 | 2 | planned |
| `Logic.ExcludedMiddle` (#167) | none | APPLICATION | Case floor (`STMT-EXCLUDED-MIDDLE`). Very widely used as a hypothesis (72/49/47 direct, 2388 transitive). | | 3 | — |
| `English.Iemhoff.Intuitionism`, `Comparison.ExcludedMiddle` | | APPLICATION | sourced readings and comparison | | | |
| `Logic.Verificationism` (+Model, NegationClosure, Proposal) | none (base) | PURE-research / APPLICATION | General `Language` structure (sentences, worlds, classical connectives) inside the verificationism self-refutation work. | | | |

### 1.6 First-order, ground/hyperintensional, causal models, planning semantics

| Module | Imports | Class | Notes | Rev deps | Defs | Standing |
|---|---|---|---|---|---|---|
| `Logic.FirstOrderFamily` (#2056) | Mathlib ModelTheory only | PURE-core | `Independent`, `not_models_of_independent`, `independent_of_models` reuse Mathlib's satisfiability and compactness. `relLanguage`, `RelCarrier` and the irreflexive/transitive/source sentences are general. Exemplary Mathlib reuse. | 1/0/0 | 2 | — |
| `Logic.QuantifierShift` | none | APPLICATION | the *tertia via* principle (2 Props) | 0/1/1 | 0 | unplaced |
| `Modern.Fine.PureLogicOfGround` (#348) | Mathlib only | PURE (sourced) | Fine's PLG calculus (`Sequent`, `Derivable`). Source-hierarchy namespace, source ID in its prose; `PlgDerivedRules` and similar are research Props. | 2/3/2; 285 | 2 | 3 unplaced |
| `Models.HyperintensionalExistence`, `Models.SelectedPlgNegations` (#2058/#2087) | 131-module closure, Solutions | APPLICATION | | | | |
| `Causality.StructuralCausalModel` (#2053/#2091) | Mathlib Digraph, PMF | PURE-core (causal modelling, logic-adjacent) | `Model`, `intervene`, `solve`, unique solution, response lemmas | 3/0/0 | 0 | — |
| `Metaethics.PlanStateEmbedding` (#185) | Mathlib Set | PURE-research | expressivist planning semantics | 0/1/1 | 5 | — |

### 1.7 General vocabulary buried in source-attributed modules (MIXED)

| Module | General part | Application part | Reach |
|---|---|---|---|
| `Isabelle.AFP.GoedelGod` | Shallow modal embedding: `MProp`, `Property`, `Box` (stated via `FrameNecessaryAt`), `Dia`, `MValid`, `LeibnizEqual` | Scott's argument (`GodLike`, `Essence`, `NecessaryExistence`, …) | 12/12/11 direct, 539 transitive. Its `MProp`/`Box`/`Dia` are used as generic vocabulary by 41 vocabulary and 93 Results modules. 10 Defs; NECESSARY_8/10/17. |
| `German.Kant.CosmologicalInference` | `Ontic` (frame + world-relative `ExistsAt` + `Causes`), `NecessaryAt`, `ContingentAt` | Kant reconstructions | 35 direct importers. It carries `TemporalHistory` and through it `Causality.Frame` (the shared causality frame). |

### 1.8 Out of scope, listed for completeness

* **Mathematics, not logic families.** These are PURE but are probability or order: `Logic.FiniteValidationLogic`, `ThresholdBelief`, `CarrierProbability`, `EpistemicAccuracy`, `MaximumOrder`, `Modal.ProbabilityUnderdetermination` (Kripke + CarrierProbability).
* **Corpus infrastructure.** `Logic.StrengthComparison` and `Strength/*` (`ComparisonSpec`) are read by the `truth strength` tooling; they are not a logic.
* **Families not yet implemented.** Issues #2061 (dynamic epistemic logic), #2062 (AGM), #2063 (free logic), #2064 (nonmonotonic), #2065 (argumentation), #2068 (CTL), #2069 (LTL), #2070 (relevant), #2071 (LP paraconsistent) and #2055 (SAT) are open. There is no provability logic, no LTL/CTL and no Hilbert calculus for modal K.

### 1.9 The owner's logic-family work, from history

| Date | Work |
|---|---|
| 2026-08-27 | Kripke core, modal cube, examples, "Expose modal logic library" |
| 2026-10-25 | Research fixtures, K/T/B/S4/S5 collapse experiments (#261, #262) |
| 2026-10-28 | GraphBridge, Convergence, StandardCorrespondence, DeonticFutureBoundary, TemporalHistory, ChoiceContext, JustificationIntrospection |
| 2026-11-06 | DesignatedValidity (#1049), Fitch (#1053), IntuitionisticKnowability (#1065), PluralClosureBoundary (#1084), FiniteValidationLogic (#1066) |
| 2026-11-09 | DistributedKnowledge, CommonKnowerScopes |
| 2026-11-26 to 2026-11-29 | The P1 logic-family wave: counterfactual #2052/#2089, SCM #2053/#2091, justification #2054, model theory #2056, KD45 #2057/#2102, hyperintensional #2058/#2087, STIT #2059/#2090, dyadic deontic #2060 |
| 2026-12-01 | FrameBoxCore split (#2277) |
| 2026-12-10 | NegationGapGlut |

## 2. Classification summary

* **PURE-core.** Ready now; closure is Mathlib/Init only:
  * `Modal.FrameBoxCore`, `Modal.Kripke`, `Modal.Cube` (Mathlib-free, zero-axiom-capable)
  * `Modal.GraphBridge`, `Modal.Convergence` (Mathlib)
  * `Modal.Examples` (test)
  * `Modal.CounterfactualSelection`, `Modal.DesignatedValidity`, `Logic.FirstOrderFamily`, `Causality.StructuralCausalModel`
  * `Modern.Fine.PureLogicOfGround` (sourced; namespace question)
* **PURE-research.** Pure closure, research-shaped; stays, or only its general defs are lifted later:
  * the three Modal certificates, `Modal.AccessibilityComponents`
  * `Logic.JustificationIntrospection`, `FitchKnowability`, `KnowabilityCompatibility`, `IntuitionisticKnowability`
  * `Logic.PluralClosureBoundary`, `Metaethics.PlanStateEmbedding`, `Logic.Verificationism`
* **MIXED:**
  * `Modal.STIT`, `Modal.DyadicDeontic`, `Modal.DeonticFutureBoundary`, `Modal.ResearchFinite`, `Modal.TemporalHistory`
  * `Logic.Doxastic`, `Logic.JustificationLogic`, `Logic.DistributedKnowledge`
  * `Isabelle.AFP.GoedelGod` (shallow embedding), `German.Kant.CosmologicalInference` (`Ontic`)
* **APPLICATION:**
  * `Modal.ResearchFixture`, `K/T/B/S4/S5/DResearch`, `ChoiceContext`, `RetainedDuty(+Local)`, `FrameBox`, `ProbabilityUnderdetermination`, `FiniteHitting`, and every other `Modal.*` case module
  * `Logic.TruthPilot`, `TruthComposition`, `TruthNontriviality`, `NegationGapGlut`, `ExcludedMiddle`, `CommonKnowerScopes`, `QuantifierShift`, and the rest of `Logic.*` (reasons, cogito, retorsion, regress, scientism, …)
  * `English.Iemhoff.Intuitionism`, `Comparison.ExcludedMiddle`, `Models.HyperintensionalExistence`

## 3. Dependency graph among PURE/MIXED modules

```
FrameBoxCore ← Kripke ← { Cube, GraphBridge, StandardCorrespondenceCertificate, DesignatedValidity,
                          DeonticFutureBoundary, CounterfactualSelection, JustificationIntrospection,
                          [GoedelGod], [Kant.CosmologicalInference], [ProbabilityUnderdetermination] }
Cube ← { Examples, Doxastic, S4Research, S5Research, [NecessaryIfExistent] }
GraphBridge ← { Convergence ← ConvergenceCertificate, GraphBridgeCertificate,
                (Results.GraphBridge.Solution ← AccessibilityComponents) }
JustificationIntrospection ← FitchKnowability ← KnowabilityCompatibility ← IntuitionisticKnowability
FitchKnowability + [CommonKnowerScopes] ← DistributedKnowledge
Cube + DistributedKnowledge + [BeliefReasonWitness, AssertionRetorsion] ← Doxastic ← JustificationLogic
DeonticFutureBoundary + [ChoiceContext → SelectedEffectBridge → … → Kant] ← STIT
DeonticFutureBoundary ← (Results Solution) ← [RetainedDuty] + CounterfactualSelection ← DyadicDeontic
[GoedelGod, ExcludedMiddle, Hume] ← [ResearchFixture] ← ResearchFinite ← K/D Research ← T/B/S4/S5 Research
[Kant.Ontic] ← TemporalHistory ← Causality.Frame (shared causality frame)
standalone pure: FirstOrderFamily, PluralClosureBoundary, PureLogicOfGround, StructuralCausalModel,
                 CommonKnowerScopes, ExcludedMiddle, QuantifierShift
```

Brackets mark application imports. The pure core is a downward-closed set, so it can be carved out without touching anything above it.

**References that bind names.** Moving a module or renaming a declaration would break these:

* `corpus/definitions/*.lean_declaration`: 2 for FrameBoxCore (NECESSARY_17 `FrameNecessaryAt`, `Frame`), 9 for DesignatedValidity, 14 for DyadicDeontic.
* Disambiguation senses: `necessary.json` and others.
* Generated caches: `sense-inclusions.json` and `definition-status.json`. They contain the dependency closures; `TruthCore.Modal.Frame.access` appears 934 times.
* Specs that cite library theorems by name, for example `specs/modal-frame-strength.toml` ("applies TruthCore.Modal.s5_implies_s4").
* Challenges that `import` the module names directly: Kripke, GraphBridge, Convergence and the three certificates have one each. 751 Challenges reach Kripke transitively.

Comparator configs reference only `TruthCore.Results.*` modules and theorems, so they are untouched by any vocabulary move.

**Axioms.**

* The core (FrameBoxCore, Kripke, Cube, Convergence, DesignatedValidity, DeonticFutureBoundary, the epistemic research chain, PluralClosureBoundary, JustificationLogic core) uses no Mathlib and no classical reasoning.
* `Classical.em` / `byContradiction` appear in CounterfactualSelection (Mathlib), DyadicDeontic (`open Classical`, Mathlib) and Doxastic (core Lean, no Mathlib).
* No `propext` is used explicitly anywhere in the set.

## 4. Move impact and mechanism

### 4.1 What Lake 4.35 allows (spike, throwaway projects)

| Mechanism | Result |
|---|---|
| (A′) Second `lean_lib` in the same package, files in place: `roots = []`, `globs = ["Foo.Bar"]` | Builds. `lake build FooLogic` builds only that lib and its imports. Lake does **not** stop a lib module from importing a module of the other lib (verified), so purity needs a gate. |
| (A) Second `lean_lib` with `srcDir = "logic"`, same module names | Builds **only if declared after** the main lib: `Package.findModule?` uses `findSomeRev?` over libs. Declared first, the build fails. |
| (B) Separate path package providing `Foo.Bar` while the root lib has root `Foo` | **Fails** ("bad import"). `Workspace.findModule?` searches the root package first, and the root lib's prefix claims every `Foo.*` module. A name-preserving separate package is impossible while `TruthCore` remains the root lib's prefix. |
| (C) Separate path package with a new prefix (`Logos.Bar`), shim `Foo/Bar.lean := import Logos.Bar`, declaration names unchanged | Builds. Output goes to `logic/.lake/build`. Standalone `cd logic && lake build` cannot see TruthCore, so purity is enforced physically. |

### 4.2 What each option touches

None of the four options changes frozen Challenge text, the Comparator configs or corpus names. They differ as follows.

* **(A′) virtual library:**
  * Changes `lakefile.toml` (one lib block).
  * Adds a new purity gate script, for example: every module in the glob list imports only Mathlib, Init, Std or list members.
  * Adds a CI job: `lake build TruthLogic`, the purity gate, and a per-module axiom tier.
  * Adds docs: an AGENTS.md lane note and a decision record.
  * Changes no tool and no cache. The scoped NanoDa check still covers these modules because their names are `TruthCore.*`. Changing the owning lib could trigger one full rebuild if lib-specific options are added; with none added, no change is expected.
* **(A) physical `logic/` directory, same package:** every module→path consumer must learn a second root:
  * `scripts/corpus_records.py` (`module_path`, `imports_mathlib`: the axiom-policy walker)
  * `scripts/affected_results.py` (`changed_module` only knows `TruthCore/`. A `logic/*.lean` change becomes "unknown", which selects all 3133 results on every library PR.)
  * `scripts/root_imports.py` (aggregators; moved modules leave `Imports/Modal.lean`)
  * `truth/src` `check.rs`, `context.rs`, `definition_status.rs`, `orphans.rs`, `inversion.rs`, `issues.rs`, `prove_sweep.rs`, `bind_check.rs`
  * the explorer, `apps/corpus-explorer/src/lib/lean-source.ts`, which walks `TruthCore/`
  * the lean-setup cache key (`hashFiles('TruthCore/**/*.lean')`)
  * the orphans transcription heuristics, which read Lean files: a missing file could flip placement and trip the `placement_lost` gate
  * Build output stays in `.lake/build`, so Comparator, NanoDa and worker seeding are unaffected.
* **(C) separate package with a new prefix.** Everything listed for (A), plus:
  * Non-`TruthCore` modules are treated as pinned externals in several places. `definition_status`, `bind_types`, `strength`, `structure` and `configuration_explorer` hash only `lean-toolchain` + `lake-manifest.json`. A path dependency does not change the manifest, so **library edits would silently not invalidate caches**.
  * The NanoDa scoped list (`scripts/TruthCoreConstants.lean`) keeps only `TruthCore.*` modules. The full NanoDa check is keyed on pins, so **unused library declarations would never be checked per change**.
  * The `imports_mathlib` walker stops at the non-`TruthCore` shim target. **Results that reach Mathlib only via a library module would be judged Mathlib-free, and `truth check` would reject their three permitted axioms.**
  * `logic/.lake/build` needs CI caching and `prepare-worker.py` seeding (currently only `.lake/build`).
  * The Comparator sandbox (`verifier/src/main.rs` `sandbox`) mounts the project read-only and only `.lake` writable. Lake could not rebuild `logic/.lake` inside the sandbox.
  * Mathlib is pinned twice (the root manifest and `logic/lake-manifest.json`) and must agree; Renovate must handle both.
  * Shims at the old module names must stay for as long as any frozen Challenge imports them, which is forever.
  * Declarations keep `TruthCore.*` namespaces inside a non-TruthCore package. Renaming them later breaks Challenges and corpus names; deprecated aliases only help code, not elaborated Challenge types.
* **Re-export shims versus keeping names.** Shims are needed only in (C). In (A′)/(A) module and declaration names are unchanged.

**Recommendation.** Take (A′) now. It meets "built, tested and verified separately" (own target, own CI job, own gates) at near-zero risk. Revisit (C) only if the library must be consumed outside this repository; budget for the tooling list above in that case. Skip (B), which is impossible, and (A), which costs most of the tooling work of (C) without its physical isolation.

## 5. Library-standard quality check (PURE set)

**Generality.**

* Universes are inconsistent. Kripke/Cube/GraphBridge use `Type u`; `DesignatedValidity`, `DeonticFutureBoundary`, `FitchKnowability`, `STIT` and `Doxastic` fix `W : Type`.
* Many "logic" modules are finite controls (`Fin 3`, `Fin 4`, `Bool`) plus `def Certificate : Prop := … ∧ …` bundles proved in `Results/*/Solution.lean`. That is a corpus idiom, not library API.
* The substantive general theorems often live in Results Solutions: T/D correspondence `t_iff_reflexive`/`d_iff_serial`, the 11 GraphBridge lemmas, the 10 Convergence correspondences. Vocabulary modules then import Solutions: `AccessibilityComponents` imports `Results.Modal.GraphBridge.Solution`, and 94 non-Results modules import Results modules overall.

**Documentation.**

* `Kripke.lean` and `Cube.lean` have no module docstring.
* Docstrings elsewhere carry issue numbers (#1049, #2060), corpus sense labels (NECESSARY_11/17, CONDITIONAL_OBLIGATION_n, NEGATION_n, EVIDENCE_FOR_BELIEF_1), source navigation (Carneades videos, SEP) and analyst caveats. That belongs in corpus records, not neutral library docs.
* `Formula.conj` is defined classically (`neg (imp φ (neg ψ))`). Over Prop, `Holds (conj φ ψ)` is not constructively equivalent to `Holds φ ∧ Holds ψ`. The language has no `and`, `or` or `top`, and there are no `Holds` simp lemmas.
* There is no proof system or soundness for modal K/S5. Only frame validity and correspondence exist; JustificationLogic is the only Hilbert-style calculus with soundness.

**Duplicated notions across families.**

* **Box clause.** `FrameNecessaryAt` is the declared standard (the FrameBoxCore docstring says new declarations should use it, not the unfolded clause). Restated copies:
  * `DeonticFutureBoundary.Ought` (identical clause)
  * `Kant.NecessaryAt` (de re)
  * `STIT.Cstit` (setoid cell)
* **Diamond clause:**
  * `Holds .diamond`
  * `GoedelGod.Dia`
  * `DeonticFutureBoundary.Can`
  * `CounterfactualSelection.NormallyPossible`
* **Proposition encodings:**
  * `W → Prop` (Kripke valuations, `GoedelGod.MProp`, Fitch contents)
  * `Set W` (CounterfactualSelection, DyadicDeontic)
  * deep `Formula` (Kripke)
  * `(UpperSet W)ᵒᵈ` (intuitionistic)
* **Shallow modal embedding** (`MProp`/`Box`/`Dia`/`MValid`) lives in the source-attributed `Isabelle.AFP.GoedelGod` and is used generically by 41 + 93 modules.
* **Varying-domain modal model** (`Ontic`) lives in `German.Kant.CosmologicalInference` and carries `TemporalHistory` and the shared `CausalityFrame`.
* **Object languages, all separate:**
  * `Modal.Formula`
  * `JustificationLogic.Formula`, with its own atom/falsum/imp instead of extending `Modal.Formula`
  * `PluralClosureBoundary.Formula` (two Bool atoms)
  * `PlanStateEmbedding.Sentence`
  * `TruthPilot.Sentence`
  * `Verificationism.Language` (semantic)
  * `PhysicalSpecificationPaths.PathFormula` (on Mathlib FO, which is good)
* **Truth-value and negation encodings, with no shared many-valued core:**
  * `PluralClosureBoundary.Value := Bool × Bool` (K3/LP via admissibility)
  * `NegationGapGlut.ExpressedNegation`
  * Verificationism/ReflectiveCoherence semantics, which require Lean negation
  * TruthPilot profiles
  * Mathlib Heyting (intuitionistic)

**Hand-rolled substitutes for Mathlib.**

* Kripke's `Reflexive`/`Symmetric`/`Transitive` are defined on `Frame`. Mathlib expresses these with relation classes (`Std.Refl`, `IsTrans`, `Symmetric` in `Order/Defs/Unbundled`) and has no Euclidean or serial notion. The Mathlib-free tier justifies hand-rolling, but the reason is not stated in the file (invariant 16's last sentence asks for it). No bridge lemmas to Mathlib's classes exist; GraphBridge does this only for Digraph/Quiver/`ReflTransGen`.
* Good reuse to keep as the model: `FirstOrderFamily` (Mathlib ModelTheory), `IntuitionisticKnowability` (Mathlib Heyting), `GraphBridge`/`Convergence` (Quiver paths), `StructuralCausalModel` (Digraph, WellFounded).

**Axiom discipline.**

* `Doxastic` uses `Classical.byContradiction` in a Mathlib-free module. Its future results cannot stay zero-axiom.
* 257 zero-axiom results have a Mathlib-free closure through Kripke. A library edit that adds any Mathlib import to FrameBoxCore, Kripke or Cube would let about 1850 dependents permit the classical three. Those results do not lose zero-axiom status by itself, but the policy distinction would erode. The library needs an explicit Mathlib-free tier.

## 6. Proposed first PR and the stepwise plan for MIXED modules

**First PR, mechanism only, no file moves.**

* `lakefile.toml`: add `[[lean_lib]] name = "TruthLogic"`, `roots = []`, after `TruthCore`. Its globs are `TruthCore.Modal.FrameBoxCore`, `TruthCore.Modal.Kripke`, `TruthCore.Modal.Cube`, `TruthCore.Modal.GraphBridge`, `TruthCore.Modal.Convergence` and `TruthCore.Modal.Examples` (as test).
* Add a purity gate, for example `scripts/logic_library.py check`: closure ⊆ list ∪ {Mathlib, Init, Std}.
* Add an axiom-tier gate: Mathlib-free modules stay Mathlib-free, and `#print axioms` on each library declaration is empty for the Mathlib-free tier and within the three for the rest.
* Add a CI job: `lake build TruthLogic` plus the gates.
* Add a decision record and an AGENTS.md lane line.
* Nothing changes for Challenges, imports, aggregators, Comparator, NanoDa or tooling.
* Optional in the same PR, as a pure addition: a module docstring for `Kripke`/`Cube` and the stated reason for the hand-rolled frame conditions.

**Wave 2 (pure additions, no splits):**

* `Modal.CounterfactualSelection`, `Logic.FirstOrderFamily`, `Modal.DesignatedValidity`, `Causality.StructuralCausalModel` (if SCMs count as in scope)
* Lift Results-held general theorems into the library under new names; Solutions keep their theorem names and become `exact Lib.lemma`. This covers T/D correspondence, the GraphBridge lemmas and Convergence correspondences, and frees `AccessibilityComponents` from importing a Solution. It needs the transcription-classification ruling in §7.

**MIXED modules: split on touch.** Use the #2277 FrameBoxCore pattern: extract the general core into a new `…Core` module that the old module `public import`s. Declaration names stay unchanged; the old module name keeps exporting everything frozen Challenges use; the old module becomes the application module.

1. **STIT.** The core (all but `choiceContext_settled`) goes to `Modal.STITCore` (imports DeonticFutureBoundary core + Mathlib Setoid). First `DeonticFutureBoundary` splits into `Ought`/`Can`/`compatibility` versus Certificate and controls.
2. **DyadicDeontic.** Lines ~1–130 go to `Modal.DyadicDeonticCore` (imports CounterfactualSelection only). Chisholm, retained-duty and exception content stays.
3. **Doxastic.** `Context`, `Believes`/`Withholds` and the KD45 laws go to `Logic.DoxasticCore` (Kripke + Cube). The bridges to DistributedKnowledge, AssertionRetorsion and BeliefReasonWitness stay. Then **JustificationLogic** lines ~1–235 go to `Logic.JustificationLogicCore`, which needs only Kripke, not Doxastic.
4. **ResearchFinite.** `Model`, `eval` and the `eval`/`Holds` correctness proof go to the library (a finite model checker). `Domain` and `MC` stay.
5. **GoedelGod.** `MProp`, `Box`, `Dia`, `MValid` and `LeibnizEqual` move to a library shallow-embedding module, so 134 modules stop depending on a source module for generic vocabulary. GoedelGod keeps its own declaration names through the re-export.
6. **Kant `Ontic`.** The varying-domain frame + `ExistsAt` part moves to the library. `Causes` is case vocabulary: decide whether `Ontic` splits or the library gets its own `VaryingDomainFrame` with an adapter (shared-frame direction #1784). Then `TemporalHistory` can join.
7. **Epistemic research chain** (JustificationIntrospection, Fitch, KnowabilityCompatibility, Intuitionistic, DistributedKnowledge). Lift only `Knows`, `Context`, `Moore` and `Known` when a consumer needs them. The finite survivors stay.
8. **PluralClosureBoundary, Verificationism `Language`.** Lift only when #2071 (LP) or #2070 (relevant logic) build a general propositional and many-valued core. Then unify `Value`, `ExpressedNegation` and the `Language` structures on it.

Each step is name-preserving. Before a split, check that every Challenge importing the old module still sees every declaration it uses through the old module's `public import` of the core.

## 7. Points the owner decision record must settle

1. **Standing under "Connect every library to the case"** (decision 2026-11-07-02, which arose from exactly this modal library):
   * Is a library declaration that is not registered as a result exempt from rules 1–2 (name a root-route target), or does each library PR need a named consumer?
   * Proposed: library growth **only on case demand**. Each addition cites the consumer brief or result that needs it, or is an API completion of an existing consumed notion.
2. **Library theorems versus the result gates.** The orphans and placement gates judge results, not declarations. Decide whether:
   * (a) library theorems stay outside the corpus, verified by the build, axiom and NanoDa checks only;
   * (b) existing pure results (StandardCorrespondence, GraphBridge, Convergence, DeonticFutureBoundary, Fitch ×6, PLG ×3, …, many unplaced) stay as backlog, are re-placed as diagnostics, or are superseded once proved in the library;
   * (c) a Solution that is `exact Lib.theorem` counts as substantive or as transcription/assembly (invariant 16 concerns applying a premise, not a library theorem). This decides whether lifting proofs changes `truth orphans` provenance.
3. **Senses and definitions.**
   * May corpus `lean_declaration` and sense `lean_parameters` point into the library? (They already do: NECESSARY_17 → `FrameNecessaryAt`.)
   * Library docstrings become neutral (no NECESSARY_n, issue numbers or source navigation); sense tags stay authored in the corpus.
   * Do consequential library definitions that a sense binds to need the independent semantic challenge?
4. **Stability and versioning.**
   * There is no separate versioning inside the monorepo.
   * Any declaration reachable from a frozen Challenge, a corpus record or a spec is frozen in name and type forever. Changes mean new names; deprecation is additive only.
   * Physical package plus shims (option C) is deferred until there is an external consumer.
5. **Axiom tiers.**
   * Name the Mathlib-free, zero-axiom tier (FrameBoxCore, Kripke, Cube, …) and forbid adding Mathlib imports to it.
   * The Mathlib tier may use the three axioms.
   * Duper is never a library dependency.
   * Whether `Doxastic`-style classical reasoning without Mathlib is acceptable.
6. **Dependency direction and gate.** The library imports only Mathlib, Init and Std and itself, never TruthCore application modules or Results. State who runs the purity gate and that it is required in `scripts/preflight.sh`.
7. **Ownership and review.**
   * Lane: Lane C today owns `Modal/` and `Logic/`. Either declare a library lane or keep it under Lane C as single writer.
   * Who does the "Mathlib-style API review": owner, a designated reviewer role, or a checklist covering naming, universes, docstrings, simp normal forms, no Certificate idiom, generality and Mathlib reuse.
   * Is the automated `@codex review` enough for pure-math additions?
8. **Scope.**
   * Logic families only, or also causal-model, probability and order mathematics (SCM, FiniteValidationLogic, CarrierProbability, ThresholdBelief)?
   * Do source-attributed calculi (Fine's PLG) belong in the library or stay in the source hierarchy?
9. **Hand-rolled versus Mathlib notions.** Require stated reasons (invariant 16) and bridge lemmas to Mathlib's relation classes in the Mathlib tier.
10. **Unifying duplicates.** Decide whether the library adopts one proposition encoding (`W → Prop` versus `Set W`), one box/diamond (`FrameNecessaryAt` and its dual) and one propositional syntax for new families. Decide whether existing duplicates migrate on touch (scout's rule) or stay, and how this interacts with frozen Challenges, which fix existing names and types.

## Appendix: method limits

* Declaration counts come from a regex parser. Docstring lines that start with "theorem" were filtered by requiring a namespaced name.
* Rev-dep counts are exact for imports.
* Corpus reference counts are file counts of exact quoted names.
* Orphans standing is from `truth --json orphans` at this revision.
* The spike used toy modules (`Foo.Bar`), not this repository's lakefile. The Lake source cited is `Lake/Config/Module.lean` (`Package.findModule?` = `leanLibs.findSomeRev?`) and `Lake/Config/Workspace.lean` (`findModule?` = `packages.findSome?`, root first).
