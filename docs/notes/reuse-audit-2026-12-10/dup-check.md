# Reuse audit: three 2026-11-29 #2145-program modules

Read-only audit at `main` 64012e770. The modules are ActualizationConstituency (#2250), SuppliedInference (#2258) and FunctionHistory (#2261).

## 0. Correction to the premise ("they import no earlier program module")

This is false for ActualizationConstituency.

- **ActualizationConstituency** imports `Causality.IntentionalUnity`, the #2192 module (2026-11-28) under #2187, which is itself under #2145. The transitive import closure has 347 modules. It includes ImitabilityPlurality, ImitabilityGrounding, PossibiliaContent, AxiarchicGuidance, AxiarchicFoundation, ImpersonalFoundationJoint, GoodFavouring, RootPerfectionIntellect and RootPerfectionExclusion. I computed this with an import-closure script over `TruthCore/`.
  - The module opens `PossibiliaContent.RootsConstitutivelySimple`, `ImitabilityGrounding.FactPriorityAsymmetricAt` and `ImitabilityGrounding.FactPriorityTransitiveAt`, and `IntentionalUnity.*`.
  - Its Solution imports `Results.Causality.IntentionalUnity.Solution` and composes `posteriorConstitutionLaws` twice (in `coverageAudit` and `rootsSimpleFromActualization`).
- **SuppliedInference**: its closure has 217 modules and no program module. It builds on older, non-program modules: JointGroups, ExerciseContribution (11-24), IntentionalExemplarExtension (11-23), MatchedRecommendation (11-10), RevisionUptake (11-26) and `Causality.Frame`.
- **FunctionHistory**: its closure has 20 modules and no program module. It builds on Teleonomy.Mechanisms, Metaethics.OrganizationalMaintenance, Alternatives.Intentionality943, Explanation.PSRStrength and Logic.RootDescent.

**Timing.** SemanticGrounding (#2249) is not "earlier" in practice. #2249 was opened at 10:04Z on 11-29, #2250 at 10:08Z and #2258 at 11:16Z. All three merged in the same train at 18:43:55Z. #2261 was opened at 11:48Z and merged at 20:55Z, after the train. #2249 and #2250 were therefore parallel branches, not a base the others could import.

**Review files.** `docs/reviews/pr-2250.md`, `pr-2258.md` and `pr-2261.md` exist. Each is a "Summary only; full review lost" extraction of the PR body. None contains a finding about reuse or duplication. The challenges that were recorded concerned `restates_conclusion` (#2190), placement and `tests` notes, disambiguations, and the operation-possession definition. They did not concern redundancy with earlier vocabulary.

Labels used in the tables: (a) genuinely new; (b) restates an existing declaration; (c) should have imported or composed an existing result. "Pattern analog" means the same mathematical shape over a different carrier or meaning. That is not a restatement.

## 1. ActualizationConstituency (+Controls, PR #2250)

| Declaration | Verdict | Comparison |
|---|---|---|
| `WholePresented` | (a) | A new anchor: the whole is real and realized by an eligible specification. No earlier analog found. |
| `AllConstituentsActualAt` | (a) | A factive "all constituents actual" condition. Disambiguated from `PureAct` by `5e3f4831` (CONSTITUENT_ACTUALITY). Not a restatement. |
| `ProperVariation`, `ConstituentsDetectable` | (a), pattern analog | Controlled difference-making: vary one factor with the others held fixed, and the response changes. The same shape already exists in `GoodFavouring.DependsUnder` (program, 11-27: dependence with a control feature held fixed) and in `ParticularActuality.SingleDeletionTest` (11-24). The carriers differ: factor-indexed states versus scenarios or records. Neither is reused or cited. |
| `ProperSupports`, `SupportLocal` | (a), pattern analog | `SupportLocal` says the response factors through the state restricted to the support. Program modules already use `Function.FactorsThrough` for this idea (`GoodFavouring`; `AppetiteStandard.FixedBy`, 11-27). It was hand-rolled here instead of using the Mathlib notion or `FixedBy`. Minor. |
| `SupportsCoverConstituents`, `RealizersClosedUnderSupport`, `SingletonRealizerSupports` | (a) | Built on `IntentionalUnity.RealizersCoverConstituents`, which is reused and not restated. Disambiguated as CONSTITUENT_COVERAGE `25927e54`. |
| `CoverageAuditLaw` / `coverageAudit` | built on | Composes `IntentionalUnity.posteriorConstitutionLaws`. The new part is only the converse direction, which is about one line. |
| `SupportCoverageLaws`, `SupportClosureAuditLaw` | (a) | New, small set-theoretic lemmas. |
| `SimpleSupportConstancyLaw` | (a), pattern analog | A simple bearer with proper-local responses has constant responses. This mirrors `GoodFavouring.GoodDependenceLaws` clause 2 (a fixed profile depends on nothing) and the intrinsic-invariance idea in `MirrorCollapse.IntrinsicTo`/`Discriminates`. The meaning differs, so it is not a restatement. |
| `IndexedRoleAccount`, `UniformRoleIndex`, `DifferentRoleProfiles`, `IndexFaithful` | mostly (b)/(c) in substance | This re-encodes, as a fresh vocabulary, the realizer-collapse pattern that program modules already had. (1) `ImitabilityPlurality.IdentityAndRankingLaws` (11-28), clause 2: a ranking that factors through realizers on a simple bearer collapses. Clause 1: an injective realize map on a simple bearer gives a Subsingleton domain. (2) `ImitabilityPlurality.Control.IdentityAndSymmetryControls`: a richer description (`weight`) supplies the discriminating information that the common realizer lacks. (3) `IntentionalUnity.LocalOperationUnityLaws`: tokens factor through (bearer, exercise, realizer), so the extra index decides. `IndexedRoleAccount` generalizes "ranking factors through realize" to "response = evaluate (realize c) (index c)". The K index plays the role of the "richer description" or "exercise". `IndexFaithful` plays the role of the injectivity premise. |
| `UniformRoleLaw`, `RoleGroundTrilemmaLaw`, `RoleIndexAuditLaw` | (c) | Each is proved from scratch in the Solution by `rw [hSimple …]` congruence (`uniformRoles`, `roleGroundTrilemma`, `roleIndexAudit`). None references `identityAndRankingLaws`. The research note (lines 30–33) says the identity/ranking result `28f1b4f2` "is reused". No Lean declaration in the module, its Controls, ControlProofs or Solution uses it (grep: zero hits). The claimed reuse is prose-only. No theorem relates the new role laws to clause 2 of `IdentityAndRankingLaws` or to `LocalOperationUnityLaws`, so the corpus does not record that they are the same collapse at a new index. |
| `Presentation`, `RootsHaveWholePresentations` … `RootRealizersSupportClosed`, `rootsSimpleFromActualization` | built on, but restating | Reuses `RootsConstitutivelySimple` (`f4180d0c`) and the posterior-constitution law. After the challenge, `presentationIffRootsSimple` showed the bundle is equivalent to the target, so the result carries `restates_conclusion` (#2190). This restates the program's own open statement rather than any earlier declaration. |
| Controls (`OrdinaryControls`, `OmissionControls`, `RoleControls`) | (a), with one analog | Fresh fixtures. `IndexedControl` (one Unit realizer with two indexed responses) has the same point as ImitabilityPlurality's common-realizer, distinct-mode controls. |

**PR citation.** The PR and note say they continue #2187/#2192 and reuse "the earlier structural-consistency results". The note cites the posterior-constitution result `697e2177` (actually composed) and the identity/ranking result `28f1b4f2` (only claimed). There is no mention of GoodFavouring/AppetiteStandard factor-through and dependence vocabulary, MirrorCollapse, `IntentionalUnity.LocalOperationUnityLaws` or SimpleUnityCarriage `RealizedBy`. There is no stated reason for not reusing them.

## 2. SuppliedInference (PR #2258)

| Declaration | Verdict | Comparison |
|---|---|---|
| `Input`, `recommendation`, `slot` | built on | Thin wrappers over `MatchedRecommendation.recommend` at `Fin 3`. |
| `routed` | built on | `RevisionUptake.revise` with gate = true. |
| `ProtocolCertificate` / `protocol` | mixed (b)/(c) | Clause 1 is `MatchedRecommendation.truthPreserved` specialized; it is composed, which is fine. Clauses 2–3 restate `RevisionUptake.Screening` clause 1 (`Participates gate override ↔ gate ∧ ¬override`) at gate = true with old = slot. They are re-proved by `rfl`/`Bool.false_ne_true` instead of citing `Screening`. The registered result `5ac90bb6` is therefore largely a specialization of two existing results. The PR honestly calls it a "topical" test. |
| `SourceCovers` | (a), close analog | Every recipient event is the source's, or its bearer has esse caused by the source and the event is reached by a productive path (`TransGen Step`) from a source event. This combines the frame's `CausesIn … esse` with `ExerciseContribution.Step`. The nearest older notion is the path-credit or "token existential coverage" in `Explanation.ActualExerciseExplanation` (11-24, non-program), which is contrasted there with source-rooted `DerivativeJointPower.Supply`. SuppliedInference neither cites nor compares with `Supply` or `ActualExerciseExplanation`. This is a missed connection, not a duplicate. |
| `OnlySourceInputs` | (a) | Immediate-input ownership. It differs from inductive `Supply`, but that difference is not recorded. |
| `Control.Event/bearer/respect/groups/process` | (a) | New fixture on `JointGroups.Exercise`. |
| `ConstitutionCertificate` / `constitution` | built on | Reuses `IntentionalExemplarExtension.controls` (frame, `RootToEsseCauseAt`, `ActualRoot`, `NecessaryAt`) and `ExerciseContribution.Realized`/`Credit`. "Credit without Realized" is ExerciseContribution's existing distinction applied to a new recipient-processing fixture; that is reuse, not restatement. |

**Program overlap.** None found. No earlier program module (RootPerfectionIntellect, PurityCriteria, ImpersonalFoundationJoint, AxiarchicFoundation and the rest) has exercise, credit or recipient-processing vocabulary (grep). The PR cites #2187, #2192 and #2249, `SourceIntellectControls.subjectGroundedApprehensionPreserved` (reused as a finding) and the apprehension-and-emergence note.

## 3. FunctionHistory (+Controls, PR #2261)

| Declaration | Verdict | Comparison |
|---|---|---|
| `challengeReserve`, `benefit` | built on | Built from `OrganizationalMaintenance.step` and `full`, and from `ArrangementDynamics.run`. |
| `History`, `present`, `selection`, `retentionProbe` | built on | Iterates `Teleonomy.retained`/`Selection`. A fresh recurrence, but over the existing filter. |
| `Token`, `RetentionLink`, `Selected`, `consumer` | (a), built on | Derives `Intentionality943.Consumer.SelectedFor` from the history. This is new: no earlier module computes `SelectedFor`. SemanticGrounding (parallel) explicitly left an "essential-function adapter" open. |
| `BackwardPreservation`, `AcquisitionBoundary`, `AcquisitionConsequence`, `PreservationAudit`, `RetentionLaws` | (a) | New. The informal first-occurrence point was already in the #1962 material-function note (`goodness-form-end-definitions.md`, 11-25). The PR and note say so and claim only the computed mechanism. This is the case of explicitly built on, not rediscovered. |
| `FunctionAncestry`, `HistoricalCoverage`, `GroundingActivityCovered`, `OutputUngroundedFunction`, `AccessibleFunction`, `CoverageFork` | (a), built on | New coverage vocabulary over `PSRStrength.Arena`. `coverageFork` composes `RootDescent.acc_not_of_inherited` and is not re-proved. No program module uses `Acc`, `WellFounded` or `RootDescent` (grep), so there is nothing to duplicate there. |
| `HistoryAdapter.*`, `MechanismControl`, `CoverageControl` | (a) | New fixtures on the reused mechanism. |

**Missed connection.** The essential- or intrinsic-function rival is left as an "unencoded application bridge" (the `OutputUngroundedFunction` docstring, disambiguation `fa1b4a7d`). The program already encodes a natural, non-apprehensive end-determination: `AppetiteStandard.NaturalState` and `NaturalAppetite`, plus `NaturalStateAdUnum` (11-27). These are not identical types (a favouring profile versus a function fact in an Arena), so this is a candidate bridge, not a duplicate.

**PR citation.** The PR says #1962 has the broad qualification, #2249 the semantic controls and #2250 the simplicity application, and that "this PR … does not repeat those conclusions as new discoveries". The note says it reads #2249 and #2250 "without importing or reconciling their changes" because they were concurrent branches. The note also cites the #2187 priority-exclusion result `7e026e27`.

## 4. Overall verdict

- **FunctionHistory: built on.** It reuses the existing mechanism (Teleonomy, OrganizationalMaintenance), the `Consumer` interface and the `RootDescent` kernel. It cites prior qualitative findings, and no program-module declaration is restated. Its lack of program imports is justified: it does not need the simplicity or constituency vocabulary. The parallel branches could not be imported at branch time. One modest missed bridge remains (AppetiteStandard natural appetite).
- **SuppliedInference: built on, with minor restatement.** It reuses the exercise-and-credit machinery heavily. It overlaps no program module. Two clauses of `ProtocolCertificate` re-prove `RevisionUptake.Screening` instead of citing it. It does not relate `SourceCovers`/`OnlySourceInputs` to the older `Supply`/path-credit contrast in `ActualExerciseExplanation`.
- **ActualizationConstituency: partly rediscovered.**
  - The coverage and support half is genuinely built on the program. It imports IntentionalUnity (and transitively most of the program), composes `posteriorConstitutionLaws` and reuses `RootsConstitutivelySimple` and the priority laws.
  - The role half (`IndexedRoleAccount` … `RoleIndexAuditLaw` and `IndexedControl`) independently re-encodes the realizer-collapse and extra-discriminator pattern already in `ImitabilityPlurality.IdentityAndRankingLaws` and its controls, and in `IntentionalUnity.LocalOperationUnityLaws`. It uses new names and a new index type, and proves the laws from scratch by congruence.
  - The note claims the identity/ranking result is "reused", but nothing in Lean uses it. No theorem connects the new laws to the old ones.
  - Its support-locality and detectability notions also hand-roll factor-through and controlled difference-making shapes that GoodFavouring and AppetiteStandard express with `Function.FactorsThrough` and `DependsUnder`. Those are different carriers and meanings, so they are pattern analogs, not restatements.

**Across the three:** none is a wholesale independent rediscovery. One block of redundant vocabulary (the role laws) and a few unrecorded relations to existing notions are the concrete reuse gaps. No review caught them, because the surviving review records are PR-body extracts focused on restatement, placement and disambiguation.

## Commands and evidence used

- `gh pr view 2250|2258|2261` (bodies and createdAt) and `gh pr view 2249`; `docs/reviews/pr-22{50,58,61}.md`.
- Import closure: [`closure.py`](closure.py) (run from the repository root).
- `git log --diff-filter=A` dates for every module named.
- `truth related` on statements `90f0e345`, `6d9978bd`, `f4c51e77`, `f0278a5d`, `351e7307` and `04f2c494`. These returned only sibling records plus ExerciseContribution and ActualExerciseExplanation neighbours.
- `truth novelty` on the role-collapse claim. This was noisy and showed no hit in a program module.
- grep for `identityAndRanking`/`28f1b4f2` in the module, Solution and Controls (none), for `Acc`/`RootDescent` in program modules (none), and for `Credit`/`recipient` in program modules (none).
