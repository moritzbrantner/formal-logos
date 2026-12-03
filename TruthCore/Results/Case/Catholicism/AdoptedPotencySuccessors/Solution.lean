module

public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaVia.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaMaximeEns.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness.Solution
public import TruthCore.Results.Case.Catholicism.SummaGodApplication.Solution
public import TruthCore.Results.Causality.PrimaViaCertificates.Solution
public import TruthCore.Causality.TermSenseForks3

@[expose] public section

/-! Successors of the fifteen adopted-potency routes (#2350, class 3): each restates a frozen
adopted specialization with its moved premise bound to `MovedOnlyAsInAdoptedPotency` and proves it
by the superseded theorem. -/

namespace TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.PrimaViaCertificates
open TruthCore
open TruthCore.Results
open TruthCore.Results.Causality
open TruthCore.Results.Causality.PrimaViaCertificates
open TruthCore.Logic (ConfigurationFalse)
open TruthCore.Causality.PrimaViaCertificates
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Causality.CausalMapsBatch1
open TruthCore.Alternatives.NightCosmogony (ActualMoverIsSimplyPriorReading)
open TruthCore.Alternatives.ActPotencyRegress (SimplePriorityTransitiveReading)
open TruthCore.Causality.Round2PerfectionPrimacy (IndependenceAllowsBeingWithout)
open TruthCore.Causality.Round2Grounding (ActualDependenceIsGrounding)
open TruthCore.Causality.GradedSupportFoundation
open TruthCore.Causality.ReflexiveDependenceScope (ActualDistinctDependenceIsGrounding)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Causality.FiniteBranching (WellFoundedPredecessors)
open TruthCore.Case.Catholicism.StageOne.CausalFinitism (PerSeLinksIncluded)

/-- Successor of 07c1e604-809c-415f-9eff-23d7768ba697 (#2350): the frozen theorem `TruthCore.Results.Causality.PrimaViaCertificates.causesInIncompatible` with its moved premise bound to the adopted universal `MovedOnlyAsInAdoptedPotency` (bc4051e9), which unfolds to the old hypothesis. -/
theorem causesInIncompatible {Being Respect : Type}
    (MovedIn : Being → Respect → Prop)
    (MovesIn CausesIn : Being → Being → Respect → Prop)
    (InAct CanBe : Being → Respect → Prop)
    (hMoved : SomethingIsMovedReading MovedIn)
    (hReduced : ReducedOnlyByABeingInActReading MovedIn MovesIn InAct)
    (hPotency : TruthCore.Causality.TermSenseForks.MovedOnlyAsInAdoptedPotency MovedIn InAct CanBe)
    (hCauses : MoverCausesWhatItMovesTo MovesIn CausesIn)
    (hHad : CausedPerfectionIsHad CausesIn InAct) :
    ConfigurationFalse := by
  exact @TruthCore.Results.Causality.PrimaViaCertificates.causesInIncompatible Being Respect MovedIn MovesIn CausesIn InAct CanBe hMoved hReduced hPotency hCauses hHad

end TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.PrimaViaCertificates

namespace TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.FromEfficientRegressWithClassicalAttributes
open TruthCore
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)

/-- Successor of 1b0b6233-db6e-5f61-89fe-38d19ceda473 (#2350): the frozen theorem `TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes.catholicismFromEfficientRegressWithClassicalAttributes` with its moved premise bound to the adopted universal `MovedOnlyAsInAdoptedPotency` (bc4051e9), which unfolds to the old hypothesis. -/
theorem catholicismFromEfficientRegressWithClassicalAttributes (σ : Signature)
    {Respect Principle : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved CausesAsCaused : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : TruthCore.Causality.TermSenseForks.MovedOnlyAsInAdoptedPotency MovedIn InAct CanBe)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hCauseRegress : NoInfinitePerSeEfficientCauseSeriesReading CausesAsCaused)
    (hLink : PerSeMoverLinkIsPerSeCauseLinkReading MovesAsMoved CausesAsCaused)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : CauseOfQualityInAnotherIsMoreSuchReading CausesIn MoreIn)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact @TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes.catholicismFromEfficientRegressWithClassicalAttributes σ Respect Principle MovedIn MovesIn CanBe InAct GoodIn MovesAsMoved CausesAsCaused MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf hSense hPotency hAct hReduction hF1 hPerSe hCauseRegress hLink hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing hFull hApplied hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes

end TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.FromEfficientRegressWithClassicalAttributes

namespace TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.SummaFromEfficientRegressWithClassicalAttributesIdentity
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results.Aquinas.SummaTheologiae.PrimaVia
open TruthCore.Results.Case.Catholicism.StageOneViaFullDescription
open TruthCore.Results.Case.Catholicism.Skeleton
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes
open TruthCore
open TruthCore.Results.Case.Catholicism.SummaGodApplication
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity

/-- Successor of 46601711-bc44-47da-b60a-53f08e941463 (#2350): the frozen theorem `TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity.catholicismFromEfficientRegressWithClassicalAttributes` with its moved premise bound to the adopted universal `MovedOnlyAsInAdoptedPotency` (bc4051e9), which unfolds to the old hypothesis. -/
theorem catholicismFromEfficientRegressWithClassicalAttributes (σ : Signature)
    {Respect Principle : Type}
    [DecidableEq σ.Being]
    [DecidableEq Principle]
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved CausesAsCaused : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : TruthCore.Causality.TermSenseForks.MovedOnlyAsInAdoptedPotency MovedIn InAct CanBe)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hCauseRegress : NoInfinitePerSeEfficientCauseSeriesReading CausesAsCaused)
    (hLink : PerSeMoverLinkIsPerSeCauseLinkReading MovesAsMoved CausesAsCaused)
    (hMoverExistsOrNot : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (God : σ.Being → Prop)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse God)
    (hIdentify : ClassicalGodIsSummaGod σ God)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  exact @TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity.catholicismFromEfficientRegressWithClassicalAttributes σ Respect Principle _ _ MovedIn MovesIn CanBe InAct GoodIn MovesAsMoved CausesAsCaused MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf hSense hPotency hAct hReduction hF1 hPerSe hCauseRegress hLink hMoverExistsOrNot hGrades hApproach hTrue hGenus hBeing hCauseMore hPerfections hNoComponent hFirstBeing hFull God hApplied hIdentify hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes

end TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.SummaFromEfficientRegressWithClassicalAttributesIdentity

namespace TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.SummaFromPrimaViaWithQ11Uniqueness
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results.Aquinas.SummaTheologiae.PrimaVia
open TruthCore.Results.Case.Catholicism.StageOneViaFullDescription
open TruthCore.Results.Case.Catholicism.Skeleton
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity
open TruthCore
open TruthCore.Results.Case.Catholicism.SummaGodApplication
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness

/-- Successor of 694023e2-4a22-4479-b920-f2ca541f82a5 (#2350): the frozen theorem `TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness.catholicismFromPrimaViaWithQ11Uniqueness` with its moved premise bound to the adopted universal `MovedOnlyAsInAdoptedPotency` (bc4051e9), which unfolds to the old hypothesis. -/
theorem catholicismFromPrimaViaWithQ11Uniqueness (σ : Signature)
    {Respect : Type}
    {Principle : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf suppositumOf : σ.Being → Principle)
    (deity : Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : TruthCore.Causality.TermSenseForks.MovedOnlyAsInAdoptedPotency MovedIn InAct CanBe)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (God : σ.Being → Prop)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse God)
    (hIdentify : ClassicalGodIsSummaGod σ God)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hIndividual : IndividuatingBasisIsIncommunicableReading suppositumOf)
    (hNature : GodSuppositumIsNatureReading σ.IsGod suppositumOf essenceOf)
    (hCommon : ProperGodInstancesHaveCommonNatureReading σ.IsGod essenceOf deity)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  exact @TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness.catholicismFromPrimaViaWithQ11Uniqueness σ Respect Principle MovedIn MovesIn CanBe InAct GoodIn MovesAsMoved MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf suppositumOf deity hSense hPotency hAct hReduction hF1 hPerSe hRegress hExcludedMiddle hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing hFull God hApplied hIdentify hSuffice hIndividual hNature hCommon hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes

end TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.SummaFromPrimaViaWithQ11Uniqueness

namespace TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.SummaFromPrimaViaViaFullDescription
open TruthCore
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.SummaGodApplication
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results.Aquinas.SummaTheologiae.PrimaVia
open TruthCore.Results.Case.Catholicism.StageOneViaFullDescription
open TruthCore.Results.Case.Catholicism.Skeleton
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription

/-- Successor of 6e457455-7153-45ac-9ba9-232c1408d546 (#2350): the frozen theorem `TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription.catholicismFromPrimaViaViaFullDescription` with its moved premise bound to the adopted universal `MovedOnlyAsInAdoptedPotency` (bc4051e9), which unfolds to the old hypothesis. -/
theorem catholicismFromPrimaViaViaFullDescription (σ : Signature)
    {Respect : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : TruthCore.Causality.TermSenseForks.MovedOnlyAsInAdoptedPotency MovedIn InAct CanBe)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (God : σ.Being → Prop)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse God)
    (hIdentify : ClassicalGodIsSummaGod σ God)
    (hAttributes : GodHasClassicalAttributes σ)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  exact @TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription.catholicismFromPrimaViaViaFullDescription σ Respect MovedIn MovesIn CanBe InAct MovesAsMoved MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply hSense hPotency hAct hReduction hF1 hPerSe hRegress hExcludedMiddle hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing hFull God hApplied hIdentify hAttributes hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes

end TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.SummaFromPrimaViaViaFullDescription

namespace TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.FromPrimaViaViaMaximeEns
open TruthCore
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaMaximeEns
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results.Aquinas.SummaTheologiae.PrimaVia
open TruthCore.Results.Case.Catholicism.StageOneViaMaximeEns
open TruthCore.Results.Case.Catholicism.Skeleton

/-- Successor of 7ce8ad4e-e58c-5ec3-8f00-26e1d37f01ba (#2350): the frozen theorem `TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaMaximeEns.catholicismFromPrimaViaViaMaximeEns` with its moved premise bound to the adopted universal `MovedOnlyAsInAdoptedPotency` (bc4051e9), which unfolds to the old hypothesis. -/
theorem catholicismFromPrimaViaViaMaximeEns (σ : Signature)
    {Respect : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (PureAct God : σ.Being → Prop)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : TruthCore.Causality.TermSenseForks.MovedOnlyAsInAdoptedPotency MovedIn InAct CanBe)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : CauseOfQualityInAnotherIsMoreSuchReading CausesIn MoreIn)
    (hName : GodNamesTheUniqueMaximeEns InAct MoreIn CausesIn esse God)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse God)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPureAct : FirstUnmovedMoverIsPureAct MovedIn MovesIn PureAct)
    (hIdentify : UniquePureActFirstMoverIsGod MovedIn MovesIn PureAct σ.IsGod)
    (hAttributes : GodHasClassicalAttributes σ)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact @TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaMaximeEns.catholicismFromPrimaViaViaMaximeEns σ Respect MovedIn MovesIn CanBe InAct MovesAsMoved MoreIn CausesIn bonum verum nobile esse PureAct God hSense hPotency hAct hReduction hF1 hPerSe hRegress hExcludedMiddle hGrades hApproach hTrue hGenus hBeing hCauseMore hName hApplied hEM hPureAct hIdentify hAttributes hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes

end TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.FromPrimaViaViaMaximeEns

namespace TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.SummaFromPrimaViaWithClassicalAttributesIdentity
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results.Aquinas.SummaTheologiae.PrimaVia
open TruthCore.Results.Case.Catholicism.StageOneViaFullDescription
open TruthCore.Results.Case.Catholicism.Skeleton
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes
open TruthCore
open TruthCore.Results.Case.Catholicism.SummaGodApplication
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity

/-- Successor of 81ac939d-153c-4110-aec9-21a8f8f2639b (#2350): the frozen theorem `TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity.catholicismFromPrimaViaWithClassicalAttributes` with its moved premise bound to the adopted universal `MovedOnlyAsInAdoptedPotency` (bc4051e9), which unfolds to the old hypothesis. -/
theorem catholicismFromPrimaViaWithClassicalAttributes (σ : Signature)
    {Respect : Type}
    {Principle : Type}
    [DecidableEq σ.Being]
    [DecidableEq Principle]
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : TruthCore.Causality.TermSenseForks.MovedOnlyAsInAdoptedPotency MovedIn InAct CanBe)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (God : σ.Being → Prop)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse God)
    (hIdentify : ClassicalGodIsSummaGod σ God)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  exact @TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity.catholicismFromPrimaViaWithClassicalAttributes σ Respect Principle _ _ MovedIn MovesIn CanBe InAct GoodIn MovesAsMoved MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf hSense hPotency hAct hReduction hF1 hPerSe hRegress hExcludedMiddle hGrades hApproach hTrue hGenus hBeing hCauseMore hPerfections hNoComponent hFirstBeing hFull God hApplied hIdentify hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes

end TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.SummaFromPrimaViaWithClassicalAttributesIdentity

namespace TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.FromEfficientRegressWithClassicalAttributesIdentity
open TruthCore
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)

/-- Successor of 87ba10fe-390a-526b-ab97-4b7107e3d3fe (#2350): the frozen theorem `TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity.catholicismFromEfficientRegressWithClassicalAttributes` with its moved premise bound to the adopted universal `MovedOnlyAsInAdoptedPotency` (bc4051e9), which unfolds to the old hypothesis. -/
theorem catholicismFromEfficientRegressWithClassicalAttributes (σ : Signature)
    {Respect Principle : Type}
    [DecidableEq σ.Being]
    [DecidableEq Principle]
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved CausesAsCaused : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : TruthCore.Causality.TermSenseForks.MovedOnlyAsInAdoptedPotency MovedIn InAct CanBe)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hCauseRegress : NoInfinitePerSeEfficientCauseSeriesReading CausesAsCaused)
    (hLink : PerSeMoverLinkIsPerSeCauseLinkReading MovesAsMoved CausesAsCaused)
    (hMoverExistsOrNot : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : CauseOfQualityInAnotherIsMoreSuchReading CausesIn MoreIn)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact @TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity.catholicismFromEfficientRegressWithClassicalAttributes σ Respect Principle _ _ MovedIn MovesIn CanBe InAct GoodIn MovesAsMoved CausesAsCaused MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf hSense hPotency hAct hReduction hF1 hPerSe hCauseRegress hLink hMoverExistsOrNot hGrades hApproach hTrue hGenus hBeing hCauseMore hPerfections hNoComponent hFirstBeing hFull hApplied hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes

end TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.FromEfficientRegressWithClassicalAttributesIdentity

namespace TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.FromPrimaViaViaFullDescription
open TruthCore
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results.Aquinas.SummaTheologiae.PrimaVia
open TruthCore.Results.Case.Catholicism.StageOneViaFullDescription
open TruthCore.Results.Case.Catholicism.Skeleton

/-- Successor of 93b55dd2-b8d8-5012-823b-7cdd0fdac6f8 (#2350): the frozen theorem `TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription.catholicismFromPrimaViaViaFullDescription` with its moved premise bound to the adopted universal `MovedOnlyAsInAdoptedPotency` (bc4051e9), which unfolds to the old hypothesis. -/
theorem catholicismFromPrimaViaViaFullDescription (σ : Signature)
    {Respect : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : TruthCore.Causality.TermSenseForks.MovedOnlyAsInAdoptedPotency MovedIn InAct CanBe)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : CauseOfQualityInAnotherIsMoreSuchReading CausesIn MoreIn)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hAttributes : GodHasClassicalAttributes σ)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact @TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription.catholicismFromPrimaViaViaFullDescription σ Respect MovedIn MovesIn CanBe InAct MovesAsMoved MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply hSense hPotency hAct hReduction hF1 hPerSe hRegress hExcludedMiddle hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing hFull hApplied hAttributes hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes

end TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.FromPrimaViaViaFullDescription

namespace TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.SummaFromEfficientRegressWithClassicalAttributes
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results.Aquinas.SummaTheologiae.PrimaVia
open TruthCore.Results.Case.Catholicism.StageOneViaFullDescription
open TruthCore.Results.Case.Catholicism.Skeleton
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity
open TruthCore
open TruthCore.Results.Case.Catholicism.SummaGodApplication
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes

/-- Successor of a342c95a-c33b-4534-b459-af76c3878bf8 (#2350): the frozen theorem `TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes.catholicismFromEfficientRegressWithClassicalAttributes` with its moved premise bound to the adopted universal `MovedOnlyAsInAdoptedPotency` (bc4051e9), which unfolds to the old hypothesis. -/
theorem catholicismFromEfficientRegressWithClassicalAttributes (σ : Signature)
    {Respect Principle : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved CausesAsCaused : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : TruthCore.Causality.TermSenseForks.MovedOnlyAsInAdoptedPotency MovedIn InAct CanBe)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hCauseRegress : NoInfinitePerSeEfficientCauseSeriesReading CausesAsCaused)
    (hLink : PerSeMoverLinkIsPerSeCauseLinkReading MovesAsMoved CausesAsCaused)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (God : σ.Being → Prop)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse God)
    (hIdentify : ClassicalGodIsSummaGod σ God)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  exact @TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes.catholicismFromEfficientRegressWithClassicalAttributes σ Respect Principle MovedIn MovesIn CanBe InAct GoodIn MovesAsMoved CausesAsCaused MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf hSense hPotency hAct hReduction hF1 hPerSe hCauseRegress hLink hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing hFull God hApplied hIdentify hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes

end TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.SummaFromEfficientRegressWithClassicalAttributes

namespace TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.FromPrimaViaWithClassicalAttributes
open TruthCore
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)

/-- Successor of abccd997-e3ab-5391-bade-eb9f35b72c49 (#2350): the frozen theorem `TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes.catholicismFromPrimaViaWithClassicalAttributes` with its moved premise bound to the adopted universal `MovedOnlyAsInAdoptedPotency` (bc4051e9), which unfolds to the old hypothesis. -/
theorem catholicismFromPrimaViaWithClassicalAttributes (σ : Signature)
    {Respect : Type}
    {Principle : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : TruthCore.Causality.TermSenseForks.MovedOnlyAsInAdoptedPotency MovedIn InAct CanBe)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : CauseOfQualityInAnotherIsMoreSuchReading CausesIn MoreIn)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact @TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes.catholicismFromPrimaViaWithClassicalAttributes σ Respect Principle MovedIn MovesIn CanBe InAct GoodIn MovesAsMoved MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf hSense hPotency hAct hReduction hF1 hPerSe hRegress hExcludedMiddle hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing hFull hApplied hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes

end TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.FromPrimaViaWithClassicalAttributes

namespace TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.FromPrimaViaWithQ11Uniqueness
open TruthCore
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)

/-- Successor of ac6c9243-b40b-5902-873c-c74f2f42ec3e (#2350): the frozen theorem `TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness.catholicismFromPrimaViaWithQ11Uniqueness` with its moved premise bound to the adopted universal `MovedOnlyAsInAdoptedPotency` (bc4051e9), which unfolds to the old hypothesis. -/
theorem catholicismFromPrimaViaWithQ11Uniqueness (σ : Signature)
    {Respect : Type}
    {Principle : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf suppositumOf : σ.Being → Principle)
    (deity : Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : TruthCore.Causality.TermSenseForks.MovedOnlyAsInAdoptedPotency MovedIn InAct CanBe)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : CauseOfQualityInAnotherIsMoreSuchReading CausesIn MoreIn)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hIndividual : IndividuatingBasisIsIncommunicableReading suppositumOf)
    (hNature : GodSuppositumIsNatureReading σ.IsGod suppositumOf essenceOf)
    (hCommon : ProperGodInstancesHaveCommonNatureReading σ.IsGod essenceOf deity)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact @TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness.catholicismFromPrimaViaWithQ11Uniqueness σ Respect Principle MovedIn MovesIn CanBe InAct GoodIn MovesAsMoved MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf suppositumOf deity hSense hPotency hAct hReduction hF1 hPerSe hRegress hExcludedMiddle hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing hFull hApplied hSuffice hIndividual hNature hCommon hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes

end TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.FromPrimaViaWithQ11Uniqueness

namespace TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.SummaFromPrimaViaWithClassicalAttributes
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results.Aquinas.SummaTheologiae.PrimaVia
open TruthCore.Results.Case.Catholicism.StageOneViaFullDescription
open TruthCore.Results.Case.Catholicism.Skeleton
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription
open TruthCore
open TruthCore.Results.Case.Catholicism.SummaGodApplication
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes

/-- Successor of be827fa6-889d-44ea-8637-4053ba9e67ef (#2350): the frozen theorem `TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes.catholicismFromPrimaViaWithClassicalAttributes` with its moved premise bound to the adopted universal `MovedOnlyAsInAdoptedPotency` (bc4051e9), which unfolds to the old hypothesis. -/
theorem catholicismFromPrimaViaWithClassicalAttributes (σ : Signature)
    {Respect : Type}
    {Principle : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : TruthCore.Causality.TermSenseForks.MovedOnlyAsInAdoptedPotency MovedIn InAct CanBe)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (God : σ.Being → Prop)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse God)
    (hIdentify : ClassicalGodIsSummaGod σ God)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  exact @TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes.catholicismFromPrimaViaWithClassicalAttributes σ Respect Principle MovedIn MovesIn CanBe InAct GoodIn MovesAsMoved MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf hSense hPotency hAct hReduction hF1 hPerSe hRegress hExcludedMiddle hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing hFull God hApplied hIdentify hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes

end TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.SummaFromPrimaViaWithClassicalAttributes

namespace TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.FromPrimaViaWithClassicalAttributesIdentity
open TruthCore
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)

/-- Successor of c80c6911-4021-5efd-acee-03db7e988eb6 (#2350): the frozen theorem `TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity.catholicismFromPrimaViaWithClassicalAttributes` with its moved premise bound to the adopted universal `MovedOnlyAsInAdoptedPotency` (bc4051e9), which unfolds to the old hypothesis. -/
theorem catholicismFromPrimaViaWithClassicalAttributes (σ : Signature)
    {Respect : Type}
    {Principle : Type}
    [DecidableEq σ.Being]
    [DecidableEq Principle]
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : TruthCore.Causality.TermSenseForks.MovedOnlyAsInAdoptedPotency MovedIn InAct CanBe)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : CauseOfQualityInAnotherIsMoreSuchReading CausesIn MoreIn)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact @TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity.catholicismFromPrimaViaWithClassicalAttributes σ Respect Principle _ _ MovedIn MovesIn CanBe InAct GoodIn MovesAsMoved MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf hSense hPotency hAct hReduction hF1 hPerSe hRegress hExcludedMiddle hGrades hApproach hTrue hGenus hBeing hCauseMore hPerfections hNoComponent hFirstBeing hFull hApplied hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes

end TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.FromPrimaViaWithClassicalAttributesIdentity

namespace TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.FromPrimaVia
open TruthCore
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaVia
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae

/-- Successor of db31cea1-b52f-502b-9ef5-2048d684c7d5 (#2350): the frozen theorem `TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaVia.catholicismFromPrimaVia` with its moved premise bound to the adopted universal `MovedOnlyAsInAdoptedPotency` (bc4051e9), which unfolds to the old hypothesis. -/
theorem catholicismFromPrimaVia (σ : Signature)
    {Respect : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (PureAct : σ.Being → Prop)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : TruthCore.Causality.TermSenseForks.MovedOnlyAsInAdoptedPotency MovedIn InAct CanBe)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hUnique : AtMostOneFirstUnmovedMover MovedIn MovesIn)
    (hPureAct : FirstUnmovedMoverIsPureAct MovedIn MovesIn PureAct)
    (hIdentify : UniquePureActFirstMoverIsGod MovedIn MovesIn PureAct σ.IsGod)
    (hAttributes : GodHasClassicalAttributes σ)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact @TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaVia.catholicismFromPrimaVia σ Respect MovedIn MovesIn CanBe InAct MovesAsMoved PureAct hSense hPotency hAct hReduction hF1 hPerSe hRegress hExcludedMiddle hUnique hPureAct hIdentify hAttributes hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes

end TruthCore.Results.Case.Catholicism.AdoptedPotencySuccessors.FromPrimaVia
