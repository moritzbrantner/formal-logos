module

public import TruthCore.Case.Catholicism.ClassicalGodIsSummaGod
public import TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Solution

/-!
# Summa God application (#2222 follow-up, option B)

Thin compositions. ST I q.105 a.5 (`CreatedAgentIsAppliedToActByGodReading`,
777646a5) stays read at the Summa's God; the open identification
`ClassicalGodIsSummaGod` (GOD_4 → GOD_2) gives its reading at `σ.IsGod`, which
the re-routed siblings of #2228 use. Each theorem applies one sibling: the
derivation is the sibling's, and the result only makes the identification an
explicit premise.
-/

@[expose] public section

namespace TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription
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
open TruthCore.Case.Catholicism
/-- Thin composition (#2222 batch 2, option B): ST I q.105 a.5 read at the Summa's God (777646a5) and the open identification `ClassicalGodIsSummaGod` (GOD_4 → GOD_2) give its reading at `σ.IsGod`, which the re-routed sibling `TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription.catholicismFromPrimaViaViaFullDescription` then uses. The derivation is the sibling's; this result only makes the identification an explicit premise. -/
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
    (hPotency : MovedOnlyAsInPotencyReading MovedIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe))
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
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription.catholicismFromPrimaViaViaFullDescription
    σ MovedIn MovesIn CanBe InAct MovesAsMoved MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply hSense hPotency hAct hReduction hF1 hPerSe hRegress hExcludedMiddle hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing hFull (appliedToClassicalGod σ MovedIn MovesIn CausesIn esse God hApplied hIdentify) hAttributes hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription

namespace TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes
open TruthCore.Case.Catholicism
/-- Thin composition (#2222 batch 2, option B): ST I q.105 a.5 read at the Summa's God (777646a5) and the open identification `ClassicalGodIsSummaGod` (GOD_4 → GOD_2) give its reading at `σ.IsGod`, which the re-routed sibling `TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes.catholicismFromPrimaViaWithClassicalAttributes` then uses. The derivation is the sibling's; this result only makes the identification an explicit premise. -/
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
    (hPotency : MovedOnlyAsInPotencyReading MovedIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe))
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
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes.catholicismFromPrimaViaWithClassicalAttributes
    σ MovedIn MovesIn CanBe InAct GoodIn MovesAsMoved MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf hSense hPotency hAct hReduction hF1 hPerSe hRegress hExcludedMiddle hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing hFull (appliedToClassicalGod σ MovedIn MovesIn CausesIn esse God hApplied hIdentify) hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes

namespace TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity
open TruthCore.Case.Catholicism
/-- Thin composition (#2222 batch 2, option B): ST I q.105 a.5 read at the Summa's God (777646a5) and the open identification `ClassicalGodIsSummaGod` (GOD_4 → GOD_2) give its reading at `σ.IsGod`, which the re-routed sibling `TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity.catholicismFromPrimaViaWithClassicalAttributes` then uses. The derivation is the sibling's; this result only makes the identification an explicit premise. -/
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
    (hPotency : MovedOnlyAsInPotencyReading MovedIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe))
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
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity.catholicismFromPrimaViaWithClassicalAttributes
    σ MovedIn MovesIn CanBe InAct GoodIn MovesAsMoved MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf hSense hPotency hAct hReduction hF1 hPerSe hRegress hExcludedMiddle hGrades hApproach hTrue hGenus hBeing hCauseMore hPerfections hNoComponent hFirstBeing hFull (appliedToClassicalGod σ MovedIn MovesIn CausesIn esse God hApplied hIdentify) hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity

namespace TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes
open TruthCore.Case.Catholicism
/-- Thin composition (#2222 batch 2, option B): ST I q.105 a.5 read at the Summa's God (777646a5) and the open identification `ClassicalGodIsSummaGod` (GOD_4 → GOD_2) give its reading at `σ.IsGod`, which the re-routed sibling `TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes.catholicismFromEfficientRegressWithClassicalAttributes` then uses. The derivation is the sibling's; this result only makes the identification an explicit premise. -/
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
    (hPotency : MovedOnlyAsInPotencyReading MovedIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe))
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
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes.catholicismFromEfficientRegressWithClassicalAttributes
    σ MovedIn MovesIn CanBe InAct GoodIn MovesAsMoved CausesAsCaused MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf hSense hPotency hAct hReduction hF1 hPerSe hCauseRegress hLink hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing hFull (appliedToClassicalGod σ MovedIn MovesIn CausesIn esse God hApplied hIdentify) hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes

namespace TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity
open TruthCore.Case.Catholicism
/-- Thin composition (#2222 batch 2, option B): ST I q.105 a.5 read at the Summa's God (777646a5) and the open identification `ClassicalGodIsSummaGod` (GOD_4 → GOD_2) give its reading at `σ.IsGod`, which the re-routed sibling `TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity.catholicismFromEfficientRegressWithClassicalAttributes` then uses. The derivation is the sibling's; this result only makes the identification an explicit premise. -/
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
    (hPotency : MovedOnlyAsInPotencyReading MovedIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe))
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
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity.catholicismFromEfficientRegressWithClassicalAttributes
    σ MovedIn MovesIn CanBe InAct GoodIn MovesAsMoved CausesAsCaused MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf hSense hPotency hAct hReduction hF1 hPerSe hCauseRegress hLink hMoverExistsOrNot hGrades hApproach hTrue hGenus hBeing hCauseMore hPerfections hNoComponent hFirstBeing hFull (appliedToClassicalGod σ MovedIn MovesIn CausesIn esse God hApplied hIdentify) hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity

namespace TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness
open TruthCore.Case.Catholicism
/-- Thin composition (#2222 batch 2, option B): ST I q.105 a.5 read at the Summa's God (777646a5) and the open identification `ClassicalGodIsSummaGod` (GOD_4 → GOD_2) give its reading at `σ.IsGod`, which the re-routed sibling `TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness.catholicismFromPrimaViaWithQ11Uniqueness` then uses. The derivation is the sibling's; this result only makes the identification an explicit premise. -/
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
    (hPotency : MovedOnlyAsInPotencyReading MovedIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe))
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
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness.catholicismFromPrimaViaWithQ11Uniqueness
    σ MovedIn MovesIn CanBe InAct GoodIn MovesAsMoved MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf suppositumOf deity hSense hPotency hAct hReduction hF1 hPerSe hRegress hExcludedMiddle hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing hFull (appliedToClassicalGod σ MovedIn MovesIn CausesIn esse God hApplied hIdentify) hSuffice hIndividual hNature hCommon hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.SummaGodApplication.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness
