module

public import TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Solution

/-! Batch 3 of the re-route of 'more such' (d5a94eb1) onto its esse instance (cffad050), #1517/#1519.
The four theorems below restate re-routed copies already proved in `TruthCore.Results.Case.Catholicism.MoreInBeingReroute` and prove them by
applying those copies. Their original arguments left the sense-mixing allowlist in batch 2 (#2243). -/

@[expose] public section

namespace TruthCore.Results.Case.Catholicism.MoreInBeingRerouteB.Aquinas.SummaTheologiae.QuintaViaGovernorIsMaximeEns
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism (AtMostOneFirstUnmovedMover NaturalDirectionReducedToIntelligentImmobileDirector
  DirectingIsMoving GodNamesTheUniqueMaximeEns MaximeEnsGovernsNature)
open TruthCore.Results
open TruthCore.Results.Aquinas
open TruthCore.Results.Aquinas.SummaTheologiae
open TruthCore.Results.Aquinas.SummaTheologiae.QuintaViaGovernorIsMaximeEns
/-- Re-routed sibling (#1517), registered here because the Challenge of `TruthCore.Results.Case.Catholicism.MoreInBeingReroute` is frozen: the hypothesis on causes of being is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1. The statement is that of `TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.QuintaViaGovernorIsMaximeEns.governorIsMaximeEns`, whose proof is the original one with that respect argument dropped. -/
theorem governorIsMaximeEns {Being : Type} {Respect : Type} {End : Type}
    (MovedIn : Being → Respect → Prop)
    (MovesIn : Being → Being → Respect → Prop)
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (NaturalBody HasCognition Intelligent God : Being → Prop)
    (RegularlyAttains Best ByChance TendsTo : Being → End → Prop)
    (Directs : Being → Being → End → Prop)
    (hLack : NaturalBodiesLackCognitionReading NaturalBody HasCognition)
    (hObs : NaturalBodiesActRegularlyForTheBestReading NaturalBody RegularlyAttains Best)
    (hNotChance : RegularityIsNotByChanceReading RegularlyAttains ByChance)
    (hDich : RegularBestByChanceOrByIntentionReading RegularlyAttains Best ByChance TendsTo)
    (hArrow : NonCognitiveTendingNeedsKnowingDirectorReading HasCognition Intelligent
      TendsTo Directs)
    (hReduce : NaturalDirectionReducedToIntelligentImmobileDirector MovedIn NaturalBody
      HasCognition Intelligent Directs)
    (hMoving : DirectingIsMoving MovesIn Directs)
    (hOne : AtMostOneFirstUnmovedMover MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hInAct : MovesOnlyAsInActReading MovesIn InAct)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hName : GodNamesTheUniqueMaximeEns InAct MoreIn CausesIn esse God)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse God) :
    MaximeEnsGovernsNature InAct MoreIn esse NaturalBody Intelligent Directs := by
  apply TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.QuintaViaGovernorIsMaximeEns.governorIsMaximeEns <;> assumption
end TruthCore.Results.Case.Catholicism.MoreInBeingRerouteB.Aquinas.SummaTheologiae.QuintaViaGovernorIsMaximeEns

namespace TruthCore.Results.Case.Catholicism.MoreInBeingRerouteB.Aquinas.SummaTheologiae.FirstMoverIsFirstBeing
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism (FirstUnmovedMoverIsFirstBeing IsFirstUnmovedMover
  MaximeEnsIsGod SimplyPriorIsCauseOfBeing)
open TruthCore.Results
open TruthCore.Results.Aquinas
open TruthCore.Results.Aquinas.SummaTheologiae
open TruthCore.Results.Aquinas.SummaTheologiae.FirstMoverIsFirstBeing
/-- Re-routed sibling (#1517), registered here because the Challenge of `TruthCore.Results.Case.Catholicism.MoreInBeingReroute` is frozen: the hypothesis on causes of being is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1. The statement is that of `TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.FirstMoverIsFirstBeing.firstMoverIsFirstBeing`, whose proof is the original one with that respect argument dropped. -/
theorem firstMoverIsFirstBeing {Being : Type} {Respect : Type}
    (MovedIn : Being → Respect → Prop)
    (MovesIn : Being → Being → Respect → Prop)
    (InAct : Being → Respect → Prop)
    (PriorSimply : Being → Being → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop)
    (bonum verum nobile esse : Respect) (God : Being → Prop)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hInAct : MovesOnlyAsInActReading MovesIn InAct)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hGod : MaximeEnsIsGod InAct MoreIn esse God)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse God)
    (hPriorCause : SimplyPriorIsCauseOfBeing PriorSimply CausesIn esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle) :
    FirstUnmovedMoverIsFirstBeing MovedIn MovesIn PriorSimply := by
  apply TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.FirstMoverIsFirstBeing.firstMoverIsFirstBeing <;> assumption
end TruthCore.Results.Case.Catholicism.MoreInBeingRerouteB.Aquinas.SummaTheologiae.FirstMoverIsFirstBeing

namespace TruthCore.Results.Case.Catholicism.MoreInBeingRerouteB.Case.Catholicism.StrengthConsumers.RootQ11
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StrengthConsumers
open TruthCore.Results.Case.Catholicism.StrengthConsumers.RootQ11
/-- Re-routed sibling (#1517), registered here because the Challenge of `TruthCore.Results.Case.Catholicism.MoreInBeingReroute` is frozen: the hypothesis on causes of being is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1. The statement is that of `TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.RootQ11.catholicismQ11WithoutMotion`, whose proof is the original one with that respect argument dropped. -/
theorem catholicismQ11WithoutMotion (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf suppositumOf : σ.Being → Principle) (deity : Principle)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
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
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hIndividual : IndividuatingBasisIsIncommunicableReading suppositumOf)
    (hNature : GodSuppositumIsNatureReading σ.IsGod suppositumOf essenceOf)
    (hCommon : ProperGodInstancesHaveCommonNatureReading σ.IsGod essenceOf deity)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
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
  apply TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.RootQ11.catholicismQ11WithoutMotion <;> assumption
end TruthCore.Results.Case.Catholicism.MoreInBeingRerouteB.Case.Catholicism.StrengthConsumers.RootQ11

namespace TruthCore.Results.Case.Catholicism.MoreInBeingRerouteB.Case.Catholicism.StrengthConsumers.Q11Witness
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StrengthConsumers
open TruthCore.Results.Case.Catholicism.StrengthConsumers.Q11Witness
/-- Re-routed sibling (#1517), registered here because the Challenge of `TruthCore.Results.Case.Catholicism.MoreInBeingReroute` is frozen: the hypothesis on causes of being is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1. The statement is that of `TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.Q11Witness.uniqueClassicalGodQ11WithoutMotion`, whose proof is the original one with that respect argument dropped. -/
theorem uniqueClassicalGodQ11WithoutMotion (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf suppositumOf : σ.Being → Principle) (deity : Principle)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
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
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hIndividual : IndividuatingBasisIsIncommunicableReading suppositumOf)
    (hNature : GodSuppositumIsNatureReading σ.IsGod suppositumOf essenceOf)
    (hCommon : ProperGodInstancesHaveCommonNatureReading σ.IsGod essenceOf deity)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    UniqueClassicalGodExists σ := by
  apply TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.Q11Witness.uniqueClassicalGodQ11WithoutMotion <;> assumption
end TruthCore.Results.Case.Catholicism.MoreInBeingRerouteB.Case.Catholicism.StrengthConsumers.Q11Witness
