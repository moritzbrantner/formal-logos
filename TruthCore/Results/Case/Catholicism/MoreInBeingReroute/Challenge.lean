import TruthCore.Case.Catholicism.PreexistenceWithoutTransfer
import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question2.Article3QuartaViaMaximumSchema
import TruthCore.Results.Aquinas.SummaTheologiae.AtMostOneMaximeEns.Solution
import TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer.Solution
import TruthCore.Results.Aquinas.SummaTheologiae.FirstMoverIsFirstBeing.Solution
import TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGod.Solution
import TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescription.Solution
import TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescriptionIdentity.Solution
import TruthCore.Results.Aquinas.SummaTheologiae.QuartaViaDegreeFork.Solution
import TruthCore.Results.Aquinas.SummaTheologiae.QuartaViaForkElimination.Solution
import TruthCore.Results.Aquinas.SummaTheologiae.QuintaViaGovernorIsMaximeEns.Solution
import TruthCore.Results.Case.Catholicism.AdoptedPotency.ClassicalAttributesAll.Solution
import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes.Solution
import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity.Solution
import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription.Solution
import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaMaximeEns.Solution
import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes.Solution
import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity.Solution
import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness.Solution
import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromQuartaViaWithClassicalAttributes.Solution
import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromQuartaViaWithoutTruthBridge.Solution
import TruthCore.Results.Case.Catholicism.AttributeHubConnections.Solution
import TruthCore.Results.Case.Catholicism.AttributesFromEsse.Solution
import TruthCore.Results.Case.Catholicism.FromEfficientRegressWithClassicalAttributes.Solution
import TruthCore.Results.Case.Catholicism.FromEfficientRegressWithClassicalAttributesIdentity.Solution
import TruthCore.Results.Case.Catholicism.FromPrimaViaViaFullDescription.Solution
import TruthCore.Results.Case.Catholicism.FromPrimaViaViaMaximeEns.Solution
import TruthCore.Results.Case.Catholicism.FromPrimaViaWithClassicalAttributes.Solution
import TruthCore.Results.Case.Catholicism.FromPrimaViaWithClassicalAttributesIdentity.Solution
import TruthCore.Results.Case.Catholicism.FromPrimaViaWithQ11Uniqueness.Solution
import TruthCore.Results.Case.Catholicism.FromQuartaViaWithClassicalAttributes.Solution
import TruthCore.Results.Case.Catholicism.FromQuartaViaWithoutTruthBridge.Solution
import TruthCore.Results.Case.Catholicism.MaximalBeingCauseExclusion.Solution
import TruthCore.Results.Case.Catholicism.QuartaViaClassicalWitness.FromMaximeEns
import TruthCore.Results.Case.Catholicism.QuartaViaClassicalWitness.Solution
import TruthCore.Results.Case.Catholicism.StageOneViaFullDescription.Solution
import TruthCore.Results.Case.Catholicism.StageOneViaMaximeEns.Solution
import TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributes.Solution
import TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesAll.Solution
import TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesIdentity.Solution
import TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesLocalLogic.Registration.Solution
import TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesLocalLogic.Solution
import TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesThroughGroupTwo.Solution
import TruthCore.Results.Case.Catholicism.StageTwo.GodHasIntellect.Solution
import TruthCore.Results.Case.Catholicism.StageTwo.GodHasWill.Solution
import TruthCore.Results.Case.Catholicism.StageTwo.GodIsInfinite.Solution
import TruthCore.Results.Case.Catholicism.StageTwo.GodIsOne.Solution
import TruthCore.Results.Case.Catholicism.StageTwo.GodIsSimple.Solution
import TruthCore.Results.Case.Catholicism.StagesOneTwo.Solution
import TruthCore.Results.Case.Catholicism.StagesOneTwoIdentity.Solution
import TruthCore.Results.Case.Catholicism.StagesOneTwoQ11.Solution
import TruthCore.Results.Case.Catholicism.StrengthConsumers.IdentityWitness.Solution
import TruthCore.Results.Case.Catholicism.StrengthConsumers.Q11Witness.Solution
import TruthCore.Results.Case.Catholicism.StrengthConsumers.RootFull.Solution
import TruthCore.Results.Case.Catholicism.StrengthConsumers.RootIdentity.Solution
import TruthCore.Results.Case.Catholicism.StrengthConsumers.RootQ11.Solution
import TruthCore.Results.Case.Catholicism.StrengthConsumers.StageOneFull.Solution
import TruthCore.Results.Causality.GradedSupportFoundation.Solution
import TruthCore.Results.Causality.PriorityInBeing.Solution
import TruthCore.Results.Causality.TermSenseForks4.Solution

/-! Siblings of the consumers of 'more such' (d5a94eb1) that use it only at esse,
with the instance at esse `CauseOfBeingIsMoreInBeing` (cffad050) in place of the
unrestricted premise. Each declaration copies its original proof; only the
hypothesis type, its applications (the respect argument esse is dropped) and
references to other re-routed declarations change. #1517/#1519.
Thirty-three of these declarations are registered results (specs/more-in-being-reroute.toml).
The others are kept as Lean helpers: their original arguments carry an allowlisted
sense mixing that a new argument may not inherit, or their conclusion is off the root
routes (docs/notes/strength-consumer-audit.md, re-route section). -/

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.AtMostOneMaximeEns
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism (AtMostOneMaximeEns)
open TruthCore.Results
open TruthCore.Results.Aquinas
open TruthCore.Results.Aquinas.SummaTheologiae
open TruthCore.Results.Aquinas.SummaTheologiae.AtMostOneMaximeEns
theorem atMostOneMaximeEns {Being : Type} {Respect : Type}
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle) :
    AtMostOneMaximeEns InAct MoreIn esse := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.AtMostOneMaximeEns

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGod
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism (AtMostOneMaximeEns MaximeEnsIsGod GodNamesTheUniqueMaximeEns)
open TruthCore.Results
open TruthCore.Results.Aquinas
open TruthCore.Results.Aquinas.SummaTheologiae
open TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGod
theorem maximeEnsIsGod {Being : Type} {Respect : Type}
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (God : Being → Prop)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hName : GodNamesTheUniqueMaximeEns InAct MoreIn CausesIn esse God) :
    MaximeEnsIsGod InAct MoreIn esse God := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGod

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasIntellect
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.GodHasIntellect
theorem godHasIntellect {Being : Type} {Respect : Type} {Principle : Type}
    (IsGod Composite ComposedOfMatterAndForm HasIntellect : Being → Prop)
    (ComponentOf PriorSimply : Being → Being → Prop)
    (essenceOf esseOf : Being → Principle)
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (hMaximal : GodIsMaximalInBeing IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf) :
    GodHasIntellect IsGod HasIntellect := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasIntellect

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasWill
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.GodHasWill
theorem godHasWill {Being : Type} {Respect : Type} {Principle : Type}
    (IsGod Composite ComposedOfMatterAndForm HasIntellect HasWill : Being → Prop)
    (ComponentOf PriorSimply : Being → Being → Prop)
    (essenceOf esseOf : Being → Principle)
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (hMaximal : GodIsMaximalInBeing IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    GodHasWill IsGod HasWill := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasWill

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsInfinite
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.GodIsInfinite
theorem godIsInfinite {Being : Type} {Respect : Type} {Principle : Type}
    (IsGod Composite ComposedOfMatterAndForm Infinite : Being → Prop)
    (essenceOf esseOf : Being → Principle)
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (hMaximal : GodIsMaximalInBeing IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite) :
    GodIsInfinite IsGod Infinite := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsInfinite

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsOne
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.GodIsOne
theorem godIsOne {Being : Type} {Respect : Type}
    (IsGod : Being → Prop) (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (hMaximal : GodIsMaximalInBeing IsGod InAct MoreIn esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle) :
    GodIsOne IsGod := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsOne

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesAll
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesAll
theorem godHasClassicalAttributes (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    GodHasClassicalAttributes σ := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesAll

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.ClassicalAttributesAll
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.ClassicalAttributesAll
theorem godHasClassicalAttributes (σ : Signature)
    {Respect : Type}
    {Principle : Type}
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill):
    GodHasClassicalAttributes σ := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.ClassicalAttributesAll

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesIdentity
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesIdentity
theorem godHasClassicalAttributes (σ : Signature) {Respect : Type} {Principle : Type}
    [DecidableEq σ.Being] [DecidableEq Principle]
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    GodHasClassicalAttributes σ := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesIdentity

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.QuartaViaClassicalWitness
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.QuartaViaClassicalWitness
theorem uniqueClassicalGodFromQuartaViaExists (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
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
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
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
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.QuartaViaClassicalWitness

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromQuartaViaWithClassicalAttributes
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.FromQuartaViaWithClassicalAttributes
theorem catholicismFromQuartaViaWithClassicalAttributes (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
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
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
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
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromQuartaViaWithClassicalAttributes

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromQuartaViaWithClassicalAttributes
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromQuartaViaWithClassicalAttributes
theorem catholicismFromQuartaViaWithClassicalAttributes (σ : Signature)
    {Respect : Type}
    {Principle : Type}
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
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
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromQuartaViaWithClassicalAttributes

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromQuartaViaWithoutTruthBridge
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.FromQuartaViaWithoutTruthBridge
theorem catholicismFromQuartaViaWithoutTruthBridge (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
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
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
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
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromQuartaViaWithoutTruthBridge

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromQuartaViaWithoutTruthBridge
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromQuartaViaWithoutTruthBridge
theorem catholicismFromQuartaViaWithoutTruthBridge (σ : Signature)
    {Respect : Type}
    {Principle : Type}
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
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
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromQuartaViaWithoutTruthBridge

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributeHubConnections
open TruthCore.Case.Catholicism
open TruthCore.Case.Catholicism.AttributesFromEsse (PerfectInFrame)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AttributeHubConnections
theorem attributesFromSeparateProofs (σ : Signature) {W T Respect Principle : Type}
    (F : GradesFrame W σ.Being T Respect)
    (InPotency GoodIn : σ.Being → Respect → Prop)
    (ComponentOf : σ.Being → σ.Being → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect F.InAct)
      (IsSupremelyGood F.InAct GoodIn F.CausesIn F.esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod F.InAct F.MoreIn F.esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing F.CausesIn F.MoreIn F.esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hUniting : CompositeHasAUnitingCauseReading Composite F.CausesIn F.esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing F.InAct F.MoreIn F.esse F.PriorSimply)
    (hNoPotency : FirstBeingIsInNoWayInPotencyReading InPotency F.PriorSimply)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf F.PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading MatterForm Composite essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading MatterForm HasIntellect ComponentOf)
    (hWill : WillFollowsIntellectReading HasIntellect HasWill)
    (hOne : GodIsOne σ.IsGod)
    (hPerfect : PerfectInFrame F σ.IsGod)
    (hGood : GodIsSupremelyGood σ.IsGod F.InAct GoodIn F.CausesIn F.esse) :
    GodHasClassicalAttributes σ := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributeHubConnections

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse
open TruthCore.Case.Catholicism
open TruthCore.Case.Catholicism.AttributesFromEsse
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.GodMaximalCausal (GodCausesBeingOfAllOthers)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AttributesFromEsse
theorem fromGodCause (σ : Signature) {W T Respect : Type} {Principle : Type}
    (F : GradesFrame W σ.Being T Respect)
    (InPotency GoodIn : σ.Being → Respect → Prop)
    (ComponentOf : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect F.InAct)
      (IsSupremelyGood F.InAct GoodIn F.CausesIn F.esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod F.InAct F.MoreIn F.esse)
    (hCause : GodCausesBeingOfAllOthers σ.IsGod F.CausesIn F.esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing F.CausesIn F.MoreIn F.esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hUniting : CompositeHasAUnitingCauseReading Composite F.CausesIn F.esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading F.InAct F.CausesIn F.esse)
    (hGoodness : GoodnessIsActualityReading GoodIn F.InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection F.InAct F.CausesIn F.esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing F.InAct F.MoreIn F.esse F.PriorSimply)
    (hPrior : ClassicalAttributesLocalLogic.IndependentPriority F.InAct InPotency F.PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading F.InAct InPotency)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf F.PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    GodHasClassicalAttributes σ := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse
open TruthCore.Case.Catholicism
open TruthCore.Case.Catholicism.AttributesFromEsse
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.GodMaximalCausal (GodCausesBeingOfAllOthers)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AttributesFromEsse
theorem goodFromSource {W B T R : Type} (F : GradesFrame W B T R) (IsGod : B → Prop)
    (GoodIn : B → R → Prop)
    (hSource : MaximeEnsCausesBeingOfAllReading F.InAct F.MoreIn F.CausesIn F.esse)
    (hMax : GodIsMaximalInBeing IsGod F.InAct F.MoreIn F.esse)
    (hAscent : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing F.CausesIn F.MoreIn F.esse)
    (hEM : ExcludedMiddle)
    (hBeing : ActualityOnlyInsofarAsBeingReading F.InAct F.esse)
    (hGood : GoodnessIsActualityReading GoodIn F.InAct)
    (hTransfer : UniversalCauseTransfersPerfections F.InAct F.CausesIn F.esse) :
    GodIsSupremelyGood IsGod F.InAct GoodIn F.CausesIn F.esse := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse
open TruthCore.Case.Catholicism
open TruthCore.Case.Catholicism.AttributesFromEsse
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.GodMaximalCausal (GodCausesBeingOfAllOthers)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AttributesFromEsse
theorem oneFromSource {W B T R : Type} (F : GradesFrame W B T R) (IsGod : B → Prop)
    (hSource : MaximeEnsCausesBeingOfAllReading F.InAct F.MoreIn F.CausesIn F.esse)
    (hMax : GodIsMaximalInBeing IsGod F.InAct F.MoreIn F.esse)
    (hAscent : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing F.CausesIn F.MoreIn F.esse)
    (hEM : ExcludedMiddle) : GodIsOne IsGod := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse
open TruthCore.Case.Catholicism
open TruthCore.Case.Catholicism.AttributesFromEsse
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.GodMaximalCausal (GodCausesBeingOfAllOthers)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AttributesFromEsse
theorem perfectFromSource {W B T R : Type} (F : GradesFrame W B T R) (IsGod : B → Prop)
    (hSource : MaximeEnsCausesBeingOfAllReading F.InAct F.MoreIn F.CausesIn F.esse)
    (hMax : GodIsMaximalInBeing IsGod F.InAct F.MoreIn F.esse)
    (hAscent : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing F.CausesIn F.MoreIn F.esse)
    (hEM : ExcludedMiddle)
    (hBeing : ActualityOnlyInsofarAsBeingReading F.InAct F.esse)
    (hPre : PerfectionsOfEffectPreexistInCauseReading F.InAct F.CausesIn F.esse) : PerfectInFrame F IsGod := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse
open TruthCore.Case.Catholicism
open TruthCore.Case.Catholicism.AttributesFromEsse
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.GodMaximalCausal (GodCausesBeingOfAllOthers)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AttributesFromEsse
theorem fromSource (σ : Signature) {W T Respect : Type} {Principle : Type}
    (F : GradesFrame W σ.Being T Respect)
    (InPotency GoodIn : σ.Being → Respect → Prop)
    (ComponentOf : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect F.InAct)
      (IsSupremelyGood F.InAct GoodIn F.CausesIn F.esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod F.InAct F.MoreIn F.esse)
    (hSource : MaximeEnsCausesBeingOfAllReading F.InAct F.MoreIn F.CausesIn F.esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing F.CausesIn F.MoreIn F.esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hUniting : CompositeHasAUnitingCauseReading Composite F.CausesIn F.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading F.InAct F.esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading F.InAct F.CausesIn F.esse)
    (hGoodness : GoodnessIsActualityReading GoodIn F.InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection F.InAct F.CausesIn F.esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing F.InAct F.MoreIn F.esse F.PriorSimply)
    (hPrior : ClassicalAttributesLocalLogic.IndependentPriority F.InAct InPotency F.PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading F.InAct InPotency)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf F.PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    GodHasClassicalAttributes σ := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.MaximalBeingCauseExclusion
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.MaximalBeingCauseExclusion
theorem maximumHasNoDistinctEsseCause {Being Respect : Type}
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse) :
    MaximumHasNoDistinctEsseCause InAct MoreIn CausesIn esse := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.MaximalBeingCauseExclusion

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.MaximalBeingCauseExclusion
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.MaximalBeingCauseExclusion
theorem quartaViaWitness {Being Respect : Type}
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse) :
    MaximalCauseWithNoDistinctEsseCause InAct MoreIn CausesIn esse := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.MaximalBeingCauseExclusion

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributes
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributes
theorem godHasClassicalAttributes (σ : Signature) {Respect : Type}
    (InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (Composite Infinite Immutable Eternal HasIntellect HasWill : σ.Being → Prop)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite Immutable Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hInfinite : GodIsInfinite σ.IsGod Infinite)
    (hImmutable : GodIsImmutable σ.IsGod Immutable)
    (hEternal : GodIsEternal σ.IsGod Eternal)
    (hIntellect : GodHasIntellect σ.IsGod HasIntellect)
    (hWill : GodHasWill σ.IsGod HasWill) :
    GodHasClassicalAttributes σ := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributes

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesLocalLogic.Registration
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesLocalLogic
open TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesLocalLogic.Registration
theorem godHasClassicalAttributes (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hGenus : TruthCore.Case.Catholicism.ClassicalAttributesLocalLogic.MaximumCausesAll InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hLocal : TruthCore.Case.Catholicism.ClassicalAttributesLocalLogic.LocalLogic σ.IsGod InAct esseOf essenceOf)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hPrior : TruthCore.Case.Catholicism.ClassicalAttributesLocalLogic.IndependentPriority InAct InPotency PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    GodHasClassicalAttributes σ := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesLocalLogic.Registration

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesThroughGroupTwo
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesThroughGroupTwo
theorem godHasClassicalAttributes (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hIntellect : GodHasIntellect σ.IsGod HasIntellect)
    (hWill : GodHasWill σ.IsGod HasWill) :
    GodHasClassicalAttributes σ := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesThroughGroupTwo

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.IdentityWitness
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StrengthConsumers
open TruthCore.Results.Case.Catholicism.StrengthConsumers.IdentityWitness
theorem uniqueClassicalGodIdentityWithoutMotion (σ : Signature) {Respect : Type} {Principle : Type}
    [DecidableEq σ.Being] [DecidableEq Principle]
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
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
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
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
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.IdentityWitness

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.StageOneFull
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StrengthConsumers
open TruthCore.Results.Case.Catholicism.StrengthConsumers.StageOneFull
theorem stageOneFullDescriptionWithoutMotion {Being : Type} {Respect : Type}
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : Being → Being → Prop) (IsGod : Being → Prop)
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
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf IsGod)
 :
    GodExists IsGod := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.StageOneFull

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.RootFull
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StrengthConsumers
open TruthCore.Results.Case.Catholicism.StrengthConsumers.RootFull
theorem catholicismFullDescriptionWithoutMotion (σ : Signature) {Respect : Type}
    (InAct : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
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
    (hAttributes : GodHasClassicalAttributes σ)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.RootFull

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.RootIdentity
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StrengthConsumers
open TruthCore.Results.Case.Catholicism.StrengthConsumers.RootIdentity
theorem catholicismIdentityWithoutMotion (σ : Signature) {Respect : Type} {Principle : Type}
    [DecidableEq σ.Being] [DecidableEq Principle]
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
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
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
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
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.RootIdentity

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.GradedSupportFoundation
open TruthCore.Causality.BruteFoundationBoundary
open TruthCore.Causality.NecessaryRootFork
open TruthCore.Causality.NecessarilyUnderived
open TruthCore.Causality.NecessaryConcreteUnderived
open TruthCore.Causality.NecessarySupportCoverage
open TruthCore.Causality.GradedSupportFoundation
open TruthCore.Causality.GradedSupportFoundation.Control
open TruthCore.Causality.Round2Grounding (ActualGroundIsMoreInEsse)
open TruthCore.Causality.Round3FourthWay (NoInfiniteAscentInBeing)
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Results
open TruthCore.Results.Causality
open TruthCore.Results.Causality.GradedSupportFoundation
theorem everywhereAscentOfCause {W B R : Type} (m : Profile W B)
    (CausesIn : B → B → R → Prop) (MoreIn : R → B → B → Prop) (esse : R)
    (hCause : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hBridge : SupportIsDistinctEsseCauseEverywhere m CausesIn esse) :
    SupportAscendsInEsseEverywhere m MoreIn esse := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.GradedSupportFoundation

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.GradedSupportFoundation
open TruthCore.Causality.BruteFoundationBoundary
open TruthCore.Causality.NecessaryRootFork
open TruthCore.Causality.NecessarilyUnderived
open TruthCore.Causality.NecessaryConcreteUnderived
open TruthCore.Causality.NecessarySupportCoverage
open TruthCore.Causality.GradedSupportFoundation
open TruthCore.Causality.GradedSupportFoundation.Control
open TruthCore.Causality.Round2Grounding (ActualGroundIsMoreInEsse)
open TruthCore.Causality.Round3FourthWay (NoInfiniteAscentInBeing)
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Results
open TruthCore.Results.Causality
open TruthCore.Results.Causality.GradedSupportFoundation
theorem groundMoreInEsseOfCause {W B R : Type} (m : Profile W B) (w : W)
    (CausesIn : B → B → R → Prop) (MoreIn : R → B → B → Prop) (esse : R)
    (hCause : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hBridge : ActualGroundIsDistinctEsseCause m w CausesIn esse) :
    ActualGroundIsMoreInEsse m w MoreIn esse := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.GradedSupportFoundation

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.PriorityInBeing
open TruthCore.Causality.PriorityInBeing
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism (FirstUnmovedMoverIsPureAct MaximeEnsIsGod)
open TruthCore.Causality.Round2PerfectionPrimacy
open TruthCore.Causality.Round5Worklist (DependenceForBeingIsCausedBeing)
open TruthCore.Results
open TruthCore.Results.Causality
open TruthCore.Results.Causality.PriorityInBeing
theorem firstMoverIsFirstInBeing {Being : Type} {Respect : Type}
    (MovedIn : Being → Respect → Prop)
    (MovesIn : Being → Being → Respect → Prop)
    (InAct : Being → Respect → Prop)
    (CanBeWithout : Being → Being → Prop)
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
    (hPriorCause : PriorInBeingIsCauseOfBeing CanBeWithout CausesIn esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle) :
    FirstUnmovedMoverIsFirstInBeing MovedIn MovesIn CanBeWithout := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.PriorityInBeing

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.TermSenseForks4
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Causality.TermSenseForks
open TruthCore.Results
open TruthCore.Results.Causality
open TruthCore.Results.Causality.TermSenseForks4
theorem catholicismFromMaximeEnsCausingAll (σ : Signature) {Respect : Type}
    (InAct : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (hMaxime : MaximeEnsCausesBeingOfAllReading InAct MoreIn CausesIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hAttributes : GodHasClassicalAttributes σ)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  sorry
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.TermSenseForks4
