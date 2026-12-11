module

public import TruthCore.Results.Explanation.ProducerRoot.Solution
public import TruthCore.Results.Causality.UniqueRootPerfection.Solution
public import TruthCore.Results.Causality.PerfectRootPositiveIntellectWill.Solution
public import TruthCore.Results.Causality.ClassicalGodFromPositiveRoot.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.ProducerTransfer

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing
open TruthCore.Causality.NecessaryClassicalGodRoot
open TruthCore.Causality.Round2Grounding (EsseCausesAreConcrete)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

/-- Worked path through results 869d5a7a, 8e80f525, d8f8398f, fa9d868b
and 6d5e7fdc. The selected root need not be unsupported at other worlds.
The proof retains the naming, attribute and cognitive bridges as inputs. -/
theorem classicalOfProducerInputs {W Principle Respect F : Type} (σ : Signature)
    (m : Profile W σ.Being) (w : W)
    (holds : W → F → Prop) (exist : σ.Being → F) (explains : W → F → F → Prop)
    (p : PrimaPars.Question3.Article4.Profile σ.Being Principle Respect)
    (GoodIn InPotency : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (PriorSimply ComponentOf : σ.Being → σ.Being → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hSound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (hNec : ContingentExistenceNecessitatedAt (arenaOn m holds exist explains) w)
    (hEx : ContingentExistenceReasonsAreExercisesAt (arenaOn m holds exist explains)
      p.CausesIn p.esse w)
    (hConc : EsseCausesAreConcrete m p.CausesIn p.esse)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (hPath : NecessarySupportHasReasonPath m w exist explains)
    (hEM : ExcludedMiddle)
    (hGenus : MaximumInBeingCausesAllBeingsReading p.InAct MoreIn p.CausesIn p.esse)
    (hExisting : ExistingInActAt m.ontic p.InAct p.esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (hApproach : GradesToMaximumAtBeing p.InAct MoreIn p.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading p.InAct p.esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading p.InAct p.CausesIn p.esse)
    (hGoodness : GoodnessIsActualityReading GoodIn p.InAct)
    (hTransfer : UniversalCauseTransfersPerfections p.InAct p.CausesIn p.esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite p.CausesIn p.esse)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading MatterForm Composite p.essenceOf p.esseOf)
    (hPrior : SimplyPriorIsActualConcreteGround m w PriorSimply)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hIntellect : ImmaterialIsIntellectualReading MatterForm HasIntellect ComponentOf)
    (hWill : WillFollowsIntellectReading HasIntellect HasWill)
    (hActPrior : ActSimplyPriorToPotencyReading p.InAct InPotency PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading p.InAct InPotency)
    (hInfinity : SubsistentBeingIsInfiniteReading p.essenceOf p.esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNaming : GodNamesTheFullyDescribedPrinciple p.InAct MoreIn p.CausesIn p.esse ComponentOf σ.IsGod)
    (hGodMaximal : GodIsMaximalInBeing σ.IsGod p.InAct MoreIn p.esse)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect p.InAct)
      (IsSupremelyGood p.InAct GoodIn p.CausesIn p.esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill) :
    NecessaryClassicalGodRootAt σ m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill := by
  have root := ProducerRoot.actualRoot m holds exist explains p.CausesIn p.esse w
    hCoh hSound hNec hEx hConc hSome hPath
  have unique := ProducerRoot.uniqueRoot m w p.InAct MoreIn p.CausesIn p.esse
    root hEM hGenus hExisting hEsse hApproach
  have hPerfect :=
    TruthCore.Results.Causality.UniqueRootPerfection.derive
      m w p.InAct MoreIn p.CausesIn p.esse unique hEM hGenus hExisting hEsse
      hApproach hBeing hPreexist
  have hPositive :=
    TruthCore.Results.Causality.PerfectRootPositiveIntellectWill.derive
      m w p GoodIn MoreIn PriorSimply ComponentOf Composite MatterForm HasIntellect HasWill
      hPerfect hEM hGenus hEsse hBeing hGoodness hTransfer hUniting hKinds hPrior
      hNoComponent hIntellect hWill
  exact TruthCore.Results.Causality.ClassicalGodFromPositiveRoot.derive
    σ m w p GoodIn InPotency MoreIn PriorSimply ComponentOf Composite MatterForm
    Infinite Eternal HasIntellect HasWill hPositive hEM hGenus hEsse hActPrior hNotBoth
    hInfinity hEternity hNaming hGodMaximal hSuffice

end TruthCore.Results.Explanation.ProducerTransfer
