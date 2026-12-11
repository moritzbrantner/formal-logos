module

public import TruthCore.Results.Explanation.ExistenceAncestry.Solution
public import TruthCore.Results.Causality.PerfectionReturn.Solution
public import TruthCore.Results.Explanation.ProducerRoot.Solution
public import TruthCore.Results.Causality.UniqueRootPerfection.Solution
public import TruthCore.Results.Causality.PerfectRootPositiveIntellectWill.Solution
public import TruthCore.Results.Causality.RootDescription.Solution
public import TruthCore.Results.Explanation.LocalDescent.Solution
public import TruthCore.Results.Explanation.ProducerTransfer.Solution

@[expose] public section

namespace TruthCore.Results.Causality.RootDescription

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing
open TruthCore.Causality.RootDescription (UniqueDescription)
open TruthCore.Explanation.LocalDescent (LocalDescentAt)
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)
open TruthCore.Results.Explanation
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

/-- The attribute argument takes any producer of the necessary actual root. -/
theorem ofRoot {W B Principle Respect : Type}
    (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B Principle Respect)
    (GoodIn InPotency : B → Respect → Prop) (MoreIn : Respect → B → B → Prop)
    (PriorSimply ComponentOf : B → B → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : B → Prop)
    (root : NecessaryActualRootAt m w)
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
    (hEternity : ImmutableIsEternalReading InPotency Eternal) :
    UniqueDescription m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill := by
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
  exact describe m w p GoodIn InPotency MoreIn PriorSimply ComponentOf Composite MatterForm
    Infinite Eternal HasIntellect HasWill hPositive hActPrior hNotBoth hInfinity hEternity

/-- A witness to the description, before supplying either theological field.
The root is necessary relative to the frame. Its grounding priority is actual. -/
theorem fromLocalDescent {W B Principle Respect F : Type}
    (m : Profile W B) (w : W)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop)
    (p : PrimaPars.Question3.Article4.Profile B Principle Respect)
    (GoodIn InPotency : B → Respect → Prop) (MoreIn : Respect → B → B → Prop)
    (PriorSimply ComponentOf : B → B → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : B → Prop)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hLocal : LocalDescentAt (arenaOn m holds exist explains) w)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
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
    (hEternity : ImmutableIsEternalReading InPotency Eternal) :
    UniqueDescription m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill := by
  have root := LocalDescent.actualRoot m holds exist explains w hCoh hLocal hEarlier hSome hPath
  exact ofRoot m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
    Composite MatterForm Infinite Eternal HasIntellect HasWill root
    hEM hGenus hExisting hEsse hApproach hBeing hPreexist hGoodness hTransfer hUniting
    hKinds hPrior hNoComponent hIntellect hWill hActPrior hNotBoth hInfinity hEternity

open TruthCore.Causality.NecessaryClassicalGodRootControl (potency infinite eternal)
open TruthCore.Causality.RootPositiveIntellectWillControl
  (prior component profile composite matterForm intellect will)
open TruthCore.Explanation.ProducerTransfer (scene holds reasons arena)

/-- The entire argument can be applied where the recipient is contingent.
No name or signature appears in the conclusion or is required by the route. -/
theorem contingentRecipient :
    UniqueDescription scene false profile transferAct potency (transferMore true)
      prior component composite matterForm infinite eternal intellect will := by
  obtain ⟨⟨hc, hs, hn, he, hconc, hsome, hpath⟩, _, ground⟩ := ProducerTransfer.jointTest.1 true
  have earlier := ExistenceAncestry.ofProducers scene holds some reasons (transferCause true)
    false false hs hn he hconc
  have descent := LocalDescent.ofGlobal arena false hs
  obtain ⟨old, hActPrior, hNotBoth, hInfinity, hEternity, _⟩ :=
    (NecessaryClassicalGodRootControl.checks Classical.em).2.1
  obtain ⟨_, _, _, hGenus, _, _, hApproach, hBeing, hPreexist, hGoodness, hTransfer,
      hUniting, hKinds, _, hNoComponent, hIntellect, hWill⟩ := old
  exact fromLocalDescent scene false holds some reasons profile transferAct potency
    (transferMore true) prior component composite matterForm infinite eternal intellect will
    hc descent earlier hsome hpath Classical.em hGenus (fun _ _ => trivial) ground hApproach
    hBeing hPreexist hGoodness hTransfer hUniting hKinds
    (fun _ _ _ h => ⟨trivial, Or.inl rfl, Or.inl rfl, h⟩) hNoComponent hIntellect hWill
    hActPrior hNotBoth hInfinity hEternity

end TruthCore.Results.Causality.RootDescription
