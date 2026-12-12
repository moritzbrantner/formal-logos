module

public import TruthCore.Results.Causality.CompactGrades.Solution
public import TruthCore.Results.Causality.RootDescription.Applications
public import TruthCore.Results.Explanation.ContributionDescent.Solution
public import TruthCore.Case.Catholicism.AncestralEsseAttributes

@[expose] public section
namespace TruthCore.Results.Causality.CompactGrades
open TruthCore.Causality.CompactGrades
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.NecessaryClassicalGodRoot (NecessaryClassicalGodRootAt)
open TruthCore.Case.Catholicism.AncestralEsseAttributes (profileOf)
open TruthCore.Explanation.ContributionDescent (DeterminationAt)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)
open TruthCore.Results.Explanation
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

/-- From a source path for one contribution and a compact population of
bearers of esse to the named classical conclusion under the displayed
causal, attribute and interpretation rules. Grounding is evaluated at w.
Only the world-independent fields of G are used. Its history plays no role. -/
theorem classicalSource {W V T P R F : Type} (σ : Signature)
    (m : Profile W σ.Being) (w : W)
    (holds : W → F → Prop) (exist : σ.Being → F) (explains : W → F → F → Prop)
    (G : GradesFrame V σ.Being T R) (τ : TopologicalSpace σ.Being)
    (essenceOf esseOf : σ.Being → P) (suff : σ.Being → Prop)
    (GoodIn InPotency : σ.Being → R → Prop) (ComponentOf : σ.Being → σ.Being → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hDet : DeterminationAt (arenaOn m holds exist explains) w m.concrete)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (hPath : NecessarySupportHasReasonPath m w exist explains)
    (hCompact : CompactBearers G τ) (hOpen : OpenBelow G τ) (hCycle : NoCycle G)
    (hAct : MoreSuchHasThePerfectionReading G.InAct G.MoreIn)
    (hEM : ExcludedMiddle)
    (hGenus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (hExisting : ExistingInActAt m.ontic G.InAct G.esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w G.CausesIn G.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading G.InAct G.CausesIn G.esse)
    (hGoodness : GoodnessIsActualityReading GoodIn G.InAct)
    (hTransfer : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite G.CausesIn G.esse)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading MatterForm Composite essenceOf esseOf)
    (hPrior : SimplyPriorIsActualConcreteGround m w G.PriorSimply)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf G.PriorSimply)
    (hIntellect : ImmaterialIsIntellectualReading MatterForm HasIntellect ComponentOf)
    (hWill : WillFollowsIntellectReading HasIntellect HasWill)
    (hActPrior : ActSimplyPriorToPotencyReading G.InAct InPotency G.PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading G.InAct InPotency)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNaming : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse
      ComponentOf σ.IsGod)
    (hGodMaximal : GodIsMaximalInBeing σ.IsGod G.InAct G.MoreIn G.esse)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect G.InAct)
      (IsSupremelyGood G.InAct GoodIn G.CausesIn G.esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill) :
    NecessaryClassicalGodRootAt σ m w (profileOf G essenceOf esseOf suff)
      GoodIn InPotency G.MoreIn G.PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill := by
  let p := profileOf G essenceOf esseOf suff
  have root := ContributionDescent.actualRoot m holds exist explains w
    hCoh hDet hEarlier hSome hPath
  have hApproach := maximal G τ hCompact hOpen hCycle hAct
  have desc := RootDescription.ofRoot m w p GoodIn InPotency G.MoreIn G.PriorSimply ComponentOf
    Composite MatterForm Infinite Eternal HasIntellect HasWill root
    hEM hGenus hExisting hEsse hApproach hBeing hPreexist hGoodness hTransfer hUniting
    hKinds hPrior hNoComponent hIntellect hWill hActPrior hNotBoth hInfinity hEternity
  exact RootDescription.identify σ m w p GoodIn InPotency G.MoreIn G.PriorSimply ComponentOf
    Composite MatterForm Infinite Eternal HasIntellect HasWill desc hEM hGenus hEsse
    hNaming hGodMaximal hSuffice

open TruthCore.Causality.CartesianAdequacy (gradesOf)
open TruthCore.Causality.NecessaryClassicalGodRootControl (signature potency infinite eternal)
open TruthCore.Causality.RootPositiveIntellectWillControl
  (prior component profile composite matterForm intellect will)
open TruthCore.Explanation.ProducerTransfer (scene holds reasons arena)

theorem transferFinite : Set.Finite (Set.univ : Set TransferRole) := by
    have hf := (((Set.finite_singleton TransferRole.recipient).insert .supporter).insert
      .producer).insert .source
    apply hf.subset
    intro x _
    cases x <;> simp

/-- The standing contingent-recipient model satisfies the combined hypotheses. -/
theorem application :
    NecessaryClassicalGodRootAt signature scene false profile transferAct potency
      (transferMore true) prior component composite matterForm infinite eternal intellect will := by
  let G := {gradesOf transferAct (transferMore true) (transferCause true) false with
    PriorSimply := prior}
  let : TopologicalSpace TransferRole := ⊥
  have compact : CompactBearers G ⊥ := by
    exact (transferFinite.subset (Set.subset_univ _)).isCompact
  have ac : NoCycle G :=
    acyclic (E := transferMore true false) (fun _ => Nat.lt_irrefl _)
      (fun h k => Nat.lt_trans k h)
  obtain ⟨⟨hc, hs, hn, he, hconc, hsome, hpath⟩, _, ground⟩ := ProducerTransfer.jointTest.1 true
  have earlier := ExistenceAncestry.ofProducers scene holds some reasons (transferCause true)
    false false hs hn he hconc
  have descent := LocalDescent.ofGlobal arena false hs
  obtain ⟨old, hActPrior, hNotBoth, hInfinity, hEternity, naming, converse, attrs⟩ :=
    (NecessaryClassicalGodRootControl.checks Classical.em).2.1
  obtain ⟨_, _, _, hGenus, _, _, _, hBeing, hPreexist, hGoodness, hTransfer,
      hUniting, hKinds, _, hNoComponent, hIntellect, hWill⟩ := old
  have op : OpenBelow G ⊥ := fun _ => trivial
  exact classicalSource signature scene false holds some reasons G ⊥ profile.essenceOf
    profile.esseOf (fun _ => False) transferAct potency component composite matterForm
    infinite eternal intellect will hc (ContributionDescent.ofLocal arena false scene.concrete descent)
    earlier hsome hpath compact op ac (fun _ _ _ _ => trivial)
    Classical.em hGenus (fun _ _ => trivial) ground hBeing hPreexist hGoodness hTransfer
    hUniting hKinds (fun _ _ _ h => ⟨trivial, Or.inl rfl, Or.inl rfl, h⟩)
    hNoComponent hIntellect hWill hActPrior hNotBoth hInfinity hEternity naming converse attrs

end TruthCore.Results.Causality.CompactGrades
