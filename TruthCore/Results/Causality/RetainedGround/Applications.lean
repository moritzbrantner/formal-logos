module

public import TruthCore.Results.Causality.CompactGrades.Applications
public import TruthCore.Results.Causality.RetainedGround.Solution
public import TruthCore.Results.Causality.NecessaryClassicalGodRootGodExists.Solution
public import TruthCore.Results.Causality.MaximumCausation.Solution
public import TruthCore.Results.Causality.ActualRootUniqueness.Solution

@[expose] public section
namespace TruthCore.Results.Causality.RetainedGround
open TruthCore.Causality.RetainedGround
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.SourceForest (WeaklyConnected)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)
open TruthCore.Causality.WholeRosterFoundation (WholeRosterNotTrapped)
open TruthCore.Causality.NecessaryRootFork (ActualGroundingWF)
open TruthCore.Causality.CompactGrades
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.NecessaryClassicalGodRoot (NecessaryClassicalGodRootAt)
open TruthCore.Case.Catholicism.AncestralEsseAttributes (profileOf)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

/-- Joint application of the descent, maximum and causal arguments. A single
accessible world (here w) supplies the initial actual population. No other
world's grounding relation is used. G supplies only its tenseless fields. -/
theorem classicalSource {W V T P R : Type} (σ : Signature)
    (m : Profile W σ.Being) (w : W)
    (G : GradesFrame V σ.Being T R) (τ : TopologicalSpace σ.Being)
    (essenceOf esseOf : σ.Being → P) (suff : σ.Being → Prop)
    (GoodIn InPotency : σ.Being → R → Prop) (ComponentOf : σ.Being → σ.Being → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (hRef : m.ontic.frame.access w w) (hStart : SharedStart m w) (hKeep : Retention m w)
    (hCompact : CompactBearers G τ) (hOpen : OpenBelow G τ) (hCycle : NoCycle G)
    (hAct : MoreSuchHasThePerfectionReading G.InAct G.MoreIn)
    (hEM : ExcludedMiddle)
    (hExclusion : MaximumHasNoDistinctEsseCause G.InAct G.MoreIn G.CausesIn G.esse)
    (hCompose : ActualEsseCauseComposes (profileOf G essenceOf esseOf suff))
    (hConnect : WeaklyConnected (graph (profileOf G essenceOf esseOf suff)))
    (hFork : LocalForksJoin (graph (profileOf G essenceOf esseOf suff)))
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
      Composite MatterForm Infinite Eternal HasIntellect HasWill ∧
    GodExists σ.IsGod := by
  let p := profileOf G essenceOf esseOf suff
  have hGenus := MaximumCausation.universal p G.MoreIn hExclusion hCompose hConnect hFork
  have hApproach := CompactGrades.maximal G τ hCompact hOpen hCycle hAct
  obtain ⟨x, -, ha⟩ := hStart w hRef
  have whole : WholeRosterNotTrapped m w := by
    intro _ trap
    induction ha with
    | intro y _ ih => exact trap.1 y trivial (fun ⟨z, hz⟩ => ih z hz)
  have unique := ActualRootUniqueness.uniqueRoot m w G.InAct G.MoreIn G.CausesIn G.esse
    ⟨x.val, x.property⟩ whole hEM hGenus hExisting hEsse hApproach
  have root := necessary m w unique hStart hKeep
  have desc := RootDescription.ofRoot m w p GoodIn InPotency G.MoreIn G.PriorSimply ComponentOf
    Composite MatterForm Infinite Eternal HasIntellect HasWill root
    hEM hGenus hExisting hEsse hApproach hBeing hPreexist hGoodness hTransfer hUniting
    hKinds hPrior hNoComponent hIntellect hWill hActPrior hNotBoth hInfinity hEternity
  have named := RootDescription.identify σ m w p GoodIn InPotency G.MoreIn G.PriorSimply ComponentOf
    Composite MatterForm Infinite Eternal HasIntellect HasWill desc hEM hGenus hEsse
    hNaming hGodMaximal hSuffice
  exact ⟨named, NecessaryClassicalGodRootGodExists.godExists σ m w p GoodIn InPotency
    G.MoreIn G.PriorSimply ComponentOf Composite MatterForm Infinite Eternal HasIntellect
    HasWill named⟩

open TruthCore.Causality.NecessaryClassicalGodRootControl (signature potency infinite eternal)
open TruthCore.Causality.RootPositiveIntellectWillControl
  (prior component profile composite matterForm intellect will)
open TruthCore.Explanation.ProducerTransfer (scene)

open TruthCore.Causality.Round2ExistenceAct (ActOfEsseSufficesForExistenceAt)
open TruthCore.Causality.SubtractionArgument (ConcretePresence)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual (DeDicto)

/-- One fixed assignment relates existence to act at every successor.
The reverse implication is assumed only at false. -/
def sceneGrades : GradesFrame Bool TransferRole Unit Bool where
  history := {ontic := scene.ontic, IsAt := fun _ _ _ => True, now := ()}
  GivesAt := fun _ _ _ _ => False
  CausesIn := transferCause true
  MovesIn := fun _ _ _ => False
  DependsForBeing := fun _ _ => False
  PriorSimply := prior
  esse := false
  InAct := transferAct
  MoreIn := transferMore true

theorem actTest :
    DeDicto scene.ontic.frame (ConcretePresence scene) false ∧
    Across scene false sceneGrades ∧
    ActOfEsseSufficesForExistenceAt scene.ontic sceneGrades.InAct sceneGrades.esse false ∧
    Shared scene false ∧ scene.ontic.ExistsAt false .recipient ∧
    scene.ontic.frame.access false true ∧ ¬ scene.ontic.ExistsAt true .recipient := by
  have pop : DeDicto scene.ontic.frame (ConcretePresence scene) false :=
    fun _ _ => ⟨.source, trivial, Or.inr (by decide)⟩
  have act : Across scene false sceneGrades := fun _ _ _ _ => trivial
  have here : ActOfEsseSufficesForExistenceAt scene.ontic sceneGrades.InAct sceneGrades.esse
      false := fun _ _ => Or.inl rfl
  exact ⟨pop, act, here, shared scene false sceneGrades pop act here, Or.inl rfl, trivial,
    fun h => h.elim (Ne.symm Bool.false_ne_true) (fun ne => ne rfl)⟩

/-- The standing contingent-recipient model satisfies the combined hypotheses. -/
theorem application :
    NecessaryClassicalGodRootAt signature scene false profile transferAct potency
      (transferMore true) prior component composite matterForm infinite eternal intellect will ∧
    GodExists signature.IsGod := by
  let G := sceneGrades
  let : TopologicalSpace TransferRole := ⊥
  have compact : CompactBearers G ⊥ := by
    exact (CompactGrades.transferFinite.subset (Set.subset_univ _)).isCompact
  have ac : NoCycle G :=
    CompactGrades.acyclic (E := transferMore true false) (fun _ => Nat.lt_irrefl _)
      (fun h k => Nat.lt_trans k h)
  have wf : ActualGroundingWF scene false := by
    apply NecessarySupportCoverage.wf_of_rank _
      (fun x => 4 - transferRank true false x.val)
    rintro ⟨a, _⟩ ⟨b, _⟩ h
    have link : transferCause true a b false := h.2
    cases a <;> cases b <;> simp_all [transferCause, transferRank]
  have sh : Shared scene false :=
    fun _ _ => ⟨.source, ⟨trivial, Or.inl rfl⟩, Or.inr (by decide)⟩
  have keep : Retention scene false := by
    rintro x _ ⟨y, _, _, _, h⟩ _ _ _
    have ne : x ≠ .source := by
      rcases (show transferCause true y x false from h) with h | h
      · exact h.2
      · rw [h.2]
        decide
    exact ⟨.source, ⟨trivial, Or.inl rfl, Or.inl rfl, Or.inl ⟨rfl, ne⟩⟩, Or.inr (by decide)⟩
  obtain ⟨exclusion, compose, conn, join, _⟩ := MaximumCausation.tests.1
  obtain ⟨_, _, ground⟩ := TruthCore.Results.Explanation.ProducerTransfer.jointTest.1 true
  obtain ⟨old, hActPrior, hNotBoth, hInfinity, hEternity, naming, converse, attrs⟩ :=
    (NecessaryClassicalGodRootControl.checks Classical.em).2.1
  obtain ⟨_, _, _, _, _, _, _, hBeing, hPreexist, hGoodness, hTransfer,
      hUniting, hKinds, _, hNoComponent, hIntellect, hWill⟩ := old
  have op : OpenBelow G ⊥ := fun _ => trivial
  exact classicalSource signature scene false G ⊥ profile.essenceOf profile.esseOf
    (fun _ => False) transferAct potency component composite matterForm infinite eternal
    intellect will trivial (start scene false sh wf) keep compact op ac (fun _ _ _ _ => trivial)
    Classical.em exclusion compose conn join (fun _ _ => trivial) ground hBeing hPreexist
    hGoodness hTransfer hUniting hKinds (fun _ _ _ h => ⟨trivial, Or.inl rfl, Or.inl rfl, h⟩)
    hNoComponent hIntellect hWill hActPrior hNotBoth hInfinity hEternity naming converse attrs

open TruthCore.Causality.ClosedGroundingRoots.Control (limitGrounder)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot)
open TruthCore.Causality.ActualCommonRoot (ActualCommonRootAt)
open TruthCore.Causality.SubtractionArgument (NoNewcomer)

/-- Keep the limit and all positive indices. Index zero is new at true. -/
def extension : Profile Bool (Option Nat) :=
  Model.table (fun v x => v = true ∨ x ≠ some 0) (limitGrounder.grounds ())

/-- The modal step permits both new concrete individuals and endless
descent away from the selected start. This is a test of the modal premises
alone, with no assignment of grades or attributes. -/
theorem extensionTest :
    ActualCommonRootAt extension false ∧ SharedStart extension false ∧
    Retention extension false ∧ ¬ NoNewcomer extension false true ∧
    ¬ ActualGroundingWF extension false := by
  have root : ActualRoot extension false none := by
    refine ⟨⟨trivial, Or.inr nofun⟩, ?_⟩
    rintro y ⟨_, _, _, _, (⟨_, h⟩ | ⟨_, _, h⟩)⟩
    · exact h rfl
    · cases h
  have common : ActualCommonRootAt extension false := by
    refine ⟨none, root, ?_⟩
    rintro (_|n) hx
    · exact Or.inl rfl
    · exact Or.inr ⟨trivial, Or.inr nofun, Or.inr nofun, hx.2, Or.inl ⟨rfl, nofun⟩⟩
  have nec : NecessaryActualRootAt extension false :=
    ⟨none, root, fun _ _ => Or.inr nofun⟩
  obtain ⟨s, k⟩ := (comparisons.1 Bool (Option Nat) extension false common).mp nec
  refine ⟨common, s, k, ?_, ?_⟩
  · intro no
    exact (no (some 0) ⟨trivial, Or.inl rfl⟩).2.elim Bool.false_ne_true (fun h => h rfl)
  · let pos (n : Nat) : {x // ActualConcrete extension false x} :=
      ⟨some (n+1), trivial, Or.inr (by simp)⟩
    apply NecessarySupportCoverage.not_wf_of_pred _
      (fun x => ∃ n, x = pos n) _ (pos 0) ⟨0, rfl⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨pos (n+1), ⟨n+1, rfl⟩, (pos (n+1)).property.2, (pos n).property.2,
      Or.inr ⟨n+1, rfl, rfl⟩⟩

end TruthCore.Results.Causality.RetainedGround
