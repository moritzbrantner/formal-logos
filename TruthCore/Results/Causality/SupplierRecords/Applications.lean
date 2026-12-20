module

public import TruthCore.Results.Causality.SupplierRecords.Solution

/-! What does the existence of a suitable topology amount to? The reverse
directions supply a topology from the desired individuals. -/

@[expose] public section
namespace TruthCore.Results.Causality.SupplierRecords
open TruthCore.Causality.SupplierRecords
open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.CompactAncestry (CompactPopulation)
open TruthCore.Causality.CompactSuppliers (CompactSupplies NecessarySupply ClosedPresence)
open TruthCore.Causality.SubtractionArgument (ConcretePresence)
open TruthCore.Causality.RetainedGround (Shared Retention)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual (AccessibleSuccessor AbsenceAmalgamation)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)

variable {W B : Type} (m : Profile W B) (w : W)

theorem closed : ClosedPresence m w (byAbsence m w) := by
  let _ := byAbsence m w
  intro v hv
  exact ⟨TopologicalSpace.GenerateOpen.basic _ ⟨v, hv, rfl⟩⟩

private theorem compactAt (s : Set B) (x : B) (mem : x ∈ s)
    (hx : ActualConcrete m w x) (hn : NecessaryAt m.ontic w x) :
    @IsCompact B (byAbsence m w) s := by
  let _ := byAbsence m w
  apply isCompact_iff_finite_subcover.mpr
  intro ι U ho cov
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cov mem)
  have every := neighbourhood m w x hx hn _ (ho i) hi
  exact ⟨{i}, fun y _ => Set.mem_iUnion₂.mpr ⟨i, by simp, every y⟩⟩

theorem ofIndividual (h : NecessaryConcreteAt m w) : CompactPopulation m w (byAbsence m w) := by
  obtain ⟨x, hc, he, hn⟩ := h
  exact compactAt m w _ x ⟨hc, he⟩ ⟨hc, he⟩ hn

theorem ofSupply (h : NecessarySupply m w) : CompactSupplies m w (byAbsence m w) := by
  intro x hx hn
  rcases Set.eq_empty_or_nonempty {y | ActualConcreteGround m w y x} with emp | inhabited
  · rw [emp]
    exact @isCompact_empty _ (byAbsence m w)
  obtain ⟨y, edge, necessary⟩ := h x hx hn inhabited
  exact compactAt m w _ y edge ⟨edge.1, edge.2.1⟩ necessary

theorem populationIff (access : AccessibleSuccessor m.ontic.frame w)
    (meet : AbsenceAmalgamation m.ontic.frame (ConcretePresence m) w)
    (shared : Shared m w) :
    (∃ T, ClosedPresence m w T ∧ CompactPopulation m w T) ↔ NecessaryConcreteAt m w := by
  constructor
  · rintro ⟨T, hp, hc⟩
    exact CompactSuppliers.individual _ _ _ (CompactSuppliers.witness m w T access meet hp) hc shared
  · exact fun h => ⟨_, closed m w, ofIndividual m w h⟩

theorem supplyIff (access : AccessibleSuccessor m.ontic.frame w)
    (meet : AbsenceAmalgamation m.ontic.frame (ConcretePresence m) w)
    (keep : Retention m w) :
    (∃ T, ClosedPresence m w T ∧ CompactSupplies m w T) ↔ NecessarySupply m w := by
  constructor
  · rintro ⟨T, hp, hc⟩
    exact CompactSuppliers.supply _ _ _ (CompactSuppliers.witness m w T access meet hp) hc keep
  · exact fun h => ⟨_, closed m w, ofSupply m w h⟩

open TruthCore.Causality.JointGroups (Exercise)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.CompactSuppliers.Model (topology)
open Filter Topology

/-- The limit has to belong to the actual population. No compactness or
separation axiom is required for this step. -/
theorem limit {E G S I : Type} [T : TopologicalSpace B]
    (e : Exercise B E G S) (esse : E → Prop) (hMatch : Matches m w e esse)
    (hClosed : ClosedRows m w T e esse) (hCover : FiniteCover m w e esse)
    (x : B) (hx : ActualConcrete m w x) (hn : NecessaryAt m.ontic w x)
    (y : B) (hy : ActualConcrete m w y) (l : Filter I) [l.NeBot] (f : I → B)
    (conv : Tendsto f l (𝓝 y)) (grounds : ∀ᶠ i in l, ActualConcreteGround m w (f i) x) :
    ActualConcreteGround m w y x := by
  obtain ⟨U, hu, eq⟩ := relative m w T e esse hMatch hClosed hCover x hx hn
  change y ∈ {z | ActualConcreteGround m w z x}
  rw [eq]
  refine ⟨hy, hu.mem_of_tendsto conv (grounds.mono ?_)⟩
  intro i hi
  change f i ∈ {z | ActualConcreteGround m w z x} at hi
  rw [eq] at hi
  exact hi.2

open Test

/-- In both assignments the sequence consists of actual grounds and
converges to a necessary actual root. Only its role as a supplier differs. -/
theorem sequence (on : Bool) :
    (∀ n : Nat, ActualConcreteGround (profile on) 0 (some (n + 1)) (some 0)) ∧
    Tendsto (fun n : Nat => some (n + 1)) atTop (@nhds _ topology none) ∧
    ActualRoot (profile on) 0 none ∧ NecessaryAt (profile on).ontic 0 none ∧
    (ActualConcreteGround (profile on) 0 none (some 0) ↔ on = true) := by
  obtain ⟨_, _, _, _, _, _, _, _, inputs, _⟩ := comparison.1 on
  refine ⟨inputs, ?_, ⟨⟨trivial, Or.inr trivial⟩, fun _ h => nomatch h.2.2.1.2.2.2⟩,
    fun _ _ => Or.inr trivial, ?_⟩
  · have t := OnePoint.tendsto_coe_infty (X := Nat)
    rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at t
    exact t.comp (tendsto_add_atTop_nat 1)
  · exact ⟨fun h => h.2.2.2.resolve_left (by simp), fun h =>
      ⟨trivial, Or.inr trivial, ⟨Or.inr trivial, Or.inl rfl, nofun, rfl⟩, Or.inr h⟩⟩

end TruthCore.Results.Causality.SupplierRecords
