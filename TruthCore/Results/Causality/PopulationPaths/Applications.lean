module

public import TruthCore.Results.Causality.PopulationPaths.Solution
public import TruthCore.Results.Causality.RootRequirements.Solution
public import TruthCore.Causality.CompactSuppliers

/-! Worked applications of the path argument. -/
@[expose] public section
namespace TruthCore.Results.Causality.PopulationPaths
open TruthCore.Causality.PopulationPaths (Linked Upward)
open TruthCore.Causality.PopulationPaths.Control (exchange)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.SubtractionArgument (ConcretePresence NoNewcomer)
open TruthCore.Causality.RootCoexistence (Local)
open TruthCore.Causality.RetainedGround (Shared Retention)
open TruthCore.Causality.RetainedGround.Model (table)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)

/-- In the disconnected example a recipient survives with a new ground.
The actual ground itself is absent in the other population. -/
theorem recipient :
    NecessaryAt exchange.ontic false none ∧ Shared exchange false ∧ ¬ Retention exchange false := by
  refine ⟨fun _ _ => Or.inl rfl, fun _ _ => ⟨none, ⟨trivial, Or.inl rfl⟩, Or.inl rfl⟩, ?_⟩
  intro keep
  have ground := (tests.2.1.2.2.2.1 false).2
  obtain ⟨y, hy, there⟩ := keep none ⟨trivial, Or.inl rfl⟩ ⟨_, ground⟩ true trivial (Or.inl rfl)
  have nonempty : y ≠ none := hy.2.2.2.2.1
  exact Bool.false_ne_true (Option.some.inj
    (((show y = none ∨ y = some false from hy.2.1).resolve_left nonempty).symm.trans
      ((show y = none ∨ y = some true from there).resolve_left nonempty)))

/-- Each world has zero, a positive number, and optionally its successor.
Each positive number present receives its existence from zero. -/
def adjacent : Profile (Nat × Bool) Nat :=
  table (fun v x => x = 0 ∨ x = v.1 + 1 ∨ (v.2 = true ∧ x = v.1 + 2))
    (fun y x => y = 0 ∧ x ≠ 0)

/-- At the worlds with sole dependents 1 and 3 there is neither a
common accessible subpopulation nor a common accessible extension. -/
theorem bySteps :
    Local adjacent (0, false) ∧ Upward adjacent (0, false) ∧
    Linked adjacent.ontic.frame (ConcretePresence adjacent) (0, false) ∧
    (∀ v, ¬ (NoNewcomer adjacent (0, false) v ∧ NoNewcomer adjacent (2, false) v)) ∧
    (∀ v, ¬ (NoNewcomer adjacent v (0, false) ∧ NoNewcomer adjacent v (2, false))) ∧
    NecessaryActualRootAt adjacent (0, false) := by
  have root (v : Nat × Bool) : ActualRoot adjacent v 0 :=
    ⟨⟨trivial, Or.inl rfl⟩, fun _ h => h.2.2.2.2.2 rfl⟩
  have hl : Local adjacent (0, false) := by
    intro v _
    refine ⟨0, root v, fun x hx => ?_⟩
    by_contra hn
    exact hx.2 0 ⟨trivial, Or.inl rfl, Or.inl rfl, hx.1.2, rfl, hn⟩
  have hu : Upward adjacent (0, false) := by
    intro u v _ _ _ x hx
    obtain ⟨_, _, uniq⟩ := hl u trivial
    exact (show 0 = x from (uniq 0 (root u)).trans (uniq x hx).symm) ▸ root v
  have hp : Linked adjacent.ontic.frame (ConcretePresence adjacent) (0, false) := by
    let node (w : Nat × Bool) : {v // adjacent.ontic.frame.access (0, false) v} := ⟨w, trivial⟩
    let step := fun a b : {v // adjacent.ontic.frame.access (0, false) v} =>
      NoNewcomer adjacent b.val a.val
    have grow (n : Nat) : step (node (n, false)) (node (n, true)) := by
      intro x hx
      simp [node, ConcretePresence, adjacent, table] at hx ⊢
      exact hx.imp_right Or.inl
    have next (n : Nat) : step (node (n + 1, false)) (node (n, true)) := by
      intro x hx
      simp [node, ConcretePresence, adjacent, table] at hx ⊢
      exact hx.imp_right Or.inr
    have reach (n : Nat) : Relation.EqvGen step (node (0, false)) (node (n, false)) := by
      induction n with
      | zero => exact .refl _
      | succ n ih =>
        exact .trans _ _ _ (.trans _ _ _ ih (.rel _ _ (grow n))) (.symm _ _ (.rel _ _ (next n)))
    have all (v) : Relation.EqvGen step (node (0, false)) v := by
      rcases v with ⟨⟨n, _ | _⟩, _⟩
      · exact reach n
      · exact .trans _ _ _ (reach n) (.rel _ _ (grow n))
    exact fun u v => .trans _ _ _ (.symm _ _ (all u)) (all v)
  refine ⟨hl, hu, hp, ?_, ?_, necessary _ _ trivial hl hp hu⟩
  · rintro ⟨n, b⟩ ⟨h, k⟩
    have h1 := (h (n+1) ⟨trivial, Or.inr (.inl rfl)⟩).2
    have h3 := (k (n+1) ⟨trivial, Or.inr (.inl rfl)⟩).2
    simp [adjacent, table] at h1 h3
    omega
  · rintro ⟨n, b⟩ ⟨h, k⟩
    have h1 := (h 1 ⟨trivial, Or.inr (.inl rfl)⟩).2
    have h3 := (k 3 ⟨trivial, Or.inr (.inl rfl)⟩).2
    simp [adjacent, table] at h1 h3
    omega

open TruthCore.Causality.RetainedGround.Model (fork Role)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.CompactSuppliers (NecessarySupply)
open TruthCore.Causality.RootRequirements (actual)
open TruthCore.Causality.NecessarilyUnderived (ActualReflexive)
open TruthCore.Modal.PopulationRequirements (Sound Survival DirectedRequirements Thinning)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual (AbsenceAmalgamation)

/-- The same fork supports the path argument but lacks a necessary
immediate supplier of its recipient. Checking the path inputs here
already identifies the source throughout. -/
theorem alternatingPaths :
    ActualReflexive fork.ontic none ∧ Local fork none ∧ Upward fork none ∧
    Linked fork.ontic.frame (ConcretePresence fork) none ∧
    NecessaryActualRootAt fork none ∧
    ¬ AbsenceAmalgamation fork.ontic.frame (ConcretePresence fork) none ∧
    Sound (actual fork none) fork.ontic.frame (ConcretePresence fork) none ∧
    Survival (actual fork none) fork.ontic.frame (ConcretePresence fork) none ∧
    ¬ Thinning (actual fork none) fork.ontic.frame (ConcretePresence fork) none ∧
    ¬ DirectedRequirements (actual fork none) ∧
    NecessaryAt fork.ontic none Role.recipient ∧
    (∃ y, ActualConcreteGround fork none y Role.recipient) ∧ ¬ NecessarySupply fork none := by
  obtain ⟨_, _, _, _, _, always, contingent, supply⟩ := RetainedGround.alternation
  obtain ⟨_, sound, survives, nd, nt, na⟩ := RootRequirements.alternationTest
  have root (v) : ActualRoot fork v Role.source := by
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    rintro y ⟨_, _, _, _, edge⟩
    cases y <;> cases edge
  have only (v x) (hx : ActualRoot fork v x) : x = Role.source := by
    cases x with
    | source => rfl
    | middle b => exact (hx.2 Role.source ⟨trivial, trivial, trivial, hx.1.2, trivial⟩).elim
    | recipient =>
      obtain ⟨y, hy⟩ := supply v
      exact (hx.2 y hy).elim
  have hl : Local fork none := fun v _ => ⟨Role.source, root v, only v⟩
  have hu : Upward fork none :=
    fun u v _ _ _ x hx => (only u x hx).symm ▸ root v
  -- Adding the permanent source and recipient preserves every inclusion
  -- between the populations of intermediaries in the two-singleton model.
  have hp : Linked fork.ontic.frame (ConcretePresence fork) none := by
    intro u v
    refine Relation.EqvGen.mono ?_ u v (pairLinked false none u v)
    intro a b inc x hx
    cases x with
    | source | recipient => exact ⟨trivial, trivial⟩
    | middle i => exact ⟨trivial, (inc i ⟨trivial, hx.2⟩).2⟩
  refine ⟨trivial, hl, hu, hp, necessary fork none trivial hl hp hu, na,
    sound, survives, nt, nd, always, supply none, ?_⟩
  intro keep
  obtain ⟨y, hy, persists⟩ :=
    keep Role.recipient ⟨trivial, trivial⟩ always (supply none)
  exact contingent y hy persists

end TruthCore.Results.Causality.PopulationPaths
