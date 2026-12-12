module

public import TruthCore.Results.Causality.PopulationPaths.Solution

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

end TruthCore.Results.Causality.PopulationPaths
