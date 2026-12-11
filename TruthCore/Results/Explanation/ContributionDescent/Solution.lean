module

public import TruthCore.Explanation.ContributionDescent
public import TruthCore.Results.Causality.WorldSourceRegress.Solution
public import TruthCore.Results.Explanation.ExistenceAncestry.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.ContributionDescent

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.LocalDescent
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Logic.RootDescent
open TruthCore.Logic.Regress (Graph)
open TruthCore.Causality (FiniteCausalPath)
open TruthCore.Causality.WorldSourceRegress (SourcePath)
open TruthCore.Explanation.ContributionDescent
open TruthCore.Explanation.ContributionDescent.Model
open TruthCore.Explanation.LocalDescent.Example (mixed)
open TruthCore.Explanation.ExistenceAncestry.Control (regress step chain)

/-- The least fixed point tests inclusion in all solutions. The converse
walks the path in any given solution. -/
theorem forced_iff_path (B : Type) (G : Graph B) (x : B) :
    Forced G G.Source x ↔ SourcePath G x := by
  constructor
  · intro h
    have least := h _ (G.transmission G.Source).map_lfp
    rw [← G.grounded_eq_lfp] at least
    exact TruthCore.Results.Causality.FiniteGroundingHasSource.finiteGroundingHasSource
      B G.edge G.Source x least
  · rintro ⟨s, path, hs⟩ S hS
    induction path with
    | same => rw [← hS]; exact Or.inl hs
    | link e _ ih => rw [← hS]; exact Or.inr ⟨_, e, ih hs⟩

theorem ofLocal {W B F : Type} (A : Arena W B F) (w : W) (concrete : B → Prop)
    (hLocal : LocalDescentAt A w) : DeterminationAt A w concrete := by
  intro hSome
  obtain ⟨z, hz, hacc, ht⟩ := hLocal hSome
  refine ⟨z, hz, ht, (forced_iff_path _ _ _).mpr ?_⟩
  exact TruthCore.Results.Causality.WorldSourceRegress.sourcePath_of_acc _ _
    (Subrelation.accessible (fun {_ _} h => h.1) hacc)

private theorem endpoints {W B F : Type} (A : Arena W B F) (w : W) (c : B → Prop)
    {z x : B} (path : FiniteCausalPath (graph A w c).edge z x) :
    x = z ∨ (graph A w c).edge x z := by
  induction path with
  | same => exact Or.inl rfl
  | link edge _ ih =>
    rcases ih with rfl | prior
    · exact Or.inr edge
    · exact Or.inr ⟨Relation.TransGen.trans prior.1 edge.1, prior.2⟩

/-- Keep the source on the same path to the selected contingent fact. -/
theorem sourceOnPath {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hDet : DeterminationAt (arenaOn m holds exist explains) w m.concrete)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w) :
    ∃ z x, Contingent (arenaOn m holds exist explains) w (exist z) ∧
      Earlier (arenaOn m holds exist explains) w x z ∧
      m.concrete x ∧ m.ontic.ExistsAt w x ∧ NecessaryAt m.ontic w x ∧
      (graph (arenaOn m holds exist explains) w m.concrete).Source x := by
  let A := arenaOn m holds exist explains
  obtain ⟨z, hz, ht, hd⟩ := hDet hSome
  obtain ⟨x, path, hs⟩ := (forced_iff_path _ _ _).mp hd
  have hnc : ¬ Contingent A w (exist x) := by
    intro hc
    obtain ⟨y, hy⟩ := hEarlier x hc
    exact hs ⟨y, hy⟩
  have e := (endpoints A w m.concrete path).resolve_left (fun h => hnc (h ▸ hz))
  have hx := ht x e.1
  refine ⟨z, x, hz, e.1, e.2.resolve_right hnc, (hCoh w x).mp hx, ?_, hs⟩
  intro v hv
  by_contra hn
  exact hnc ⟨hx, v, hv, fun h => hn ((hCoh v x).mp h)⟩

theorem necessaryConcrete {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hDet : DeterminationAt (arenaOn m holds exist explains) w m.concrete)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w) :
    NecessaryConcreteAt m w := by
  obtain ⟨_, x, _, _, hc, he, hn, _⟩ :=
    sourceOnPath m holds exist explains w hCoh hDet hEarlier hSome
  exact ⟨x, hc, he, hn⟩

theorem actualRoot {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hDet : DeterminationAt (arenaOn m holds exist explains) w m.concrete)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (hPath : NecessarySupportHasReasonPath m w exist explains) :
    NecessaryActualRootAt m w := by
  obtain ⟨_, x, _, _, hc, he, hn, hs⟩ :=
    sourceOnPath m holds exist explains w hCoh hDet hEarlier hSome
  refine ⟨x, ⟨⟨hc, he⟩, ?_⟩, hn⟩
  intro y hy
  obtain ⟨b, hb, path⟩ := hPath x ⟨hc, he⟩ hn ⟨y, hy⟩
  exact hs ⟨b, path, Or.inl hb.1⟩

private theorem next (n : Nat) : ray.edge (n+1) n :=
  ⟨.single ⟨rfl, rfl⟩, Or.inl trivial⟩

private theorem larger {y x : Nat} (e : ray.edge y x) : x < y := by
  have p : Relation.TransGen (step false) y x := e.1
  clear e
  induction p with
  | single h => have := h.2; omega
  | tail _ h ih =>
    have := h.2
    omega

/-- With an independent input only at k, the initial segment through k
solves the equation. Every solution includes this segment. -/
private theorem own (k n : Nat) : Forced ray (· = k) n ↔ n ≤ k := by
  constructor
  · intro h
    apply h {i | i ≤ k}
    ext i
    change (i = k ∨ ∃ j, ray.edge j i ∧ j ≤ k) ↔ i ≤ k
    constructor
    · rintro (rfl | ⟨j, e, hj⟩)
      · exact le_rfl
      · exact (larger e).le.trans hj
    · intro hi
      rcases hi.eq_or_lt with he | hl
      · exact Or.inl he
      · exact Or.inr ⟨_, next i, hl⟩
  · intro h S hs
    induction h using Nat.decreasingInduction with
    | self => rw [← hs]; exact Or.inl rfl
    | of_succ i _ ih => rw [← hs]; exact Or.inr ⟨_, next i, ih⟩

theorem checks : ContributionControls := by
  refine ⟨forced_iff_path, ?_, ?_⟩
  · have hc : Coherent arena := fun _ _ => Iff.rfl
    have hf : Factive arena := fun _ _ _ h => ⟨Or.inl h.1, Or.inl h.1⟩
    have ct : Contingent arena false 2 :=
      ⟨Or.inl rfl, true, trivial, fun h => Nat.lt_irrefl 2 (h.resolve_left (by decide))⟩
    have rayStep (n : Nat) (hn : 2 ≤ n) : Earlier arena false (n+1) n :=
      .single ⟨rfl, Or.inr ⟨hn, rfl⟩⟩
    have ha : ContingentExistenceHasAncestor mixed mixed.ontic.ExistsAt id links false := by
      rintro x ⟨_, v, _, hv⟩
      exact ⟨x+1, rayStep x (Nat.le_of_not_gt fun h => hv (Or.inr h)), Or.inl trivial⟩
    have hp : NecessarySupportHasReasonPath mixed false id links := by
      rintro x _ _ ⟨y, hy⟩
      obtain ⟨_, rfl, rfl⟩ := hy.2.2
      exact ⟨0, hy, .single ⟨rfl, Or.inl ⟨by decide, rfl⟩⟩⟩
    have hd : DeterminationAt arena false mixed.concrete := by
      intro _
      refine ⟨2, ct, fun _ _ => Or.inl rfl, (forced_iff_path _ _ _).mpr ?_⟩
      refine ⟨0, .link (y := 1) ⟨.single ⟨rfl, Or.inl ⟨by decide, rfl⟩⟩, Or.inl trivial⟩
        (.link ⟨.single ⟨rfl, Or.inl ⟨by decide, rfl⟩⟩, Or.inl trivial⟩ (.same 0)), ?_⟩
      rintro ⟨y, path, _⟩
      change Relation.TransGen (links false) y 0 at path
      cases path with
      | single h | tail _ h => simp [links] at h
    have hl : ¬ LocalDescentAt arena false := by
      intro h
      obtain ⟨x, ⟨_, v, _, hv⟩, hacc, _⟩ := h ⟨2, ct⟩
      exact acc_not_of_inherited (P := fun n => 2 ≤ n)
        (fun n hn => ⟨n+1, rayStep n hn, Nat.le_succ_of_le hn⟩)
        hacc (Nat.le_of_not_gt fun h => hv (Or.inr h))
    exact ⟨hc, hf, ct, ha, hp, ⟨rfl, rfl, rfl⟩, rayStep, hd, hl,
      actualRoot mixed mixed.ontic.ExistsAt id links false hc hd ha ⟨2, ct⟩ hp⟩
  · obtain ⟨hc, hf, hs, hn, ha, _, hno⟩ := ExistenceAncestry.checks.2.2.2.2
    have hp : NecessarySupportHasReasonPath chain false id step := by
      rintro _ _ _ ⟨_, _, _, h⟩
      exact h.elim
    have off : ray.transmission ray.Source ∅ = ∅ := by
      ext n
      constructor
      · rintro (h | ⟨_, _, h⟩)
        · exact (h ⟨_, next n⟩).elim
        · exact h
      · exact False.elim
    refine ⟨hc, hf, hs, hn, ha, hp, own, ?_, off, ?_, hno⟩
    · exact Set.eq_univ_of_forall (fun n => Or.inr ⟨_, next n, trivial⟩)
    · intro h
      obtain ⟨_, _, _, hdet⟩ := h hs
      exact hdet ∅ off

end TruthCore.Results.Explanation.ContributionDescent
