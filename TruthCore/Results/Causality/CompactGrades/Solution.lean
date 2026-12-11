module

public import TruthCore.Causality.CompactGrades
public import TruthCore.Results.Causality.NecessarySupportCoverage.Solution

@[expose] public section
namespace TruthCore.Results.Causality.CompactGrades
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Latin.Aquinas.SummaTheologiae (MoreSuchHasThePerfectionReading)
open TruthCore.Causality.CompactGrades
open TruthCore.Causality.ClosedGroundingRoots.Control (limitGrade regressGrade)
open TruthCore.Results.Causality.NecessarySupportCoverage (not_wf_of_pred)

theorem maximal {W B T R : Type} (F : GradesFrame W B T R) (τ : TopologicalSpace B)
    (hCompact : CompactBearers F τ) (hOpen : OpenBelow F τ)
    (hCycle : NoCycle F) (hAct : MoreSuchHasThePerfectionReading F.InAct F.MoreIn) :
    GradesToMaximumAtBeing F.InAct F.MoreIn F.esse := by
  let : TopologicalSpace B := τ
  rintro ⟨x, y, hxy⟩
  by_contra noMax
  let E := F.MoreIn F.esse
  let A := {z | F.InAct z F.esse}
  let U := fun z => {u | E z u}
  have cover : A ⊆ ⋃ z, U z := by
    intro u hu
    by_contra hn
    exact noMax ⟨u, hu, fun z hz => hn (Set.mem_iUnion.mpr ⟨z, hz⟩)⟩
  have hc : IsCompact A := hCompact
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U hOpen cover
  let S := (↑s : Set B) ∩ A
  have higher (u : B) (hu : u ∈ A) : ∃ v ∈ S, E v u := by
    obtain ⟨v, hvs, hv⟩ := Set.mem_iUnion₂.mp (hs hu)
    exact ⟨v, ⟨hvs, hAct _ v u hv⟩, hv⟩
  obtain ⟨b, hb, _⟩ := higher x (hAct _ x y hxy)
  let : IsStrictOrder B (Relation.TransGen E) :=
    { irrefl := hCycle, trans := fun _ _ _ a b => a.trans b }
  have hw : S.WellFoundedOn (Relation.TransGen E) :=
    (s.finite_toSet.inter_of_left A).wellFoundedOn
  obtain ⟨u, hu, least⟩ := (Set.wellFoundedOn_iff.mp hw).has_min S ⟨b, hb⟩
  obtain ⟨v, hv, e⟩ := higher u hu.2
  exact least v hv ⟨.single e, hv, hu⟩

theorem acyclic {B : Type} {E : B → B → Prop}
    (ir : ∀ x, ¬ E x x) (tr : ∀ {x y z}, E x y → E y z → E x z) :
    ∀ x, ¬ Relation.TransGen E x x := by
  let : IsTrans B E := ⟨fun _ _ _ => tr⟩
  rw [Relation.transGen_eq_self]
  exact ir

theorem limitTest : LimitTest := by
  refine ⟨?_, ?_, ?_, fun _ _ _ _ => trivial, ?_, ?_, ?_⟩
  · exact isCompact_univ (X := OnePoint Nat)
  · intro y
    have h : none ∉ {x | limitGrade () y x} := by simp [limitGrade]
    exact (OnePoint.isOpen_iff_of_notMem (X := Nat)
      (s := {x | limitGrade () y x}) h).mpr (isOpen_discrete _)
  · apply acyclic (E := limitGrade ())
    · intro x
      cases x <;> simp [limitGrade]
    · rintro a b c (⟨ha, hb⟩ | ⟨i, j, ha, hb, h⟩) (⟨hb', hc⟩ | ⟨k, l, hb', hc, h'⟩)
      · exact absurd hb' hb
      · exact Or.inl ⟨ha, hc ▸ nofun⟩
      · exact absurd (hb.symm.trans hb') nofun
      · obtain rfl := Option.some.inj (hb.symm.trans hb')
        exact Or.inr ⟨i, l, ha, hc, Nat.lt_trans h' h⟩
  · intro _
    exact ⟨none, trivial, fun y => by change ¬ limitGrade () y none; simp [limitGrade]⟩
  · refine not_wf_of_pred (limitGrade ()) (fun a => ∃ n, a = some n) ?_ (some 0) ⟨0, rfl⟩
    rintro a ⟨n, rfl⟩
    exact ⟨some (n+1), ⟨_, rfl⟩, Or.inr ⟨_, _, rfl, rfl, Nat.lt_succ_self _⟩⟩
  · rintro ⟨x, hx⟩
    cases x with
    | none => exact hx (some 0) nofun
    | some _ => exact hx none nofun

theorem failures : Failures := by
  let N := testFrame regressGrade
  have nc : NoCycle N :=
    acyclic (E := regressGrade ()) Nat.lt_irrefl (fun h k => Nat.lt_trans k h)
  have no : OpenBelow N ⊥ := by
    let : TopologicalSpace Nat := ⊥
    exact fun _ => isOpen_discrete _
  have compact : CompactBearers N ⊤ := by
    let : TopologicalSpace Nat := ⊤
    exact isCompact_univ (X := Nat)
  have nf : ¬ GradesToMaximumAtBeing N.InAct N.MoreIn N.esse := by
    intro h
    obtain ⟨x, _, hn⟩ := h ⟨1, 0, Nat.lt_succ_self _⟩
    exact hn (x+1) (Nat.lt_succ_self x)
  have na : MoreSuchHasThePerfectionReading N.InAct N.MoreIn := fun _ _ _ _ => trivial
  refine ⟨⟨nc, na, no, fun h => nf (maximal N ⊥ h no nc na), compact,
    fun h => nf (maximal N ⊤ compact h nc na), nf⟩, ?_, ?_⟩
  · let : TopologicalSpace Bool := ⊥
    refine ⟨Set.toFinite _ |>.isCompact, fun _ => isOpen_discrete _,
      fun _ _ _ _ => trivial, ?_, ?_⟩
    · exact fun h => h true (.tail (.single (show true ≠ false from nofun))
        (show false ≠ true from nofun))
    · intro h
      obtain ⟨x, _, hn⟩ := h ⟨true, false, nofun⟩
      cases x
      · exact hn true nofun
      · exact hn false nofun
  · let : TopologicalSpace Bool := ⊥
    refine ⟨Set.toFinite _ |>.isCompact, fun _ => isOpen_discrete _, ?_, ?_, ?_⟩
    · apply acyclic (E := fun x y => x = true ∧ y = false)
      · rintro x ⟨rfl, h⟩; cases h
      · exact fun h k => ⟨h.1, k.2⟩
    · intro h
      have impossible : true = false := h () true false ⟨rfl, rfl⟩
      cases impossible
    · intro h
      obtain ⟨x, hx, hn⟩ := h ⟨true, false, rfl, rfl⟩
      exact hn true ⟨rfl, hx⟩

end TruthCore.Results.Causality.CompactGrades
