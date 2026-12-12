module

public import TruthCore.Explanation.ValueSelection
public import TruthCore.Logic.FixedPointSelection
public import TruthCore.Results.Explanation.AbstractValueFoundation.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.ValueSelection
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ValueSelection
open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)

private theorem realizedFixed {W B X : Type} (V : ValueAccount W B X)
    (hP : PermissiveLaw V) (hX : ExclusiveRealization V) (hI : InvariantRealization V)
    (w : W) (x : X) (hx : V.realized w x) : FixedMaximum V x :=
  ⟨(hP w).2 x hx, fun σ => Logic.FixedPointSelection.unique_closed_fixed (V.realized w)
    σ x hx (fun y hy => hX w y x hy hx) (hI w σ)⟩

theorem necessaryConcreteOfInvariantMaxima {W B X : Type} (V : ValueAccount W B X)
    (concrete : B → Prop) (grounds : W → B → B → Prop) (w : W)
    (hP : PermissiveLaw V) (hX : ExclusiveRealization V)
    (hT : ExistenceThroughRealization V) (hI : InvariantRealization V)
    (hM : SharedMember V concrete) :
    NecessaryConcreteAt ⟨V.ontic, concrete, grounds⟩ w := by
  obtain ⟨b, hb, common⟩ := hM
  -- Restrict the candidate set without losing a realized candidate at any world.
  let R : ValueAccount W B {x // FixedMaximum V x} :=
    ⟨V.ontic, fun x y => V.better x.val y.val, fun v x => V.realized v x.val,
      fun x => V.inhabits x.val⟩
  have fixed := realizedFixed V hP hX hI
  have p : PermissiveLaw R := by
    intro v
    obtain ⟨x, hx⟩ := (hP v).1
    exact ⟨⟨⟨x, fixed v x hx⟩, hx⟩, fun y _ z => y.property.1 z.val⟩
  have t : ExistenceThroughRealization R := by
    intro v a
    refine (hT v a).trans ⟨?_, ?_⟩
    · rintro ⟨x, hx, ha⟩
      exact ⟨⟨x, fixed v x hx⟩, hx, ha⟩
    · rintro ⟨x, hx, ha⟩
      exact ⟨x.val, hx, ha⟩
  exact ⟨b, hb, AbstractValueFoundation.valueNecessitated R p t b
    (fun x _ => common x.val x.property) w⟩

open TruthCore.Explanation.ValueSelection.Example
open TruthCore.Causality.SelectionScope (Outcome)
open TruthCore.Causality.GoodFavouring.Model (better fits fitOrder)
open TruthCore.Causality.ImitabilityPlurality.Control (exchange)

private theorem tied (V : ValueAccount Bool Bool Outcome) (h : V.better = better .actual)
    (hP : PermissiveLaw V) (hX : ExclusiveRealization V) : ¬ InvariantRealization V := by
  intro hI
  obtain ⟨x, hx⟩ := (hP false).1
  obtain ⟨hm, hf⟩ := realizedFixed V hP hX hI false x hx
  let σ : V.better ≃r V.better := ⟨exchange, by
    intro a b
    rw [h]
    cases a <;> cases b <;> rfl⟩
  have he := hf σ
  have hn := hm .c
  rw [h] at hn
  cases x with
  | none | z => exact hn ⟨rfl, rfl⟩
  | c | d => contradiction

private theorem fixedD (σ : isolatedD ≃r isolatedD) : σ .c = .c ∧ σ .d = .d := by
  have hc : isolatedD (σ .c) (σ .z) := σ.map_rel_iff.mpr ⟨rfl, Or.inl rfl⟩
  have hd : ¬ isolatedD .c (σ .d) := fun h =>
    (show ¬ isolatedD (σ.symm .c) .d from by simp [isolatedD]) (σ.symm_apply_rel.mpr h)
  refine ⟨hc.1, ?_⟩
  have ne : σ .d ≠ .c := fun h => by
    have := σ.injective (h.trans hc.1.symm)
    contradiction
  cases h : σ .d <;> simp_all [isolatedD]

private theorem fixedZ (σ : isolatedZ ≃r isolatedZ) : σ .z = .z := by
  have out : ¬ isolatedZ (σ .z) .none := fun h =>
    (show ¬ isolatedZ .z (σ.symm .none) from by simp [isolatedZ]) (σ.rel_symm_apply.mpr h)
  have incoming : ¬ isolatedZ .c (σ .z) := fun h =>
    (show ¬ isolatedZ (σ.symm .c) .z from by simp [isolatedZ]) (σ.symm_apply_rel.mpr h)
  cases h : σ .z <;> simp_all [isolatedZ]

private theorem zConditions :
    PermissiveLaw constantZ ∧ ExclusiveRealization constantZ ∧
    ExistenceThroughRealization constantZ ∧ InvariantRealization constantZ ∧
    SharedMember constantZ (fun _ => True) ∧
    ¬ DerivedRootValueFoundation constantZ (fun _ => True) := by
  refine ⟨fun _ => ⟨⟨.z, rfl⟩, ?_⟩, fun _ _ _ a b => a.trans b.symm, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl y h
    exact Outcome.noConfusion h.2
  · exact fun _ _ => ⟨fun _ => ⟨.z, rfl, trivial⟩, fun _ => trivial⟩
  · rintro w σ x rfl
    exact fixedZ σ
  · refine ⟨false, trivial, ?_⟩
    rintro x ⟨hm, hf⟩
    let σ : isolatedZ ≃r isolatedZ := ⟨exchange, by
      intro a b
      cases a <;> cases b <;> simp [isolatedZ, exchange]⟩
    have he := hf σ
    cases x with
    | c | d => contradiction
    | none => exact (hm .c ⟨Or.inl rfl, rfl⟩).elim
    | z => trivial
  · rintro ⟨_, _, b, _, hb⟩
    have hc : b = false := hb .c (fun _ h => Outcome.noConfusion h.2)
    have hd : b = true := hb .d (fun _ h => Outcome.noConfusion h.2)
    exact Bool.noConfusion (hc.symm.trans hd)

theorem selectionCertificate : SelectionCertificate := by
  obtain ⟨p, x, t, i, m, n⟩ := zConditions
  refine ⟨?_, ⟨rfl, rfl⟩, tied, ?_, ⟨?_, ?_, ?_⟩, p, x, t, i, m, n,
    necessaryConcreteOfInvariantMaxima constantZ _ _ _ p x t i m⟩
  · intro W B X V hP hX hI
    refine ⟨realizedFixed V hP hX hI, ?_⟩
    intro move w
    obtain ⟨y, hy⟩ := (hP w).1
    obtain ⟨hm, hf⟩ := realizedFixed V hP hX hI w y hy
    obtain ⟨σ, hs⟩ := move y hm
    exact hs (hf σ)
  · intro r hr
    have top : ∀ a, ¬ r a .c ∧ ¬ r a .d := by
      intro a
      rcases hr with rfl | rfl <;> cases a <;> simp [better, fitOrder, fits, isolatedD]
    refine ⟨rfl, rfl, rfl, rfl, ?_, fun _ _ _ a b => a.trans b.symm,
      ⟨?_, ?_, ⟨false, trivial, rfl⟩, ?_⟩,
      AbstractValueFoundation.Control.bare_no_necessary _,
      fun _ _ _ a b => a.trans b.symm, ?_, ?_, ⟨false, trivial, rfl, fun _ _ => rfl⟩⟩
    · exact fun _ => eq_comm
    · intro w
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro _ rfl a
      cases w
      · exact (top a).1
      · exact (top a).2
    · intro w b
      cases w <;> simp [changing, members, Control.prof, Control.bareE, eq_comm]
    · intro b _ h
      exact ⟨h, true, trivial, fun ht => Bool.noConfusion (h.trans ht.symm)⟩
    · intro w
      refine ⟨⟨.c, rfl⟩, ?_⟩
      rintro _ rfl a
      exact (top a).1
    · exact fun _ _ => ⟨fun h => ⟨.c, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
  · rintro w σ _ rfl
    cases w
    · exact (fixedD σ).1
    · exact (fixedD σ).2
  · rintro w σ _ rfl
    exact (fixedD σ).1
  · rintro ⟨b, _, hb⟩
    have hc : b = false := hb .c ⟨by simp [Undominated, changing, isolatedD], fun σ => (fixedD σ).1⟩
    have hd : b = true := hb .d ⟨by simp [Undominated, changing, isolatedD], fun σ => (fixedD σ).2⟩
    exact Bool.noConfusion (hc.symm.trans hd)

end TruthCore.Results.Explanation.ValueSelection
