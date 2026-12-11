module

public import TruthCore.Explanation.ValueSelection.Inputs
public import TruthCore.Results.Explanation.ValueSelection.Maxima.Solution
public import TruthCore.Results.Explanation.ObjectiveProbability.Solution
public import TruthCore.Results.Causality.SelectionScope.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.ValueSelection.Inputs

open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ValueSelection
open TruthCore.Explanation.ValueSelection.Maxima
open TruthCore.Explanation.ValueSelection.Inputs
open TruthCore.Mereology.Fission1397 (Equivariant)
open TruthCore.Causality.SelectionScope
open TruthCore.Explanation.ObjectiveProbability (uniformLaw flipSecond Invariant)

/-- A fixed maximum suffices. Apply the earlier result to a comparison
account that realizes just this candidate. No existence condition on that
auxiliary realization is needed for uniqueness. -/
private theorem unique {W B X : Type} (V : ValueAccount W B X)
    (hL : EqualLowerSets V) (w : W) {x : X} (hx : FixedMaximum V x) :
    ∀ y, Undominated V y → x = y := by
  let U := { V with realized := fun _ y => y = x }
  have p : PermissiveLaw U := by
    intro _
    refine ⟨⟨x, rfl⟩, ?_⟩
    intro y hy
    change y = x at hy
    subst y
    exact hx.1
  have e : ExclusiveRealization U := fun _ _ _ a b => a.trans b.symm
  have i : InvariantRealization U := by
    intro _ σ y hy
    change y = x at hy
    subst y
    exact hx.2 σ
  exact fun y => (Maxima.maximaCertificate.2.2.1 W B X U hL p e i).1 w x y rfl

private theorem fixed {W B X D : Type} {V : ValueAccount W B X}
    {move : (V.better ≃r V.better) → Equiv.Perm D} {pick : D → X}
    (hF : FixedInput V move pick) : ∃ x, FixedMaximum V x := by
  obtain ⟨eqv, d, top, hd⟩ := hF
  exact ⟨pick d, top, fun σ => Logic.FixedPointSelection.fixed_output pick σ (hd σ) (eqv σ d)⟩

theorem invariantOfFixedInput {W B X D : Type} (V : ValueAccount W B X)
    (move : (V.better ≃r V.better) → Equiv.Perm D) (pick : D → X)
    (hL : EqualLowerSets V) (hP : PermissiveLaw V) (hF : FixedInput V move pick) :
    InvariantRealization V := by
  obtain ⟨x, hx⟩ := fixed hF
  intro w σ y hy
  have eq := unique V hL w hx y ((hP w).2 y hy)
  subst y
  rwa [hx.2 σ]

theorem exclusiveOfFixedInput {W B X D : Type} (V : ValueAccount W B X)
    (move : (V.better ≃r V.better) → Equiv.Perm D) (pick : D → X)
    (hL : EqualLowerSets V) (hP : PermissiveLaw V) (hF : FixedInput V move pick) :
    ExclusiveRealization V := by
  obtain ⟨x, hx⟩ := fixed hF
  intro w y z hy hz
  have hu := unique V hL w hx
  exact (hu y ((hP w).2 y hy)).symm.trans (hu z ((hP w).2 z hz))

private theorem mapInvariant {D X : Type} (μ : PMF D) (t : Equiv.Perm D)
    (σ : Equiv.Perm X) (pick : D → X) (ht : ∀ d, μ (t d) = μ d)
    (he : Equivariant t σ pick) (x : X) : (μ.map pick) (σ x) = (μ.map pick) x := by
  classical
  rw [PMF.map_apply, PMF.map_apply, ← t.tsum_eq]
  apply tsum_congr
  intro d
  simp only [ht d, he d, σ.injective.eq_iff]

private theorem moves {W B X D : Type} (V : ValueAccount W B X)
    (concrete : B → Prop) (w : W) (move : (V.better ≃r V.better) → Equiv.Perm D)
    (pick : D → X) (hL : EqualLowerSets V) (hB : BareValueFoundationAt V concrete w)
    (hE : ∀ σ, Equivariant (move σ) σ pick) (d : D) (hd : Undominated V (pick d)) :
    ∃ σ : V.better ≃r V.better, σ (pick d) ≠ pick d ∧ move σ d ≠ d := by
  by_contra hn
  have hx : FixedMaximum V (pick d) := by
    refine ⟨hd, fun σ => ?_⟩
    by_contra ne
    exact hn ⟨σ, ne, fun he => ne (Logic.FixedPointSelection.fixed_output pick σ he (hE σ d))⟩
  obtain ⟨hp, ht, ⟨b, hb, he⟩, hall⟩ := hB
  obtain ⟨x, hr, hm⟩ := (ht w b).mp he
  have hu := unique V hL w hx
  have common : ∀ y, Undominated V y → V.inhabits y b := by
    intro y hy
    rw [← hu y hy, hu x ((hp w).2 x hr)]
    exact hm
  obtain ⟨_, v, hv, absent⟩ := hall b hb he
  exact absent ((AbstractValueFoundation.valueNecessitated V hp ht b common w).2 v hv)

open TruthCore.Explanation.ValueSelection.Inputs.Pair
open TruthCore.Causality.GoodFavouring.Model (better fits fitOrder)
open TruthCore.Causality.ImitabilityPlurality.Control (exchange)

private theorem eligible (x : Outcome) : Undominated table x ↔ x = .c ∨ x = .d := by
  constructor
  · intro h
    have hc := h .c
    cases x <;> simp_all [table, better, fitOrder, fits]
  · rintro (rfl | rfl) y <;> cases y <;> simp [table, better, fitOrder, fits]

private theorem range (d : Datum) : Undominated table (Pair.read d) := by
  apply (eligible _).mpr
  unfold Pair.read
  split <;> simp

private theorem covariant (σ : table.better ≃r table.better) : Equivariant (recode σ) σ Pair.read := by
  have top (x : Outcome) (hx : x = .c ∨ x = .d) : σ x = .c ∨ σ x = .d :=
    (eligible _).mp fun y hy => (eligible x).mpr hx (σ.symm y) (σ.symm_apply_rel.mpr hy)
  have ne : σ .c ≠ σ .d := σ.injective.ne (by decide)
  rintro ⟨a, b⟩
  rcases top .c (Or.inl rfl) with hc | hc <;> rcases top .d (Or.inr rfl) with hd | hd
  · exact (ne (hc.trans hd.symm)).elim
  · cases a <;> cases b <;> simp [Pair.read, recode, hc, hd]
  · cases a <;> cases b <;> simp [Pair.read, recode, hc, hd, flipSecond]
  · exact (ne (hc.trans hd.symm)).elim

private theorem cells : Cells := by
  intro h
  have sel : SelectsActual (true, true) h out := by
    intro k hk
    change (true && h.val.1, true && h.val.2) = (true && k.val.1, true && k.val.2) at hk
    simp only [Bool.true_and, Prod.mk.eta] at hk
    exact congrArg Pair.read hk.symm
  have cont : ContingentOutcome h out := by
    obtain ⟨⟨a,b⟩,_⟩ := h
    exact ⟨⟨(a, !b), trivial⟩, by cases a <;> cases b <;> intro he <;> contradiction⟩
  refine ⟨?_, sel, ?_, (Causality.SelectionScope.relocation _ h out sel cont).2⟩
  · intro mask hm x
    constructor
    · rintro ⟨k, _, rfl⟩
      exact range k.val
    · have top := (eligible x).mp
      intro hx
      rcases top hx with rfl | rfl
      · rcases mask with ⟨a,b⟩
        cases a
        · exact ⟨⟨(h.val.2, h.val.2), trivial⟩, rfl, by simp [out, Pair.read]⟩
        cases b
        · exact ⟨⟨(h.val.1, h.val.1), trivial⟩, rfl, by simp [out, Pair.read]⟩
        exact (hm rfl).elim
      · rcases mask with ⟨a,b⟩
        cases a
        · exact ⟨⟨(!h.val.2, h.val.2), trivial⟩, rfl, by simp [out, Pair.read]⟩
        cases b
        · exact ⟨⟨(h.val.1, !h.val.1), trivial⟩, rfl, by simp [out, Pair.read]⟩
        exact (hm rfl).elim
  · obtain ⟨⟨a,b⟩,_⟩ := h
    refine ⟨⟨(!a, !b), trivial⟩, ?_, ?_⟩
    · cases a <;> cases b <;> rfl
    · intro he
      change (true && a, true && b) = (true && !a, true && !b) at he
      cases a <;> simp at he

private theorem controls : Controls := by
  have symm : Invariant (Set.range recode) (uniformLaw Datum) :=
    ObjectiveProbability.uniform_invariant _
  have ex : ExclusiveRealization table := fun _ _ _ h g => h.trans g.symm
  have law : PermissiveLaw table := by
    intro w
    exact ⟨⟨Pair.read w, rfl⟩, by rintro _ rfl; exact range w⟩
  refine ⟨⟨selectionCertificate.2.1.1.symm, selectionCertificate.2.1.2.symm⟩,
    ?_, ex, ⟨law, ?_, ⟨false, trivial, rfl⟩, ?_⟩, ?_, covariant, symm, ?_, ?_, cells⟩
  · intro x y hx hy lower
    rcases (eligible x).mp hx with rfl | rfl <;> rcases (eligible y).mp hy with rfl | rfl <;> rfl
  · rintro ⟨a,b⟩ x
    cases a <;> cases b <;> simp [table, Pair.read, Example.members, eq_comm]
  · intro b _ h
    exact ⟨h, (false, true), trivial, fun hf => Bool.noConfusion (h.trans hf.symm)⟩
  · intro hi
    let σ : table.better ≃r table.better :=
      ⟨exchange, by intro x y; cases x <;> cases y <;> rfl⟩
    have hf := hi (false, false) σ .c rfl
    contradiction
  · intro x
    rw [PMF.mem_support_map_iff]
    constructor
    · rintro ⟨d, _, rfl⟩
      exact range d
    · have positive (d : Datum) : d ∈ (uniformLaw Datum).support := by
        simp [uniformLaw]
      intro hx
      rcases (eligible _).mp hx with rfl | rfl
      · exact ⟨(false, false), positive _, rfl⟩
      · exact ⟨(false, true), positive _, rfl⟩
  · intro σ
    exact mapInvariant _ _ σ.toEquiv Pair.read (symm _ ⟨σ, rfl⟩) (covariant σ)

theorem inputCertificate : InputCertificate := by
  refine ⟨fun _ _ => mapInvariant, fun _ _ _ _ => moves, ?_, controls⟩
  obtain ⟨hL, hP, _, hI, _⟩ := Maxima.maximaCertificate.2.2.2.2
  exact ⟨hL, hP, (fun σ _ => (hI false σ .c rfl).symm), (),
    (hP false).2 .c rfl, fun _ => rfl⟩

end TruthCore.Results.Explanation.ValueSelection.Inputs
