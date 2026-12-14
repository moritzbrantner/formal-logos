module

public import TruthCore.Explanation.AncestryEvidence
public import TruthCore.Results.Logic.ContrastiveWorldview.Solution
public import TruthCore.Results.Logic.EpistemicAccuracy.Solution
public import TruthCore.Results.Explanation.ExistenceAncestry.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.AncestryEvidence

open TruthCore.Explanation.AncestryEvidence
open TruthCore.Explanation.AncestryEvidence.Example
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Logic.ContrastiveWorldview
open TruthCore.Logic.EpistemicAccuracy (error)

/-- A path into a brute fact would have a last reason. -/
theorem covered_iff {W B F : Type} {V : Arena W B F} {w : W}
    {concrete : B → Prop} {b : B} (h : OneBrute V w concrete b)
    {s : Set B} (hs : ∀ x ∈ s, Contingent V w (V.exist x)) :
    Covered V w concrete s ↔ b ∉ s := by
  constructor
  · intro hc hb
    obtain ⟨y, path, _⟩ := hc b hb
    apply h.1.2
    cases path with
    | single e => exact ⟨_, e⟩
    | tail _ e => exact ⟨_, e⟩
  · intro hn x hx
    exact h.2 x ⟨fun he => hn (he ▸ hx), hs x hx⟩

private theorem gain_iff (c : Comparison) : AccuracyGain c ↔ c.prior < posteriorW c := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have hn : (c.prior : ℝ) - (posteriorW c : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt (by exact_mod_cast h))
  exact sub_pos.mp (by
    rw [TruthCore.Results.Logic.EpistemicAccuracy.regret]
    exact sq_pos_of_ne_zero hn)

private theorem preference_iff (c : Comparison) :
    PreferYes c ↔ posteriorV c < posteriorW c := by
  have he : (posteriorW c : ℝ) + (posteriorV c : ℝ) = 1 := by
    exact_mod_cast (TruthCore.Results.Logic.ContrastiveWorldview.updateConstraints c).2.1
  unfold PreferYes error
  rw [← Rat.cast_lt (K := ℝ)]
  constructor <;> intro h <;> linarith

theorem evidence : EvidenceTest := by
  classical
  intro W B F I _ m holds exist explains w V concrete b panel mass good bad c U
    hall hbrute hpanel _ rates hW hV d
  have delta : c.likelihoodW - c.likelihoodV = d := by
    rw [hW, hV, likelihood, likelihood, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hu : Covered U w m.concrete (panel i) :=
      fun x hx => hall x (hpanel i x hx).1
    rw [ite_eq_left hu, covered_iff hbrute (fun x hx => (hpanel i x hx).2)]
    by_cases h : b ∈ panel i <;> simp [h, mul_sub]
  have nn : ∀ i ∈ Finset.univ, 0 ≤
      (if b ∈ panel i then mass i * (good i - bad i) else 0) := by
    intro i _
    split
    · exact mul_nonneg (rates i).1 (sub_nonneg.mpr (rates i).2.2.1)
    · exact le_rfl
  have pos : 0 < d ↔ ∃ i, 0 < mass i ∧ b ∈ panel i ∧ bad i < good i := by
    unfold d exposure
    rw [Finset.sum_pos_iff_of_nonneg nn]
    constructor
    · rintro ⟨i, _, hi⟩
      split at hi
      · rename_i hb
        obtain ⟨hm, hg⟩ := (mul_pos_iff.mp hi).resolve_right
          (fun h => (rates i).1.not_gt h.1)
        exact ⟨i, hm, hb, sub_pos.mp hg⟩
      · exact (lt_irrefl _ hi).elim
    · rintro ⟨i, hm, hb, hg⟩
      exact ⟨i, Finset.mem_univ _, by rw [ite_eq_left hb]; exact mul_pos hm (sub_pos.mpr hg)⟩
  obtain ⟨_, _, _, tie, gain, win, _⟩ :=
    TruthCore.Results.Logic.ContrastiveWorldview.updateConstraints c
  refine ⟨delta, ?_, ?_, ?_⟩
  · rw [gain_iff, gain, ← pos, ← delta, sub_pos]
  · constructor
    · intro he
      exact le_antisymm (le_of_not_gt fun hd =>
        (ne_of_lt (gain.mpr (sub_pos.mp (delta.symm ▸ hd)))) he.symm)
        (Finset.sum_nonneg nn)
    · intro hd
      exact tie (sub_eq_zero.mp (delta.trans hd))
  · rw [preference_iff, win, ← delta, sub_sub_cancel]

private theorem common (u : Bool) :
    Coherent (arena u) ∧ FactiveWellFoundedAt (arena u) false ∧
    SomeContingentExistenceAt (arena u) false ∧
    TruthCore.Explanation.ProducerRoot.NecessarySupportHasReasonPath
      (profile u) false id (reasons u) ∧
    ∀ x, 1 < x → reasons u false 1 x := by
  refine ⟨fun _ _ => Iff.rfl, ⟨?_, ?_⟩,
    ⟨1, Or.inr ⟨Nat.zero_lt_one, rfl⟩, true, trivial, ?_⟩, ?_, ?_⟩
  · intro w r x h
    change reasons u w r x at h
    rcases h with ⟨rfl, ⟨hu, rfl, rfl⟩ | ⟨rfl, hx⟩⟩
    · exact ⟨Or.inl ⟨rfl, hu⟩, Or.inr ⟨by decide, rfl⟩⟩
    · exact ⟨Or.inr ⟨by decide, rfl⟩, Or.inr ⟨by omega, rfl⟩⟩
  · apply Subrelation.wf _ Nat.lt_wfRel.wf
    intro y x h
    change reasons u false y x at h
    change y < x
    rcases h.2 with ⟨_, rfl, rfl⟩ | ⟨rfl, hlt⟩
    · exact Nat.zero_lt_one
    · exact hlt
  · simp [arena, arenaOn, profile]
  · rintro x _ _ ⟨y, _, _, h⟩
    exact h.elim
  · exact fun x hx => ⟨rfl, Or.inr ⟨rfl, hx⟩⟩

private theorem broad :
    ContingentExistenceHasAncestor (profile true) (profile true).ontic.ExistsAt
      id (reasons true) false := by
  intro x hx
  obtain ⟨v, _, hn⟩ := hx.2
  have hp : x ≠ 0 := fun h => hn (Or.inl ⟨h, rfl⟩)
  by_cases h : x = 1
  · exact ⟨0, .single ⟨rfl, Or.inl ⟨rfl, rfl, h⟩⟩, Or.inl trivial⟩
  · exact ⟨1, .single ⟨rfl, Or.inr ⟨rfl, by change 1 < x; omega⟩⟩, Or.inl trivial⟩

private theorem restricted : OneBrute (arena false) false (profile false).concrete 1 := by
  refine ⟨⟨⟨Or.inr ⟨by decide, rfl⟩, true, trivial, ?_⟩, ?_⟩, ?_⟩
  · simp [arena, arenaOn, profile]
  · rintro ⟨r, hr⟩
    change reasons false false r 1 at hr
    simp [reasons] at hr
  · rintro x ⟨hne, hx, _⟩
    change (x = 0 ∧ false = true) ∨ (0 < x ∧ false = false) at hx
    have hp := (hx.resolve_left fun h => Bool.false_ne_true h.2).1
    have hlt : 1 < x := by omega
    exact ⟨1, .single ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩, Or.inl trivial⟩

theorem controls : SearchControls := by
  classical
  obtain ⟨coh, wf, someFact, support, _⟩ := common true
  refine ⟨common, broad,
    TruthCore.Results.Explanation.ExistenceAncestry.actualRoot
      (profile true) (profile true).ontic.ExistsAt id (reasons true) false
      coh wf broad someFact support, restricted, ?_, ?_⟩
  · rintro ⟨x, _, _, h⟩
    have hx := h true trivial
    simp [profile] at hx
  · intro k wide c
    have cont : ∀ i, ∀ x ∈ panel k wide i, ∀ u, Contingent (arena u) false x := by
      intro i x hx u
      have hp : 0 < x := by
        rcases hx with ⟨hlt, _⟩ | ⟨rfl, _⟩ <;> omega
      exact ⟨Or.inr ⟨hp, rfl⟩, true, trivial, by simp [arena, arenaOn, profile, hp.ne']⟩
    have hw : (∑ i, weight i) = 1 := by norm_num [Fintype.sum_bool, weight]
    have hu : ∀ i, Covered (arena true) false (profile true).concrete (panel k wide i) :=
      fun i x hx => broad x (cont i x hx true)
    have hv : ∀ i, Covered (arena false) false (profile false).concrete (panel k wide i) ↔
        1 ∉ panel k wide i :=
      fun i => covered_iff restricted (fun x hx => cont i x hx false)
    have lW : c.likelihoodW = likelihood (panel k wide) weight (fun _ => 1) (fun _ => 0)
        (arena true) false (profile true).concrete := by
      norm_num [likelihood, hu, weight, c, comparison]
    have lV : c.likelihoodV = likelihood (panel k wide) weight (fun _ => 1) (fun _ => 0)
        (arena false) false (profile false).concrete := by
      simp only [likelihood, Fintype.sum_bool, hv]
      cases wide <;> norm_num [panel, c, comparison, weight]
    obtain ⟨_, gain, _, _⟩ := evidence Bool Nat Nat Bool (profile true)
      (profile true).ontic.ExistsAt id (reasons true) false (arena false) (profile false).concrete
      1 (panel k wide) weight (fun _ => 1) (fun _ => 0) c broad restricted
      (fun i x hx => ⟨cont i x hx true, cont i x hx false⟩) hw
      (fun i => by cases i <;> norm_num [weight]) lW lV
    refine ⟨cont, hw, lW, lV, ?_, ?_, ?_⟩
    · cases wide <;> norm_num [posteriorW, normalizer, c, comparison]
    · rw [gain]
      cases wide <;> norm_num [Bool.exists_bool, panel, weight]
    · rw [preference_iff]
      cases wide <;> norm_num [posteriorW, posteriorV, normalizer, c, comparison]

end TruthCore.Results.Explanation.AncestryEvidence
