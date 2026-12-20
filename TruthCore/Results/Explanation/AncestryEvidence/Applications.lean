module

public import TruthCore.Results.Explanation.AncestryEvidence.Solution

/-!
# Ancestry against its denial and suspension

Analyst applications for #143. Attribution deferred. The verdict below
assumes a common search protocol and a supplied distribution on negative
cases. No observed record or probability assignment is asserted.
-/

@[expose] public section

namespace TruthCore.Results.Explanation.AncestryEvidence

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Explanation.AncestryEvidence
open TruthCore.Explanation.AncestryEvidence.Example
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ContributionDescent (graph)
open TruthCore.Explanation.AbstractValueFoundation (arenaOn)
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Logic.ContrastiveWorldview
open TruthCore.Logic.EpistemicAccuracy (error)
open scoped Classical

variable {W B F I J : Type}

/-- The precise negation of the route premise. A source may have
reasons, provided no path starts from an eligible earlier individual. -/
theorem denial (m : Profile W B) (h : W → F → Prop) (e : B → F)
    (r : W → F → F → Prop) (w : W) :
    ¬ ContingentExistenceHasAncestor m h e r w ↔
      ∃ x, Contingent (arenaOn m h e r) w (e x) ∧
        (graph (arenaOn m h e r) w m.concrete).Source x := by
  unfold ContingentExistenceHasAncestor
  rw [not_forall]
  apply exists_congr
  intro x
  rw [Classical.not_imp]
  rfl

private theorem weighted [Fintype I] (p a b : I → ℚ)
    (hp : ∀ i, 0 ≤ p i) (hab : ∀ i, a i ≤ b i) :
    (∑ i, p i * a i) ≤ (∑ i, p i * b i) ∧
    ((∑ i, p i * a i) < (∑ i, p i * b i) ↔ ∃ i, 0 < p i ∧ a i < b i) := by
  have le : ∀ i ∈ Finset.univ, p i * a i ≤ p i * b i :=
    fun i _ => mul_le_mul_of_nonneg_left (hab i) (hp i)
  refine ⟨Finset.sum_le_sum le, ?_, ?_⟩
  · intro lt
    by_contra hn
    apply lt.ne
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (hp i).eq_or_lt with h | h
    · simp [← h]
    · rw [(hab i).eq_or_lt.resolve_right (fun hs => hn ⟨i, h, hs⟩)]
  · rintro ⟨i, h, hs⟩
    exact Finset.sum_lt_sum le ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hs h⟩

/-- Average over a finite distribution on interpretations of the denial.
All keep the same target indices. The equations for the two likelihoods
assume a common protocol. Normalized panel probabilities and valid rates
are required for their interpretation. Only the displayed inequalities
are needed for the comparison. -/
theorem againstDenial [Fintype I] [Fintype J]
    (m : Profile W B) (h : W → F → Prop) (e : B → F) (r : W → F → F → Prop)
    (n : J → Profile W B) (t : J → W → F → Prop) (f : J → B → F)
    (s : J → W → F → F → Prop) (w : W)
    (panel : I → Set B) (mass good bad : I → ℚ) (weight : J → ℚ) (c : Comparison)
    (yes : ContingentExistenceHasAncestor m h e r w)
    (no : ∀ j, ¬ ContingentExistenceHasAncestor (n j) (t j) (f j) (s j) w)
    (scope : ∀ i, ∀ x ∈ panel i, Contingent (arenaOn m h e r) w (e x) ∧
      ∀ j, Contingent (arenaOn (n j) (t j) (f j) (s j)) w (f j x))
    (hm : ∀ i, 0 ≤ mass i) (rates : ∀ i, bad i ≤ good i)
    (hw : ∀ j, 0 ≤ weight j) (total : (∑ j, weight j) = 1)
    (hW : c.likelihoodW = likelihood panel mass good bad (arenaOn m h e r) w m.concrete)
    (hV : c.likelihoodV = ∑ j, weight j * likelihood panel mass good bad
      (arenaOn (n j) (t j) (f j) (s j)) w (n j).concrete) :
    let V := fun j => arenaOn (n j) (t j) (f j) (s j)
    (∀ j, ∃ x, Contingent (V j) w (f j x) ∧ (graph (V j) w (n j).concrete).Source x) ∧
    c.prior ≤ posteriorW c ∧
    (c.prior < posteriorW c ↔ ∃ j i x,
      0 < weight j ∧ 0 < mass i ∧ bad i < good i ∧ x ∈ panel i ∧
      Contingent (V j) w (f j x) ∧ (graph (V j) w (n j).concrete).Source x) := by
  intro V
  let L := fun j => likelihood panel mass good bad (V j) w (n j).concrete
  have full : ∀ i, Covered (arenaOn m h e r) w m.concrete (panel i) :=
    fun i x hx => yes x (scope i x hx).1
  have base : c.likelihoodW = ∑ i, mass i * good i := by
    simp only [hW, likelihood, full, ite_true]
  have atJ (j : J) : L j ≤ c.likelihoodW ∧ (L j < c.likelihoodW ↔
      ∃ i, 0 < mass i ∧ bad i < good i ∧ ¬ Covered (V j) w (n j).concrete (panel i)) := by
    let a := fun i => if Covered (V j) w (n j).concrete (panel i) then good i else bad i
    have le (i : I) : a i ≤ good i := by
      unfold a
      split
      · exact le_rfl
      · exact rates i
    obtain ⟨hle, hlt⟩ := weighted mass a good hm le
    rw [base]
    refine ⟨hle, hlt.trans ?_⟩
    apply exists_congr
    intro i
    by_cases hcov : Covered (V j) w (n j).concrete (panel i) <;> simp [a, hcov]
  have whole := weighted weight L (fun _ => c.likelihoodW) hw (fun j => (atJ j).1)
  change c.likelihoodV = ∑ j, weight j * L j at hV
  rw [← hV, ← Finset.sum_mul, total, one_mul] at whole
  obtain ⟨_, _, _, tie, gain, _⟩ := TruthCore.Results.Logic.ContrastiveWorldview.updateConstraints c
  refine ⟨fun j => (denial _ _ _ _ _).mp (no j), ?_, ?_⟩
  · rcases whole.1.eq_or_lt with he | hl
    · exact (tie he.symm).symm.le
    · exact (gain.mpr hl).le
  · rw [gain, whole.2]
    constructor
    · rintro ⟨j, hj, hlt⟩
      obtain ⟨i, hi, hg, hn⟩ := (atJ j).2.mp hlt
      unfold Covered at hn
      obtain ⟨x, hn⟩ := not_forall.mp hn
      obtain ⟨hx, hgap⟩ := Classical.not_imp.mp hn
      exact ⟨j, i, x, hj, hi, hg, hx, (scope i x hx).2 j, hgap⟩
    · rintro ⟨j, i, x, hj, hi, hg, hx, _, hgap⟩
      exact ⟨j, hj, (atJ j).2.mpr ⟨i, hi, hg, fun hc => hgap (hc x hx)⟩⟩

/-- For the ancestry posterior q compare both answers to withholding
at constant cost k. Ties are left as ties. -/
theorem answerCosts (c : Comparison) (k : ℝ) (hk : k ≤ 1/2) :
    let q : ℝ := posteriorW c
    ((error q 1 < error q 0 ∧ error q 1 < k) ↔ 1 - k < q) ∧
    ((error q 0 < error q 1 ∧ error q 0 < k) ↔ q < k) ∧
    ((k < error q 1 ∧ k < error q 0) ↔ k < q ∧ q < 1 - k) := by
  intro q
  have h1 : error q 1 = 1 - q := by unfold error; ring
  have h0 : error q 0 = q := by unfold error; ring
  rw [h1, h0]
  exact ⟨⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩,
    ⟨And.right, fun h => ⟨by linarith, h⟩⟩,
    ⟨fun h => ⟨h.2, by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], h.1⟩⟩⟩

/-- Narrow and wide designs, then the wide design with prior 1/10.
Its likelihood ratio is four, but the rival still leads. -/
theorem workedCosts (k : ℝ) (hk : k ≤ 1/2) :
    let narrow : ℝ := posteriorW (comparison false)
    let wide : ℝ := posteriorW (comparison true)
    let skeptical : Comparison := { comparison true with
      prior := 1/10, prior_pos := by norm_num, prior_lt_one := by norm_num }
    let low : ℝ := posteriorW skeptical
    (error narrow 1 = 1/2 ∧ error narrow 0 = 1/2) ∧
    ((error wide 1 < error wide 0 ∧ error wide 1 < k) ↔ 1/5 < k) ∧
    ((k < error wide 1 ∧ k < error wide 0) ↔ k < 1/5) ∧
    low = 4/13 ∧
    ((error low 0 < error low 1 ∧ error low 0 < k) ↔ 4/13 < k) ∧
    ((k < error low 1 ∧ k < error low 0) ↔ k < 4/13) := by
  intro narrow wide skeptical low
  obtain ⟨hw, _, sw⟩ := answerCosts (comparison true) k hk
  obtain ⟨_, hl, sl⟩ := answerCosts skeptical k hk
  refine ⟨by norm_num [narrow, posteriorW, normalizer, comparison, error],
    hw.trans ?_, sw.trans ?_, ?_, hl.trans ?_, sl.trans ?_⟩
  all_goals norm_num [low, posteriorW, normalizer, skeptical, comparison]
  all_goals first | (intro h; linarith) | (constructor <;> intro h <;> first | linarith | exact ⟨by linarith, by linarith⟩)

end TruthCore.Results.Explanation.AncestryEvidence
