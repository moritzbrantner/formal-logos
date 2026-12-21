module

public import TruthCore.Logic.DomainWeightedReliability

/-! The moral-accuracy ceiling on domain-weighted overall accuracy, its threshold
and probabilistic forms, the evolution bridge and the survivor/adverse
comparison models for #1587. -/

@[expose] public section
namespace TruthCore.Results.Logic.DomainWeightedReliability
open TruthCore.Logic.DomainWeightedReliability
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Moral accuracy at most `a` caps overall accuracy at `1 - w * (1 - a)`. -/
theorem overallAccuracyCeiling (w aM aO a : ℝ) :
    DomainWeightIsProportion w →
    OtherAccuracyAtMostOne aO →
    MoralAccuracyAtMost aM a →
    OverallAccuracyAtMostMoralCeiling w aM aO a := by
  intro ⟨hw0, hw1⟩ hO hM
  unfold OverallAccuracyAtMostMoralCeiling overallAccuracy
  have h1 : w * aM ≤ w * a := mul_le_mul_of_nonneg_left hM hw0
  have h2 : (1 - w) * aO ≤ (1 - w) * 1 := mul_le_mul_of_nonneg_left hO (by linarith)
  nlinarith

/-- With overall accuracy at most the ceiling, a threshold above the ceiling is
not met. -/
theorem thresholdAboveCeilingExcludesReliability (τ w aM aO a : ℝ) :
    OverallAccuracyAtMostMoralCeiling w aM aO a →
    ReliabilityThresholdAboveCeiling τ w a →
    NotGenerallyReliable τ w aM aO := by
  intro hC hT hR
  unfold OverallAccuracyAtMostMoralCeiling at hC
  unfold ReliabilityThresholdAboveCeiling at hT
  unfold GenerallyReliable at hR
  linarith

/-- The profile with moral accuracy `a` and other-domain accuracy `1` attains
the ceiling. -/
theorem ceilingAttained (w a : ℝ) : overallAccuracy w a 1 = 1 - w * (1 - a) := by
  unfold overallAccuracy
  ring

/-- Converse: a threshold at most the ceiling is met by the profile with moral
accuracy `a` and other-domain accuracy `1`. -/
theorem thresholdAtMostCeilingSurvives (τ w a : ℝ) :
    ReliabilityThresholdAtMostCeiling τ w a →
    GenerallyReliable τ w a 1 := by
  intro h
  unfold GenerallyReliable
  rw [ceilingAttained]
  exact h

/-- Given `N`, low moral accuracy with probability at least `1 - δ` and a
threshold above the ceiling give general reliability probability at most `δ`. -/
theorem reliabilityUnlikelyGiven {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Set Ω) (τ w a : ℝ) (aM aO : Ω → ℝ) (δ : ℝ≥0∞) :
    DomainWeightIsProportion w →
    OtherAccuracyAtMostOneEverywhere aO →
    ReliabilityThresholdAboveCeiling τ w a →
    LowMoralAccuracyLikelyGiven μ N aM a δ →
    GeneralReliabilityUnlikelyGiven μ N τ w aM aO δ := by
  intro hw hO hT ⟨hL, hP⟩
  unfold GeneralReliabilityUnlikelyGiven
  set L : Set Ω := {ω | aM ω ≤ a} with hLdef
  have hsub : {ω | GenerallyReliable τ w (aM ω) (aO ω)} ⊆ Lᶜ := by
    intro ω hR hLω
    exact thresholdAboveCeilingExcludesReliability τ w (aM ω) (aO ω) a
      (overallAccuracyCeiling w (aM ω) (aO ω) a hw (hO ω) hLω) hT hR
  calc μ[{ω | GenerallyReliable τ w (aM ω) (aO ω)} | N]
      ≤ μ[Lᶜ | N] := measure_mono hsub
    _ = μ[|N] univ - μ[L | N] :=
        measure_compl hL (prob_le_one.trans_lt ENNReal.one_lt_top).ne
    _ ≤ 1 - μ[L | N] := tsub_le_tsub_right prob_le_one _
    _ ≤ δ := by
      rw [tsub_le_iff_right]
      exact (tsub_le_iff_right.mp hP).trans_eq (add_comm _ _)

/-- Low moral accuracy likely given `N ∩ E` and `E` likely given `N` make low
moral accuracy likely given `N`, with probability at least
`(1 - δ₁) * (1 - δ₂)`. -/
theorem evolutionBridge {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (N E : Set Ω) (aM : Ω → ℝ) (a : ℝ) (δ₁ δ₂ : ℝ≥0∞) :
    EvolutionLikelyGiven μ N E δ₂ →
    LowMoralAccuracyLikelyGivenEvolution μ N E aM a δ₁ →
    LowMoralAccuracyLikelyGiven μ N aM a (1 - (1 - δ₁) * (1 - δ₂)) := by
  intro ⟨hN, hE, hNfin, hEP⟩ ⟨hL, hLP⟩
  refine ⟨hL, ?_⟩
  set L : Set Ω := {ω | aM ω ≤ a}
  have hjoint : μ[L | N ∩ E] * μ[E | N] = μ[E ∩ L | N] := by
    rw [← cond_cond_eq_cond_inter' hN hE hNfin]
    exact cond_mul_eq_inter' hE (prob_le_one.trans_lt ENNReal.one_lt_top).ne L
  calc 1 - (1 - (1 - δ₁) * (1 - δ₂)) ≤ (1 - δ₁) * (1 - δ₂) := tsub_tsub_le
    _ ≤ μ[L | N ∩ E] * μ[E | N] := mul_le_mul' hLP hEP
    _ = μ[E ∩ L | N] := hjoint
    _ ≤ μ[L | N] := measure_mono inter_subset_right

/-- The survivor and adverse comparison models. -/
theorem domainWeightModels : DomainWeightModels := by
  unfold DomainWeightModels NotGenerallyReliable GenerallyReliable overallAccuracy
  norm_num

end TruthCore.Results.Logic.DomainWeightedReliability
