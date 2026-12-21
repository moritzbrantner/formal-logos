import TruthCore.Logic.DomainWeightedReliability

/-! The moral-accuracy ceiling on domain-weighted overall accuracy, its threshold
and probabilistic forms, the evolution bridge and the survivor/adverse
comparison models for #1587. -/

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
  sorry

/-- A threshold above the ceiling makes the faculties not generally reliable. -/
theorem thresholdAboveCeilingDefeatsReliability (τ w aM aO a : ℝ) :
    OverallAccuracyAtMostMoralCeiling w aM aO a →
    ReliabilityThresholdAboveCeiling τ w a →
    NotGenerallyReliable τ w aM aO := by
  sorry

/-- Given `N`, low moral accuracy with probability at least `1 - δ` and a
threshold above the ceiling give general reliability probability at most `δ`. -/
theorem reliabilityUnlikelyGiven {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Set Ω) (τ w a : ℝ) (aM aO : Ω → ℝ) (δ : ℝ≥0∞) :
    DomainWeightIsProportion w →
    OtherAccuracyAtMostOneEverywhere aO →
    ReliabilityThresholdAboveCeiling τ w a →
    LowMoralAccuracyLikelyGiven μ N aM a δ →
    GeneralReliabilityUnlikelyGiven μ N τ w aM aO δ := by
  sorry

/-- Low moral accuracy likely given `N ∩ E` and `E` likely given `N` make low
moral accuracy likely given `N`, with probability at least
`(1 - δ₁) * (1 - δ₂)`. -/
theorem evolutionBridge {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (N E : Set Ω) (aM : Ω → ℝ) (a : ℝ) (δ₁ δ₂ : ℝ≥0∞) :
    EvolutionLikelyGiven μ N E δ₂ →
    LowMoralAccuracyLikelyGivenEvolution μ N E aM a δ₁ →
    LowMoralAccuracyLikelyGiven μ N aM a (1 - (1 - δ₁) * (1 - δ₂)) := by
  sorry

/-- The survivor and adverse comparison models. -/
theorem domainWeightModels : DomainWeightModels := by
  sorry

end TruthCore.Results.Logic.DomainWeightedReliability
