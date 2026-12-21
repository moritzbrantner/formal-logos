module

public import Mathlib.Probability.ConditionalProbability

/-! Analyst formulation for #1587, attribution deferred: when does moral
unreliability lower general cognitive reliability? It bears on the comparative
reliability route of McIntosh's argument #121 (`STMT-CC100-121-QUALITATIVE-RELIABILITY-LIKELIHOODS`,
988873c7) and on the moral-accuracy analysis of #1585 and #1586. No accuracy,
domain weight, threshold or probability below is attributed to any author.

Accuracy is split over two domains of questions. `aM` is the accuracy (share of
true verdicts) on the specified moral questions, `aO` the accuracy on all other
questions, and `w` the share of the moral questions in the weighting that
defines overall accuracy:

  `overallAccuracy w aM aO = w * aM + (1 - w) * aO`.

"Generally reliable" is read here as the threshold sense
`GenerallyReliable τ w aM aO : τ ≤ overallAccuracy w aM aO`: overall accuracy
at least `τ`. This is one numeric sense only. A self-undermining defeater
(`GlobalThesisBoundaries`, 9071c980) concerns what a subject can rationally
assess about a basis, not a false-belief frequency, and none of the theorems
below is about that defeater.

The domain weight `w`, the moral accuracy bound `a`, the threshold `τ` and the
probability bounds `δ`, `δ₁`, `δ₂` are inputs. Their calibration is open: which
weighting of questions defines general reliability, how large the moral share
of that weighting is, and how likely low moral accuracy is on a hypothesis.
The finite models are stipulated comparison values, not estimates. Nothing in
the theorems is specific to moral questions: the split into two domains is a
parameter, and analyses of moral accuracy (#1585, #1586) enter only through the
open values of `a` and the probability bounds.

The averaging sense makes low accuracy on a lightly weighted domain compatible
with general reliability. A rival, domain-wise sense (accuracy at least `τ` in
each specified domain) is not encoded here; under it, moral accuracy below `τ`
rules out general reliability for every positive `w`.
-/

@[expose] public section
namespace TruthCore.Logic.DomainWeightedReliability
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Overall accuracy as the `w`-weighted average of moral accuracy `aM` and
other-domain accuracy `aO`. -/
def overallAccuracy (w aM aO : ℝ) : ℝ := w * aM + (1 - w) * aO

/-- The moral domain weight is a proportion: `0 ≤ w ≤ 1`. -/
def DomainWeightIsProportion (w : ℝ) : Prop := 0 ≤ w ∧ w ≤ 1

/-- Other-domain accuracy is a share of correct verdicts, so at most one. -/
def OtherAccuracyAtMostOne (aO : ℝ) : Prop := aO ≤ 1

/-- Accuracy on the specified moral questions is at most `a`. -/
def MoralAccuracyAtMost (aM a : ℝ) : Prop := aM ≤ a

/-- Overall accuracy is at most the ceiling `1 - w * (1 - a)` that a moral
accuracy of at most `a` leaves. -/
def OverallAccuracyAtMostMoralCeiling (w aM aO a : ℝ) : Prop :=
  overallAccuracy w aM aO ≤ 1 - w * (1 - a)

/-- Threshold sense of general reliability: overall accuracy is at least `τ`. -/
def GenerallyReliable (τ w aM aO : ℝ) : Prop := τ ≤ overallAccuracy w aM aO

/-- Cognition is not generally reliable in the threshold sense. -/
def NotGenerallyReliable (τ w aM aO : ℝ) : Prop := ¬ GenerallyReliable τ w aM aO

/-- The reliability threshold exceeds the ceiling `1 - w * (1 - a)`. -/
def ReliabilityThresholdAboveCeiling (τ w a : ℝ) : Prop := 1 - w * (1 - a) < τ

/-- The reliability threshold is at most the ceiling `1 - w * (1 - a)`. -/
def ReliabilityThresholdAtMostCeiling (τ w a : ℝ) : Prop := τ ≤ 1 - w * (1 - a)

/-! ### The probabilistic form

`μ` is a measure on scenarios, `N : Set Ω` a hypothesis (for #121, naturalism),
and `aM aO : Ω → ℝ` the accuracies in each scenario; the weight `w` and the
threshold `τ` are fixed across scenarios. Probabilities given `N` are Mathlib's
conditional measure `μ[· | N]`. -/

/-- Other-domain accuracy is at most one in every scenario. -/
def OtherAccuracyAtMostOneEverywhere {Ω : Type} (aO : Ω → ℝ) : Prop := ∀ ω, aO ω ≤ 1

/-- Given `N`, moral accuracy is at most `a` with probability at least `1 - δ`;
the event is measurable. -/
def LowMoralAccuracyLikelyGiven {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Set Ω) (aM : Ω → ℝ) (a : ℝ) (δ : ℝ≥0∞) : Prop :=
  MeasurableSet {ω | aM ω ≤ a} ∧ 1 - δ ≤ μ[{ω | aM ω ≤ a} | N]

/-- Given `N`, general reliability in the threshold sense has probability at
most `δ`. If `μ N` is `0` or `∞`, `μ[· | N]` is the zero measure and this holds
for every `δ`; as a reading of a low probability given `N` it needs
`0 < μ N < ∞`. -/
def GeneralReliabilityUnlikelyGiven {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Set Ω) (τ w : ℝ) (aM aO : Ω → ℝ) (δ : ℝ≥0∞) : Prop :=
  μ[{ω | GenerallyReliable τ w (aM ω) (aO ω)} | N] ≤ δ

/-! ### The evolution bridge

If low moral accuracy is likely given `N` only together with an evolutionary
hypothesis `E` (likely given `N ∩ E`), the bound given `N` below uses the
further input that `E` is likely given `N`. -/

/-- `N` and `E` are measurable, `N` has finite mass, and given `N` the
hypothesis `E` has probability at least `1 - δ₂`. -/
def EvolutionLikelyGiven {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (N E : Set Ω) (δ₂ : ℝ≥0∞) : Prop :=
  MeasurableSet N ∧ MeasurableSet E ∧ μ N ≠ ∞ ∧ 1 - δ₂ ≤ μ[E | N]

/-- Given `N ∩ E`, moral accuracy is at most `a` with probability at least
`1 - δ₁`; the event is measurable. -/
def LowMoralAccuracyLikelyGivenEvolution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (N E : Set Ω) (aM : Ω → ℝ) (a : ℝ) (δ₁ : ℝ≥0∞) : Prop :=
  MeasurableSet {ω | aM ω ≤ a} ∧ 1 - δ₁ ≤ μ[{ω | aM ω ≤ a} | N ∩ E]

/-! ### Comparison models -/

/-- Two stipulated value sets with moral accuracy `1/5`, other accuracy `1`
and threshold `9/10`. Survivor: with moral weight `1/20` overall accuracy is
`24/25`, equal to the ceiling `1 - (1/20)(1 - 1/5)`, and the threshold is met.
Adverse: with moral weight `1/2` overall accuracy is `3/5` and the threshold is
not met. -/
def DomainWeightModels : Prop :=
  overallAccuracy (1 / 20) (1 / 5) 1 = 24 / 25 ∧
  1 - (1 / 20) * (1 - 1 / 5) = (24 / 25 : ℝ) ∧
  GenerallyReliable (9 / 10) (1 / 20) (1 / 5) 1 ∧
  overallAccuracy (1 / 2) (1 / 5) 1 = 3 / 5 ∧
  NotGenerallyReliable (9 / 10) (1 / 2) (1 / 5) 1

end TruthCore.Logic.DomainWeightedReliability
