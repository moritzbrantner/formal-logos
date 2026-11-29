import TruthCore.Explanation.NextValueExposure
import TruthCore.Results.Explanation.AdjacentPairContainment.Solution
import TruthCore.Results.Explanation.NoFoundationLawChaos.Solution

/-! #2103 slice 1: the #1808 stance discipline from populated one-step
recombination, without #1874's prefix closure. The proof composes
`recombinationFork` (populated one-step extension gives finite richness),
`exposureCertificate` (finite richness gives adjacent-pair and then one-bit
richness) and `Norm.selfApplication`, the step #1808's `internalDiscipline`
uses, now with the two opposite next values supplied by the selector instead
of the fixed histories `on` and `delayedFailure (n+1)`. -/

namespace TruthCore.Results.Explanation.NextValueExposure

open TruthCore.Modern.Hume.Induction (Trace delayedFailure)
open TruthCore.Epistemology.UltimateExplanation (on Cell openFuture Follows payoff Action)
open TruthCore.Epistemology.NoFoundationPractice
open TruthCore.Explanation.NoFoundationLawChaos
open TruthCore.Explanation.AdjacentPairContainment
open TruthCore.Explanation.NextValueExposure
open TruthCore.Results.Explanation.NoFoundationLawChaos.Adapters (selectorStance)
open TruthCore.Logic.SelfApplication

/-- The registered composition: the #1808 stance discipline for any selector
that is populated and one-step rich at every cutoff, for every supplied
entitlement predicate. Prefix closure is not used. -/
theorem disciplineFromRecombination (allowed : Trace → Prop)
    (entitled : Claim → Prop)
    (populated : PopulatedAtEveryCutoff allowed)
    (step : OneStepRichAtEveryCutoff allowed) :
    SelectorStanceDiscipline allowed entitled := by
  sorry

theorem controls : Controls := by
  sorry

end TruthCore.Results.Explanation.NextValueExposure
