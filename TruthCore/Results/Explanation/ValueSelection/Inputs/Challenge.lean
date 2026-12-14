import TruthCore.Explanation.ValueSelection.Inputs
import TruthCore.Results.Explanation.ValueSelection.Maxima.Solution
import TruthCore.Results.Explanation.ObjectiveProbability.Solution
import TruthCore.Results.Causality.SelectionScope.Solution

namespace TruthCore.Results.Explanation.ValueSelection.Inputs

open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ValueSelection
open TruthCore.Explanation.ValueSelection.Maxima
open TruthCore.Explanation.ValueSelection.Inputs
open TruthCore.Mereology.Fission1397 (Equivariant)
open TruthCore.Causality.SelectionScope
open TruthCore.Explanation.ObjectiveProbability (uniformLaw flipSecond Invariant)

theorem invariantOfFixedInput {W B X D : Type} (V : ValueAccount W B X)
    (move : (V.better ≃r V.better) → Equiv.Perm D) (pick : D → X)
    (hL : EqualLowerSets V) (hP : PermissiveLaw V) (hF : FixedInput V move pick) :
    InvariantRealization V := by
  sorry

theorem exclusiveOfFixedInput {W B X D : Type} (V : ValueAccount W B X)
    (move : (V.better ≃r V.better) → Equiv.Perm D) (pick : D → X)
    (hL : EqualLowerSets V) (hP : PermissiveLaw V) (hF : FixedInput V move pick) :
    ExclusiveRealization V := by
  sorry

theorem inputCertificate : InputCertificate := by
  sorry

end TruthCore.Results.Explanation.ValueSelection.Inputs
