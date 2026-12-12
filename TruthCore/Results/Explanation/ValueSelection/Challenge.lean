import TruthCore.Explanation.ValueSelection
import TruthCore.Logic.FixedPointSelection
import TruthCore.Results.Explanation.AbstractValueFoundation.Solution

namespace TruthCore.Results.Explanation.ValueSelection
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ValueSelection
open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)

theorem necessaryConcreteOfInvariantMaxima {W B X : Type} (V : ValueAccount W B X)
    (concrete : B → Prop) (grounds : W → B → B → Prop) (w : W)
    (hP : PermissiveLaw V) (hX : ExclusiveRealization V)
    (hT : ExistenceThroughRealization V) (hI : InvariantRealization V)
    (hM : SharedMember V concrete) :
    NecessaryConcreteAt ⟨V.ontic, concrete, grounds⟩ w := by
  sorry

open TruthCore.Explanation.ValueSelection.Example
open TruthCore.Causality.SelectionScope (Outcome)
open TruthCore.Causality.GoodFavouring.Model (better fits fitOrder)
open TruthCore.Causality.ImitabilityPlurality.Control (exchange)

theorem selectionCertificate : SelectionCertificate := by
  sorry

end TruthCore.Results.Explanation.ValueSelection
