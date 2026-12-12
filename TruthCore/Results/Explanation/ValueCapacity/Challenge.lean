import TruthCore.Explanation.ValueCapacity
import TruthCore.Results.Explanation.ValueSelection.Maxima.Solution

namespace TruthCore.Results.Explanation.ValueCapacity
open TruthCore.Explanation.ValueCapacity
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)

theorem necessary {W B : Type} [DecidableEq B] {k : Nat}
    (V : ValueAccount W B (Population B k)) (rank : B → Nat) (concrete : B → Prop)
    (grounds : W → B → B → Prop) (w : W)
    (law : PermissiveLaw V) (through : ExistenceThroughRealization V)
    (members : Members V) (positive : Positive V) (priority : Priority V rank)
    (room : Room k rank concrete) :
    NecessaryConcreteAt ⟨V.ontic, concrete, grounds⟩ w := by
  sorry

theorem certificate : Certificate := by
  sorry

end TruthCore.Results.Explanation.ValueCapacity
