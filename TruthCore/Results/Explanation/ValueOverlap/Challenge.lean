import TruthCore.Explanation.ValueOverlap
import TruthCore.Results.Modal.FiniteHitting.Solution
import TruthCore.Results.Modal.PopulationClosureExactImpliesAmalgamation.Solution
import TruthCore.Results.Explanation.ValueIndependence.Solution
import TruthCore.Results.Explanation.ValueSelection.Solution

namespace TruthCore.Results.Explanation.ValueOverlap
open TruthCore.Explanation.ValueOverlap
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual
open TruthCore.Modal.FiniteHitting (component)

theorem necessary {W B X : Type} (V : ValueAccount W B X) (concrete : B → Prop)
    (grounds : W → B → B → Prop) (w : W)
    (law : PermissiveLaw V) (through : ExistenceThroughRealization V)
    (top : TopDominance V) (meet : Intersections V) (gain : Gains V)
    (pop : Populated V concrete) (finite : FiniteTop V concrete) :
    NecessaryConcreteAt ⟨V.ontic, concrete, grounds⟩ w := by
  sorry

theorem certificate : Certificate := by
  sorry

end TruthCore.Results.Explanation.ValueOverlap
