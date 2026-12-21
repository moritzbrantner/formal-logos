import TruthCore.Causality.EmptyMomentEmptyHistory
import TruthCore.Results.Causality.InertEmptiness.Solution
import TruthCore.Results.Causality.GroundedBeginnings.Solution

namespace TruthCore.Results.Causality.EmptyMomentEmptyHistory
open TruthCore.Causality.EmptyMomentEmptyHistory
open TruthCore.Causality.EmptyMomentEmptyHistory.Control
open TruthCore.Causality.InertEmptiness (EmptinessStaysEmpty ConcreteEmptyAt)
open TruthCore.Causality.InertEmptiness.Control (universal all initialState exNihilo rooted)
open TruthCore.Causality.GroundedBeginnings (BeginningsHaveLastingGround PostAbsenceGroundingWellFounded)
open TruthCore.Causality.GroundedBeginnings.Control (falseGroundsTrue noGrounds)

/-- Scope of inert emptiness: the equivalence with "no concrete-empty moment
before a populated one", the reuse of `EmptyTruthmaker`'s empty and
possibly-empty predicates, and finite controls. Facts about
`initialState` already checked in `InertEmptiness.controls` and
`GroundedBeginnings.controls` are reused. -/
theorem controls : TruthCore.Causality.EmptyMomentEmptyHistory.Control.Certificate := by
  sorry

end TruthCore.Results.Causality.EmptyMomentEmptyHistory
