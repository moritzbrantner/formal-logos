import TruthCore.Case.Catholicism.IntelligibilityOneWayHalves

/-!
# The one-way comparison from being to truth, through intelligibility: results (#1840)

Analyst formulations, attribution deferred; no premise is established.
-/

namespace TruthCore.Results.Case.Catholicism.IntelligibilityOneWayHalves

open TruthCore.Case.Catholicism.IntelligibilityOneWayHalves
open TruthCore.Case.Catholicism.MostTrueOneWayBridge (MoreInBeingIsMoreTrueReading)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.Round3FourthWay
  (TruthOfThingsIsIntelligibility IntelligibilityProportionedToBeing)
open TruthCore.Greek.Aristotle.Metaphysics (AsToBeingSoToTruthReading)

/-- The one-way comparison from being to truth, through intelligibility: if `x` is
more a being than `y`, it is more intelligible than `y` (first half), hence more
true than `y` (second half). No converse direction and no presence clause is used. -/
theorem oneWayOfIntelligibilityHalves {W B T R : Type} (F : GradesFrame W B T R)
    (verum intel : R)
    (hBeingIntel : MoreInBeingIsMoreIntelligibleReading F.MoreIn intel F.esse)
    (hIntelTruth : MoreIntelligibleIsMoreTrueReading F.MoreIn verum intel) :
    MoreInBeingIsMoreTrueReading F.MoreIn verum F.esse := by
  sorry

/-- Strength order: the proportion of intelligibility to being entails its
comparative clause read from being to intelligibility. -/
theorem beingIntelOfProportion {W B T R : Type} (F : GradesFrame W B T R) (intel : R)
    (hProp : IntelligibilityProportionedToBeing F.InAct F.MoreIn intel F.esse) :
    MoreInBeingIsMoreIntelligibleReading F.MoreIn intel F.esse := by
  sorry

/-- Strength order: truth of things as intelligibility entails its comparative
clause read from intelligibility to truth. -/
theorem intelTruthOfTruthIsIntelligibility {W B T R : Type} (F : GradesFrame W B T R)
    (verum intel : R)
    (hTruth : TruthOfThingsIsIntelligibility F.InAct F.MoreIn verum intel) :
    MoreIntelligibleIsMoreTrueReading F.MoreIn verum intel := by
  sorry

/-- The controls of `IntelligibilityOneWayHalves.Control.Controls`, checked by
decision. -/
theorem controls : Control.Controls := by
  sorry

end TruthCore.Results.Case.Catholicism.IntelligibilityOneWayHalves
