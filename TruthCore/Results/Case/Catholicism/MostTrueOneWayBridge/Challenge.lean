import TruthCore.Case.Catholicism.MostTrueOneWayBridge

/-!
# Maximal truth to maximal being from a one-way comparison: results (#1840)

Analyst formulations, attribution deferred; no premise is established.
-/

namespace TruthCore.Results.Case.Catholicism.MostTrueOneWayBridge

open TruthCore.Case.Catholicism.MostTrueOneWayBridge
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (AsToBeingSoToTruthReading)

/-- Maximal truth is maximal being, from q.4 a.1 ad 3 (nothing has actuality except
insofar as it is) and the one-way comparison from being to truth. Of the actuality
premise only its instance at the respect of truth is used. -/
theorem mostTrueOfActualityAndOneWay {W B T R : Type} (F : GradesFrame W B T R) (verum : R)
    (hActual : ActualityOnlyInsofarAsBeingReading F.InAct F.esse)
    (hOrder : MoreInBeingIsMoreTrueReading F.MoreIn verum F.esse) :
    MostTrueIsMostBeingReading F.InAct F.MoreIn verum F.esse := by
  sorry

/-- Strength order: the full truth/being agreement entails the one-way comparison
(its comparative clause, read from being to truth). -/
theorem oneWayOfAsToBeingSoToTruth {W B T R : Type} (F : GradesFrame W B T R) (verum : R)
    (hAgree : AsToBeingSoToTruthReading F.InAct F.MoreIn verum F.esse) :
    MoreInBeingIsMoreTrueReading F.MoreIn verum F.esse := by
  sorry

/-- The controls of `MostTrueOneWayBridge.Control.Controls`, checked by decision. -/
theorem controls : Control.Controls := by
  sorry

end TruthCore.Results.Case.Catholicism.MostTrueOneWayBridge
