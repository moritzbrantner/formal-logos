module

public import TruthCore.Case.Catholicism.MostTrueOneWayBridge

/-!
# Maximal truth to maximal being from a one-way comparison: results (#1840)

Analyst formulations, attribution deferred; no premise is established.
-/

@[expose] public section

namespace TruthCore.Results.Case.Catholicism.MostTrueOneWayBridge

open TruthCore.Case.Catholicism.MostTrueOneWayBridge
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (AsToBeingSoToTruthReading)

/-- The core lemma: truth only with being and the one-way comparison give the
target. A maximum `m` in truth has truth, so it has being; if `y` were more a being
than `m`, by the one-way comparison `y` would be more true than `m`, against `m`'s
maximality in truth. -/
theorem mostTrueOfTruthOnlyWithBeing {W B T R : Type} (F : GradesFrame W B T R) (verum : R)
    (hPresence : TruthOnlyWithBeing F.InAct verum F.esse)
    (hOrder : MoreInBeingIsMoreTrueReading F.MoreIn verum F.esse) :
    MostTrueIsMostBeingReading F.InAct F.MoreIn verum F.esse := by
  intro m hm
  exact ⟨hPresence m hm.1, fun y hy => hm.2 y (hOrder y m hy)⟩

/-- Maximal truth is maximal being, from q.4 a.1 ad 3 (nothing has actuality except
insofar as it is) and the one-way comparison from being to truth. Of the actuality
premise only its instance at the respect of truth is used. -/
theorem mostTrueOfActualityAndOneWay {W B T R : Type} (F : GradesFrame W B T R) (verum : R)
    (hActual : ActualityOnlyInsofarAsBeingReading F.InAct F.esse)
    (hOrder : MoreInBeingIsMoreTrueReading F.MoreIn verum F.esse) :
    MostTrueIsMostBeingReading F.InAct F.MoreIn verum F.esse :=
  mostTrueOfTruthOnlyWithBeing F verum (fun x hx => hActual x verum hx) hOrder

/-- Strength order: the full truth/being agreement entails the one-way comparison
(its comparative clause, read from being to truth). -/
theorem oneWayOfAsToBeingSoToTruth {W B T R : Type} (F : GradesFrame W B T R) (verum : R)
    (hAgree : AsToBeingSoToTruthReading F.InAct F.MoreIn verum F.esse) :
    MoreInBeingIsMoreTrueReading F.MoreIn verum F.esse :=
  fun x y h => (hAgree.2 x y).mpr h

/-- The full agreement entails truth only with being, so the existing derivation
`MostTrueIsMostBeing.mostTrueIsMostBeing` factors through the core lemma: it is
used only through the one-way comparison and the presence clause. Not a corpus
result (truth only with being is not a corpus statement). -/
theorem truthOnlyWithBeingOfAsToBeingSoToTruth {W B T R : Type} (F : GradesFrame W B T R)
    (verum : R) (hAgree : AsToBeingSoToTruthReading F.InAct F.MoreIn verum F.esse) :
    TruthOnlyWithBeing F.InAct verum F.esse :=
  fun x h => (hAgree.1 x).mp h

/-- Exact characterization: given truth only with being, the target holds exactly
when the one-way comparison holds at every maximum in truth. The global one-way
premise is this condition extended to things not maximal in truth; an objection to
it that does not apply at a maximum in truth does not bear on the target. A
diagnostic, not a corpus result (its right side restates the target). -/
theorem mostTrue_iff_oneWayAtTruthMaxima {W B T R : Type} (F : GradesFrame W B T R)
    (verum : R) (hPresence : TruthOnlyWithBeing F.InAct verum F.esse) :
    MostTrueIsMostBeingReading F.InAct F.MoreIn verum F.esse ↔
      ∀ m, IsMaximumIn F.InAct F.MoreIn verum m →
        ∀ y, F.MoreIn F.esse y m → F.MoreIn verum y m := by
  constructor
  · intro hTarget m hm y hy
    exact absurd hy ((hTarget m hm).2 y)
  · intro hAt m hm
    exact ⟨hPresence m hm.1, fun y hy => hm.2 y (hAt m hm y hy)⟩

/-- A weakening of the existing intelligibility route (argument 2db4a37a): the
one-way comparison from one-way halves of its premises, being to intelligibility
(`IntelligibilityProportionedToBeing`) and intelligibility to truth
(`TruthOfThingsIsIntelligibility`); no converse half is used. Not a corpus
result (docs/notes/most-true-one-way-bridge-1840.md). -/
theorem oneWayOfIntelligibilityHalves {W B T R : Type} (F : GradesFrame W B T R)
    (verum intel : R)
    (hBeingIntel : ∀ x y, F.MoreIn F.esse x y → F.MoreIn intel x y)
    (hIntelTruth : ∀ x y, F.MoreIn intel x y → F.MoreIn verum x y) :
    MoreInBeingIsMoreTrueReading F.MoreIn verum F.esse := by
  intro x y h
  exact hIntelTruth x y (hBeingIntel x y h)

/-- The controls of `MostTrueOneWayBridge.Control.Controls`, checked by decision. -/
theorem controls : Control.Controls := by
  dsimp only [Control.Controls, ActualityOnlyInsofarAsBeingReading,
    MoreInBeingIsMoreTrueReading, MostTrueIsMostBeingReading, IsMaximumIn,
    AsToBeingSoToTruthReading, TruthOnlyWithBeing, MoreTrueIsMoreInBeing,
    Control.sInAct, Control.sMoreIn, Control.nInAct, Control.nMoreIn,
    Control.cInAct, Control.cMoreIn, Control.tInAct, Control.pInAct, Control.pMoreIn,
    Control.qInAct, Control.qMoreIn,
    TruthCore.Models.QuartaViaMaximumControls.CrossedTops.inAct,
    TruthCore.Models.QuartaViaMaximumControls.CrossedTops.moreIn]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun r x => ?_, fun r x y z => ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals (try cases r) <;> (try cases x) <;> (try cases y) <;> (try cases z) <;> decide

end TruthCore.Results.Case.Catholicism.MostTrueOneWayBridge
