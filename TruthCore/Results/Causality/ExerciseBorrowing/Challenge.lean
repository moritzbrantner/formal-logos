import TruthCore.Causality.ExerciseBorrowing

namespace TruthCore.Results.Causality.ExerciseBorrowing

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.BorrowedFullGround (SelfEdgeSourceBorrows)
open TruthCore.Causality.ExerciseBorrowing
open TruthCore.Causality.ExistentialSelfActualization (BearerPrior)
open TruthCore.Explanation.ExistenceIngredient (Fact)
open TruthCore.Modern.Fine.PureLogicOfGround (Sequent)

/-- A selected exercise gives the borrowing half of the strict-source route
when bearer-priority is mapped to weak ground for that exercise. -/
theorem sourceBorrowsOfExercise {W B E O : Type} (m : Profile W B) (w : W)
    (S : W → Set (Sequent (Fact B O))) (source : W → B → Fact B O)
    (Occurs : E → Prop) (bearer : E → B) (world : E → W) (label : E → O)
    (Prior : Sum B E → Sum B E → Prop)
    (hPrior : BearerPrior Occurs bearer Prior)
    (hSource : SelectedSourceExercise m w source Occurs bearer world label)
    (hExport : BearerPriorityToWeakGround m S Occurs bearer world label Prior) :
    SelfEdgeSourceBorrows m w S source := by
  sorry

/-- A full ground of the selected exercise can give the same weak return
through one of its members, without a mixed priority premise. -/
theorem sourceBorrowsOfExerciseFullGround {W B E O : Type} (m : Profile W B) (w : W)
    (S : W → Set (Sequent (Fact B O))) (source : W → B → Fact B O)
    (Occurs : E → Prop) (bearer : E → B) (world : E → W) (label : E → O)
    (hSource : SelectedSourceExercise m w source Occurs bearer world label)
    (hFull : ExerciseFullGroundWithBearer m S Occurs bearer world label) :
    SelfEdgeSourceBorrows m w S source := by
  sorry

/-- Matched omission controls for the priority export and strict contribution. -/
theorem controls : Control.MatchedControls := by
  sorry

/-- An essential-fact source and a distinct borrowing exercise coexist in
the matched profile. -/
theorem essentialSourceControl : Control.EssentialSourceControl := by
  sorry

end TruthCore.Results.Causality.ExerciseBorrowing
