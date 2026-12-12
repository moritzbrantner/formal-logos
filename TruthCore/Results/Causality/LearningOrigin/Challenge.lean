import TruthCore.Causality.LearningOrigin

namespace TruthCore.Results.Causality.LearningOrigin
open TruthCore.Causality.LearningOrigin
open TruthCore.Causality.JointGroups (Exercise)
open TruthCore.Causality.ExerciseContribution (Step)
open TruthCore.Causality.AcquiredHistoryTransfer (CoveredAncestry)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Logic (ExcludedMiddle)

theorem origin {W B T R E I S : Type} (m : Exercise B E I S) (sel : B → E → Prop)
    (F : GradesFrame W B T R) (em : ExcludedMiddle) (ends : Terminating m sel)
    (sit : Situated m sel F) :
    OriginAlternative m sel F := by
  sorry

theorem ancestry {W B T R E I S : Type} (m : Exercise B E I S) (sel : B → E → Prop)
    (F : GradesFrame W B T R) (split : OriginAlternative m sel F)
    (indep : IndependentStarts m sel F) :
    CoveredAncestry m sel := by
  sorry

end TruthCore.Results.Causality.LearningOrigin
