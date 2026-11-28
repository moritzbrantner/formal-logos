import TruthCore.Causality.ImmaterialityGradeOrder
import TruthCore.Results.Causality.Round4Revisited.Solution

/-! Whether the grade order of immateriality is a free middle term of the case
result `5ae23956` (#2202). Analyst formulations, attribution deferred. -/

namespace TruthCore.Results.Causality.ImmaterialityGradeOrder

open TruthCore.Causality.ImmaterialityGradeOrder
open TruthCore.Causality.Round4Revisited
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Alternatives.ChineseRoom (AltogetherImmaterial)

/-- The converse countermodel, uniformly over every order with a grade below the
top. -/
theorem gradeBelowTopSeparatesClosure : GradeBelowTopSeparatesClosure := by
  sorry

/-- The controls of #2202; see `GradeOrderControls`. -/
theorem gradeOrderControls : GradeOrderControls := by
  sorry

end TruthCore.Results.Causality.ImmaterialityGradeOrder
