module

public import TruthCore.Logic.ParetoDominance

@[expose] public section

namespace TruthCore.Results.Logic.ParetoDominance

open TruthCore.Logic.ParetoDominance

/-- Weight-free Pareto dominance, first slice (#2315): general order, ranking,
assessment, matched-extension and assertion laws; order, assessment, coverage
and assertion controls; and the boundary of the dominance-to-reason bridge. -/
theorem certificate : Certificate :=
  ⟨generalLaws, orderControls, assessmentControls, coverageControls, assertionControls,
    bridgeBoundary⟩

end TruthCore.Results.Logic.ParetoDominance
