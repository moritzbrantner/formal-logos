import TruthCore.Causality.CompactGrades

namespace TruthCore.Results.Causality.CompactGrades
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Latin.Aquinas.SummaTheologiae (MoreSuchHasThePerfectionReading)
open TruthCore.Causality.CompactGrades

theorem maximal {W B T R : Type} (F : GradesFrame W B T R) (τ : TopologicalSpace B)
    (hCompact : CompactBearers F τ) (hOpen : OpenBelow F τ)
    (hCycle : NoCycle F) (hAct : MoreSuchHasThePerfectionReading F.InAct F.MoreIn) :
    GradesToMaximumAtBeing F.InAct F.MoreIn F.esse := by
  sorry

theorem limitTest : LimitTest := by
  sorry

theorem failures : Failures := by
  sorry

end TruthCore.Results.Causality.CompactGrades
