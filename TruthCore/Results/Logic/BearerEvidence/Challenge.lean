import TruthCore.Logic.BearerEvidence
import TruthCore.Results.Logic.InvestigatorAssent.Solution
import Mathlib.Tactic.FinCases

namespace TruthCore.Results.Logic.BearerEvidence

open MeasureTheory Set
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.BearerEvidence
open TruthCore.Logic.InvestigatorAssent (inputs Budget Wins)
open TruthCore.Results.Logic.InvestigatorAssent (wins reason assent)

theorem being {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (report : B → (B → Bool) → Prop)
    (em : ExcludedMiddle)
    (existsAct : ExistingInActAt m.ontic G.InAct G.esse w)
    (fixed : Local m w report)
    (covers : Coverage G report) :
    ActualityOnlyInsofarAsBeingReading G.InAct G.esse := by
  sorry

theorem assessment : Assessment := by
  sorry

open TruthCore.Causality.CalibratedCoverage.Controls
open TruthCore.Logic.BearerEvidence.Control
open TruthCore.Logic.ThresholdBelief (skew)
open TruthCore.Logic.InvestigatorAssent.Control (investigator)
open TruthCore.Logic.EpistemicAccuracy (error)

theorem tests : Control.Tests := by
  sorry

end TruthCore.Results.Logic.BearerEvidence
