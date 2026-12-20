import TruthCore.Logic.InvestigatorAssent
import TruthCore.Results.Logic.ThresholdBelief.Solution
import TruthCore.Results.Logic.EpistemicAccuracy.Solution
import TruthCore.Results.Causality.DirectRootSupply.Solution
import Mathlib.Tactic.FinCases

namespace TruthCore.Results.Logic.InvestigatorAssent
open MeasureTheory Set
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Case.Catholicism
open TruthCore.Logic.EpistemicAccuracy (error)
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.EpistemicAuthority
open TruthCore.Logic.ThresholdBelief
open TruthCore.Logic.InvestigatorAssent

theorem assent {Ω W B V T R : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (m : Ω → Profile W B) (w : Ω → W)
    (G : Ω → GradesFrame V B T R) (part : Ω → B → B → Prop) (name : Ω → B → Prop)
    (μ : Measure Ω) (k : ℝ) (S : Set Ω)
    (f : Frame) (a : f.Agent) (r : f.Consideration) (aims : f.Preference → Prop)
    (code : Set Ω → f.Content) (actual : Ω)
    (bound : Budget μ k S (inputs m w G part name))
    (standard : Standard μ k f a r aims code actual)
    (ordinary : OrdinaryDefinition f) (goal : GoalRelativeForce f aims) :
    Verdict μ k f a r code actual (inputs m w G part name) {s | GodExists (name s)} := by
  sorry

open TruthCore.Logic.InvestigatorAssent.Control

theorem tests : Control.Tests := by
  sorry

end TruthCore.Results.Logic.InvestigatorAssent
