import TruthCore.Logic.FoundationPreference
import TruthCore.Results.Logic.StoppingRuleDominance.Solution
import TruthCore.Results.Logic.BeliefReasonWitness.Solution
import TruthCore.Results.Explanation.ContingentPSRProjection.Solution

namespace TruthCore.Results.Logic.FoundationPreference

open TruthCore.Logic.FoundationPreference
open TruthCore.Logic.FoundationPreference.Existence
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.ParetoDominance
open TruthCore.Logic.StoppingRuleDominance
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.StoppingPoints (Foundation NecessaryFact Terminal)
open TruthCore.Explanation.PSRSelfApplication (BruteAt)

set_option synthInstance.maxSize 4096

theorem license (f : Frame) (role : OrdinaryDefinition f)
    (link : ConsiderationPresentation f) : Licensed f := by
  sorry

open TruthCore.Results.Logic.StoppingRuleDominance.Detail
open Foundations Foundations.Item

theorem ranking : OriginalRanks := by
  sorry

theorem original (f : Frame) (standard : Licensed f) : Original f := by
  sorry

open TruthCore.Explanation.ContingentExistenceScope
open TruthCore.Explanation.PSRSelfApplication (Supported)
open TruthCore.Explanation.ContingentPSRProjection (ExistenceProjectionAt)

theorem comparison : TruthCore.Logic.FoundationPreference.Existence.Comparison := by
  sorry

theorem matched : Advantage := by
  sorry

theorem preference {I R : Type} [Preorder R] (f : Frame) (a : f.Agent)
    (content : Bool ↪ f.Content) (against : Bool ↪ f.Consideration)
    (rank : I → Profile Bool → R) (standard : Licensed f)
    (casesData : Advantage) (survey : Application f a content against rank) :
    Verdict f a content against := by
  sorry

theorem sensitivity : Sensitivity := by
  sorry

open TruthCore.Logic.EpistemicReasons

/-- Transcription to the thin existential. The witness comes from the
verdict and carries no claim of independent warrant. -/
theorem reasonWitness (f : Frame) (a : f.Agent) (content : Bool ↪ f.Content)
    (against : Bool ↪ f.Consideration) (h : Verdict f a content against) :
    ThereAreEpistemicReasons f.Reason := by
  sorry

/-- The original comparison also has a witness when its own input is supplied. -/
theorem originalWitness {I R : Type} [Preorder R] (f : Frame) (a : f.Agent)
    (content : Set Item ↪ f.Content) (against : Set Item ↪ f.Consideration)
    (available : Set (Set Item)) (rank : I → Profile Item → R) (h : Original f)
    (hs : OriginalApplication f a content against available rank) :
    ThereAreEpistemicReasons f.Reason := by
  sorry

end TruthCore.Results.Logic.FoundationPreference
