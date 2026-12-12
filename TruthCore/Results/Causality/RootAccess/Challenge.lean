import TruthCore.Causality.RootAccess

namespace TruthCore.Results.Causality.RootAccess
open TruthCore.Case.Catholicism
open TruthCore.Causality.RootJudgment
open TruthCore.Causality.RootAccuracy
open TruthCore.Causality.RootAccess
open TruthCore.Causality.RootAccess.TestAccess
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.EpistemicReasons
open TruthCore.Logic.FoundationPreference
open TruthCore.Explanation.InquiryPresence

theorem witness {B I R : Type} [Preorder R] (name : B → Prop) (f : Frame)
    (a : f.Agent) (content : Bool ↪ f.Content) (against : Bool ↪ f.Consideration)
    (rank : I → (Bool → Prop) → R)
    (judgment : BeliefComparison name f)
    (test : Application name f a content against rank) :
    ThereAreEpistemicReasons f.Reason := by
  sorry

theorem control : TestAccess.Control := by
  sorry

end TruthCore.Results.Causality.RootAccess
