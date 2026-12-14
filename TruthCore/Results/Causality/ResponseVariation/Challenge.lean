import TruthCore.Causality.ResponseVariation
import TruthCore.Results.Logic.BearerEvidence.Solution
import TruthCore.Results.Causality.EpisodeGround.Solution
import TruthCore.Results.Causality.ContingentBeingNodeReconciled.Solution

namespace TruthCore.Results.Causality.ResponseVariation
open TruthCore.Causality.ResponseVariation
open TruthCore.Causality.EpisodeGround
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.ContingentBeingNode
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.BearerEvidence (Detected Local)

theorem causeOrBackground {V B T R E : Type} (G : GradesFrame V B T R)
    (index : B → R → E) (q : Trials B R) (extra : B → R → Set B)
    (em : ExcludedMiddle) (closed : WithBackground G q extra)
    (needs : RequiresToken G index q) (loss : TokenLoss G index q) :
    ∀ c x r t, x ≠ c → G.InAct x r → r ≠ G.esse → Token G index c x r t →
      G.CausesIn c t G.esse → G.CausesIn c x r ∨ c ∈ extra x r := by
  sorry

theorem credit {V B T R E : Type} (G : GradesFrame V B T R)
    (index : B → R → E) (q : Trials B R)
    (em : ExcludedMiddle) (closed : ProducersFix G q)
    (needs : RequiresToken G index q) (loss : TokenLoss G index q) :
    GeneralCredit G index := by
  sorry

theorem notCollapsed {W B : Type} (m : Profile W B) (w : W) (x : B)
    (response : W → Prop) (variation : Varies m w x response) :
    RouteNotCollapsedAt m.ontic w := by
  sorry

theorem contingent {W B : Type} (m : Profile W B) (w : W) (x t : B)
    (response : W → Prop) (variation : Varies m w x response)
    (token : ActualConcrete m w t) (fixed : ContentFixed m w t response) :
    SomeActualContingentAt m w := by
  sorry

theorem comparison : Control.Cases := by
  sorry

end TruthCore.Results.Causality.ResponseVariation
