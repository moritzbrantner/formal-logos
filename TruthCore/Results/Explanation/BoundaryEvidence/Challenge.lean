import TruthCore.Explanation.BoundaryEvidence
import TruthCore.Results.Explanation.ContributionDescent.Solution

namespace TruthCore.Results.Explanation.BoundaryEvidence

open TruthCore.Explanation.BoundaryEvidence
open TruthCore.Explanation.BoundaryEvidence.Model
open TruthCore.Explanation.ContributionDescent
open TruthCore.Explanation.JointExistence (SourceStops)
open TruthCore.Explanation.PSRStrength
open TruthCore.Logic.JustificationIntrospection (Knows)

theorem determination {W B F I : Type} [Fintype I] (A : Arena W B F) (w : W)
    (c : B → Prop) (stop : F → Prop) (p : Panel I B)
    (hm : Mapped A w c p) (hc : Covered A stop p)
    (hs : SourceStops A w c stop) (he : ExcessAt A w p) :
    DeterminationAt A w c := by
  sorry

theorem assessment : Assessment := by
  sorry

theorem tests : Tests := by
  sorry

end TruthCore.Results.Explanation.BoundaryEvidence
