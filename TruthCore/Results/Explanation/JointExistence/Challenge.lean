import TruthCore.Explanation.JointExistence

namespace TruthCore.Results.Explanation.JointExistence

open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Explanation.ContributionDescent
open TruthCore.Explanation.JointExistence
open TruthCore.Explanation.PSRStrength

theorem ofJoint {W B F G : Type} (A : Arena W B F) (w : W) (h : Groups F G) (stop : F → Prop)
    (hj : JointAt A w h stop) : ContributorsAt A w h stop := by
  sorry

theorem ofContributors {W B F G : Type} (A : Arena W B F) (w : W) (c : B → Prop)
    (h : Groups F G) (stop : F → Prop)
    (hs : ContributorsAt A w h stop) (he : EligibleContributor A w c h)
    (hi : SourceStops A w c stop) : DeterminationAt A w c := by
  sorry

theorem missingInput : MissingInput := by
  sorry

theorem comparison : Comparison := by
  sorry

end TruthCore.Results.Explanation.JointExistence
