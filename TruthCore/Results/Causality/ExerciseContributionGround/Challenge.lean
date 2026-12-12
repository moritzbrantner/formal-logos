import TruthCore.Causality.ExerciseContributionGround
import TruthCore.Results.Causality.ProductiveDeletion.Solution
import TruthCore.Results.Causality.ExerciseBorrowing.Solution

namespace TruthCore.Results.Causality.ExerciseContributionGround

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.BorrowedFullGround
open TruthCore.Causality.ExerciseBorrowing
open TruthCore.Causality.ExerciseContributionGround
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Causality.ProductiveDeletion (withoutInputs SuppliedStep)
open TruthCore.Explanation.ExistenceIngredient (Fact positive essential other)
open TruthCore.Explanation.ExplanatoryClosure (allMembers FullSupply)
open TruthCore.Modern.Fine.PureLogicOfGround
open TruthCore.Modern.Fine.PureLogicOfGround.Sequent

theorem borrowsOfContributorLoss {W B E O G : Type} (m : Profile W B) (w : W)
    (S : W → Set (Sequent (Fact B O))) (source : W → B → Fact B O)
    (h : W → Groups (Fact B O) G) (I : W → Fact B O → Prop)
    (Occurs : E → Prop) (bearer : E → B) (world : E → W) (label : E → O)
    (hSource : SelectedSourceExercise m w source Occurs bearer world label)
    (hLoss : ExerciseContributorLoss m h I Occurs bearer world label)
    (hExport : ContributionToGround h I S) :
    SelfEdgeSourceBorrows m w S source := by
  sorry

theorem roleControls : Test.Controls := by
  sorry

end TruthCore.Results.Causality.ExerciseContributionGround
