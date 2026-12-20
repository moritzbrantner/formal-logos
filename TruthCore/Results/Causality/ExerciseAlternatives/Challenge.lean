import TruthCore.Causality.ExerciseAlternatives
import TruthCore.Results.Causality.ExerciseContributionGround.Solution

namespace TruthCore.Results.Causality.ExerciseAlternatives

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.BorrowedFullGround
open TruthCore.Causality.BorrowedRegionEntry (supply_of_restrict)
open TruthCore.Causality.ExerciseBorrowing
open TruthCore.Causality.ExerciseContribution (Step)
open TruthCore.Causality.ExerciseContributionGround
open TruthCore.Causality.ExerciseAlternatives
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Causality.JointGroups (Groups Exercise)
open TruthCore.Causality.ParticularActuality (restrict)
open TruthCore.Causality.ProductiveDeletion (withoutInputs SuppliedStep)
open TruthCore.Explanation.ExistenceIngredient (Fact positive essential other)
open TruthCore.Logic.Regress (Graph)
open TruthCore.Modern.Fine.PureLogicOfGround
open TruthCore.Modern.Fine.PureLogicOfGround.Sequent
open TruthCore.Results.Modern.Fine.InfiniteDescent (HoldsAtRank holdsAtRank_of_derivable)
open TruthCore.Causality.ExerciseBorrowing.Control
open TruthCore.Causality.ExerciseContributionGround.Test
open TruthCore.Causality.ExerciseAlternatives.Example

theorem boundary : Boundary := by
  sorry

theorem isolation : IsolationTest := by
  sorry

theorem contributionOfLoss {W B E O G : Type} (m : Profile W B)
    (h : W → Groups (Fact B O) G) (I : W → Fact B O → Prop)
    (Occurs : E → Prop) (bearer : E → B) (world : E → W) (label : E → O)
    (hLoss : ExerciseContributorLoss m h I Occurs bearer world label) :
    BearerContribution m h I Occurs bearer world label := by
  sorry

theorem borrowsOfContribution {W B E O G : Type} (m : Profile W B) (w : W)
    (S : W → Set (Sequent (Fact B O))) (source : W → B → Fact B O)
    (h : W → Groups (Fact B O) G) (I : W → Fact B O → Prop)
    (Occurs : E → Prop) (bearer : E → B) (world : E → W) (label : E → O)
    (hSource : SelectedSourceExercise m w source Occurs bearer world label)
    (hContribution : BearerContribution m h I Occurs bearer world label)
    (hExport : ContributionToGround h I S) :
    SelfEdgeSourceBorrows m w S source := by
  sorry

theorem comparison : Example.Comparison := by
  sorry

theorem feedbackTest : Example.FeedbackBoundary := by
  sorry

end TruthCore.Results.Causality.ExerciseAlternatives
