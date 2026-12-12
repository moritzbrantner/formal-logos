import TruthCore.Causality.ExerciseComposition
import TruthCore.Results.Causality.ExerciseAlternatives.Solution

namespace TruthCore.Results.Causality.ExerciseComposition

open TruthCore.Causality.ExerciseComposition
open TruthCore.Causality.AcquiredHistoryTransfer (CreditWarrantsCause)
open TruthCore.Causality.BorrowedRegionEntry (Entry entryOfSupply)
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Causality.ExerciseAlternatives (Marked)
open TruthCore.Causality.ExerciseContribution (Step Credit ThroughAt)
open TruthCore.Causality.JointGroups (Exercise)
open TruthCore.Causality.ProductiveDeletion (SuppliedStep)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)
open TruthCore.Latin.Aquinas.DeEnte (ActualEsseCause)
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)

theorem compose {B P R E G S : Type} (p : Profile B P R) (m : Exercise B E G S)
    (tag : E → R) (I : E → Prop)
    (outputs : SuppliedExercises p m tag I) (receipt : UniformReceipt p m tag)
    (entries : EntriesAtEsse p m tag I) (credit : CreditWarrantsCause m tag p.CausesIn) :
    ActualEsseCauseComposes p := by
  sorry

theorem missed {B P R E G S : Type} (p : Profile B P R) (m : Exercise B E G S)
    (tag : E → R) (I : E → Prop)
    (outputs : SuppliedExercises p m tag I) (receipt : UniformReceipt p m tag)
    (credit : CreditWarrantsCause m tag p.CausesIn) :
    MissedCredit p m tag I := by
  sorry

open TruthCore.Causality.ExerciseComposition.Test
open TruthCore.Causality.ExerciseContribution.Press (Role Respect)

theorem tests : Tests := by
  sorry

theorem fromOtherEntries {B P R E G S : Type} (p : Profile B P R) (m : Exercise B E G S)
    (tag : E → R) (I : E → Prop)
    (hEM : TruthCore.Logic.ExcludedMiddle) (cost : MissedCredit p m tag I)
    (other : OtherEntriesReached p m tag I) : ActualEsseCauseComposes p := by
  sorry

theorem restrictEntries {B P R E G S : Type} (p : Profile B P R) (m : Exercise B E G S)
    (tag : E → R) (I : E → Prop)
    (entries : EntriesAtEsse p m tag I) : OtherEntriesReached p m tag I := by
  sorry

theorem entryComparison : EntryComparison := by
  sorry

end TruthCore.Results.Causality.ExerciseComposition
