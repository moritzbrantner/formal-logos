import TruthCore.Causality.GivenPower
import TruthCore.Results.Causality.JointSuppliers.Solution
import TruthCore.Results.Explanation.BorrowedExercise.Solution

namespace TruthCore.Results.Causality.GivenPower
open TruthCore.Causality.GivenPower
open TruthCore.Causality.JointSuppliers (Node)
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)
open TruthCore.Explanation.BorrowedExercise
open TruthCore.Causality.DerivativeJointPower (Supply)

theorem cause {B P R E G S : Type} (p : Profile B P R)
    (m : Networks p E G S) (cap : Powers p E S)
    (stable : Stable p m cap) (withdraw : Withdrawal p m) :
    LenderCause p m cap := by
  sorry

theorem joining {B P R E G S : Type} (p : Profile B P R)
    (m : Networks p E G S) (cap : Powers p E S)
    (supply : Supplied p m cap) (one : OneBearer p m cap)
    (causeOfHolder : LenderCause p m cap) :
    LocalForksJoin (graph p) := by
  sorry

theorem tests : Control.Tests := by
  sorry

end TruthCore.Results.Causality.GivenPower
