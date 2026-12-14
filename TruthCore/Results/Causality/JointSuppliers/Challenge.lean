import TruthCore.Causality.JointSuppliers
import TruthCore.Results.Causality.MaximumCausation.Solution

namespace TruthCore.Results.Causality.JointSuppliers
open TruthCore.Causality.JointSuppliers
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)

theorem joining {B P R : Type} (p : Profile B P R) (A D : Table p)
    (hIsolate : Isolation p A) (hOne : Individual p A D)
    (hRetain : RetainsInput p A D) (hInter : Intersection p A D) :
    LocalForksJoin (graph p) := by
  sorry

theorem realization : Realization := by
  sorry

theorem tests : Control.Tests := by
  sorry

end TruthCore.Results.Causality.JointSuppliers
