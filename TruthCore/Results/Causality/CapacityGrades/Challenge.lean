import TruthCore.Causality.CapacityGrades

namespace TruthCore.Results.Causality.CapacityGrades
open TruthCore.Causality.CapacityGrades
open TruthCore.Causality.CapacityGrades.Control
open TruthCore.Causality.DeiFiliusAttributeField (ExcessInBeingIsExcessInAct)
open TruthCore.Causality.ParticipatedEsseScale
open TruthCore.Causality.Round3FourthWay (MoreInExceedsDegree)
open TruthCore.Latin.Aquinas.SummaTheologiae
open PrimaPars.Question3.Article4 (Profile)

theorem excess {B P R D : Type} [Preorder D] (p : Profile B P R)
    (moreIn : R → B → B → Prop) (selected : R → Prop)
    (level : R → D) (deg : R → B → D)
    (hHas : MoreSuchHasThePerfectionReading p.InAct moreIn)
    (hCompare : MoreInExceedsDegree moreIn deg)
    (hScale : OwnDegreeFromRealizedLevels p selected p.InAct level deg) :
    ExcessInBeingIsExcessInAct p.InAct moreIn p.esse := by
  sorry

theorem transfer : TransferCriterion := by
  sorry

theorem checks : Checks := by
  sorry

theorem tasks : TaskTest := by
  sorry

end TruthCore.Results.Causality.CapacityGrades
