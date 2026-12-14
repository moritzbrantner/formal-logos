import TruthCore.Causality.SelfLocation
import TruthCore.Results.Causality.EndSetting.Applications

namespace TruthCore.Results.Causality.SelfLocation
open TruthCore.Causality.SelfLocation
open TruthCore.Causality.EndSetting (Direction Conflicts Uptake)
open TruthCore.Causality.EsseCauseEfficiency (EfficiencyProfile)
open TruthCore.Causality.GiverAccess (givers Access)
open TruthCore.Logic.CorrectionCriterion (AdmitsCriterion)

theorem accessByChanges {B P R D C : Type}
    (q : EfficiencyProfile B P R) (Participated : B → Prop)
    (Total : B → B → R → Prop) (Has : B → D → Prop) (wisdom : D)
    (InPotency : B → R → Prop) (trial : B → Set B → Prop)
    (plan : Plan B) (choose : B → B → Set B → Prop)
    (only : B → Set B → C) (App Ground : B → C → Prop)
    (hDir : Direction q Participated Total trial choose)
    (hPlan : Protocol q Participated trial plan)
    (hIso : Isolation q Participated Total plan)
    (hRead : Reading q Participated Total Has wisdom InPotency plan choose only App Ground) :
    Access q Participated Total Has wisdom InPotency only App Ground := by
  sorry

theorem location : LocationLaw := by
  sorry

theorem tests : Control.Tests := by
  sorry

end TruthCore.Results.Causality.SelfLocation
