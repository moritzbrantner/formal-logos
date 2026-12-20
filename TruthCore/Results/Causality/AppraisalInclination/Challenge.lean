import TruthCore.Causality.AppraisalInclination

namespace TruthCore.Results.Causality.AppraisalInclination
open TruthCore.Causality.AppraisalInclination
open TruthCore.Causality.IntellectualAppetite
open TruthCore.Case.Catholicism (GodHasIntellect GodHasWill)

theorem boundary : Boundary := by
  sorry

theorem willFromResponse {B F S R : Type}
    {God Intellect Will : B → Prop} {HasForm Appraises : B → F → Prop}
    {Intelligible : F → Prop} {primary : B → F} {D : B → F → Comparison S R}
    (hi : GodHasIntellect God Intellect)
    (ha : PrincipalAppraisal God Intellect HasForm Appraises Intelligible primary D)
    (hw : NoReversal God primary D)
    (hd : OwnDifference God primary D)
    (hr : AppraisedInclinationIsWill God Appraises (fun g f => Rest (D g f)) Intelligible Will) :
    GodHasWill God Will := by
  sorry

theorem appraisal {B F S R : Type}
    {God Intellect : B → Prop} {HasForm Appraises : B → F → Prop}
    {Intelligible : F → Prop} {primary : B → F} {D : B → F → Comparison S R}
    (ha : PrincipalAppraisal God Intellect HasForm Appraises Intelligible primary D) :
    GodIntellectApprehendsGood God Intellect HasForm Appraises Intelligible := by
  sorry

theorem tests : TruthCore.Causality.AppraisalInclination.Control.Tests := by
  sorry

end TruthCore.Results.Causality.AppraisalInclination
