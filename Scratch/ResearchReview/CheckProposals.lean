import TruthCore.Logic.RetorsionApplications
import TruthCore.Results.Explanation.InquiryPresence.Doubt

/-!
Reviewer exercises from the planning trial in docs/notes/reuse-audit-2026-12-10.md §12.
Run with lake env lean Scratch/ResearchReview/CheckProposals.lean.
These examples replay existing controls at the inputs of 2c352e1f and e29f44e9.
They make no choice of the correct interpretation or the actual inventory.
-/

open TruthCore.Logic.EpistemicReasonBearer TruthCore.Logic.EpistemicReasons
open TruthCore.Logic.GlobalThesisBoundaries TruthCore.Logic.EpistemicUnderminers
open TruthCore.Results.Logic.EpistemicReasonBearer
open TruthCore.Causality.ExistenceActuality
open TruthCore.Results.Explanation.InquiryPresence.Doubt
open TruthCore.Logic.RetorsionApplications (survivingBasisWitnessesReason)

-- Delete the warrant-to-support condition. The remaining two premises can
-- hold with no belief reason. The attribution rule has no instances here.
example :
    let f := reliabilityControl true true true
    let ext := { f with supports := fun _ _ _ => False }
    SomeJustifiedBelief ext.accepts ext.warranted ∧
      SurvivingBasisGivesReason ext (fun _ _ => False) ∧
      ¬ ThereAreEpistemicReasons (fun (_ : ext.Agent) (_ : ext.Content) => False) := by
  intro f ext
  obtain ⟨_, _, h3⟩ := warrantControls
  exact ⟨h3.1, h3.2.1, fun ⟨_, _, h⟩ => h⟩

-- Even with concreteness interpreted using esse, presence of any reason
-- bearer and the classification rule can hold in an empty inventory.
example :
    ExistingInActAt (scene none).ontic (act none) () () ∧
    ReasonBearerPresentAt (reason none) (fun _ => true) (scene none).ontic () ∧
    EpistemicNihilism (reason none) ∧ ¬ populated none := by
  obtain ⟨_, _, hAll, _, _, _, hNil, _, _, hEmpty, _⟩ := comparison
  exact ⟨(hAll none).1, (hAll none).2, hNil, hEmpty⟩

-- A valid replacement. Take the support witness from the silent case.
-- Nobody accepts a warranted belief here. The attribution, presence and
-- classification rules still have to be supplied for this application.
example :
    let f := reliabilityControl true true true
    let silent := { f with accepts := fun _ _ => False }
    ¬ SomeJustifiedBelief silent.accepts silent.warranted ∧
    (let s := some true
     SurvivingBasisGivesReason silent (UndefeatedSupport silent) ∧
     ReasonBearerPresentAt (UndefeatedSupport silent) (fun _ => true) (scene s).ontic () ∧
     ExistingInActAt (scene s).ontic (act s) () ()) ∧
    ∀ (Reason : silent.Agent → silent.Content → Prop) (s : Option Bool),
      SurvivingBasisGivesReason silent Reason →
      ReasonBearerPresentAt Reason (fun _ => true) (scene s).ontic () →
      ExistingInActAt (scene s).ontic (act s) () () →
      populated s := by
  intro f silent
  obtain ⟨noBelief, a, p, b, supports, survives⟩ := warrantControls.1
  refine ⟨noBelief, ?_, ?_⟩
  · exact ⟨fun _ b _ hs hu => ⟨b, hs, hu⟩, fun _ _ _ => rfl, fun _ h => h⟩
  intro Reason s counts present classify
  exact populationFromReasons Reason (fun _ => true) (scene s).ontic (act s) () ()
    (survivingBasisWitnessesReason silent Reason a b p supports survives counts)
    present classify
