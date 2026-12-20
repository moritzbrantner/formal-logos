module

public import TruthCore.Results.Causality.SustainedAttention.Solution

/-! Apply the test to the two assignments in the earlier appraisal table.
The same bearer at true witnesses each comparison. -/

@[expose] public section
namespace TruthCore.Results.Causality.SustainedAttention
open TruthCore.Causality.AppraisalInclination
open TruthCore.Causality.AppraisalInclination.Control (row)
open TruthCore.Causality.SustainedAttention
open TruthCore.Causality.SustainedAttention.Example (trial)
open TruthCore.Causality.IntentionalExemplarExtension.Control (goodOwn noWill)
open TruthCore.Case.Catholicism (GodHasWill)

/-- The responsive case gets its strict pair from the operational premises.
The other two rows keep the earlier contemplative assignment and remove
one operational premise at a time. -/
theorem application :
    let options := fun (_ _ : Bool) => trial
    let forced := fun (_ _ : Bool) => { trial with available := {0} }
    (ResponseFits goodOwn id (row true) options ∧ OtherLoss goodOwn id options ∧
      OwnDifference goodOwn id (row true) ∧ GodHasWill goodOwn goodOwn) ∧
    (¬ ResponseFits goodOwn id (row false) options ∧ OtherLoss goodOwn id options ∧
      ¬ OwnDifference goodOwn id (row false) ∧ ¬ GodHasWill goodOwn noWill) ∧
    (ResponseFits goodOwn id (row false) forced ∧ ¬ OtherLoss goodOwn id forced ∧
      ¬ OwnDifference goodOwn id (row false) ∧ ¬ GodHasWill goodOwn noWill) := by
  intro options forced
  obtain ⟨_, _, _, _, _, loss, _, fit, miss, _, _, alone⟩ := tests
  obtain ⟨_, _, _, _, flat, _, no, common, _, _, _⟩ := AppraisalInclination.tests
  have yes : ResponseFits goodOwn id (row true) options := by
    intro g hg
    change g = true at hg
    subst g
    exact fit
  have other : OtherLoss goodOwn id options := fun _ _ => loss
  have diff := preference yes other
  have single : ResponseFits goodOwn id (row false) forced := fun _ _ => alone
  exact ⟨⟨yes, other, diff, AppraisalInclination.willFromResponse common.1
      common.2.2.1 common.2.2.2.1 diff common.2.2.2.2⟩,
    ⟨fun h => miss (h true rfl), other, flat, no⟩,
    ⟨single, fun h => flat (preference single h), flat, no⟩⟩

end TruthCore.Results.Causality.SustainedAttention
