module

public import TruthCore.Results.Causality.SelfLocation.Solution

/-! Analyst test of self-ascription in the case without repetition.
Sets of subjects stand for centered contents. Identifying a joint
answer with the proposition “I give here” uses this extensional
interpretation. It would need a further bridge for structured thoughts. -/

@[expose] public section
namespace TruthCore.Results.Causality.SelfLocation
open TruthCore.Causality.SelfLocation (response)
open TruthCore.Causality.SelfLocation.Control
open TruthCore.Causality.GiverAccess (givers)
open TruthCore.Causality.GiverAccess.Control
open TruthCore.Case.Catholicism (TransferRole)

/-- Grant actual apprehension also of the conjunction of the two answers. -/
def combined (a : Role) (S : Set Role) :=
  grasps false true a S ∨ S = answer false false ∩ answer false true

def supported (a : Role) (S : Set Role) := combined a S ∧ a ∈ S

/-- Even exact discrimination by two grounded responses does not by
itself supply apprehension of the role as one's own. Add their joint
content, retaining each earlier grounded answer. -/
theorem selfAscription :
    let role := givers q total .producer
    identifies false true ∧
    (∀ i, grounded false true .source (answer false i)) ∧
    role = answer false false ∩ answer false true ∧
    ¬ grasps false true .source role ∧
    (∀ a S, grounded false true a S → supported a S) ∧
    combined .source role ∧ supported .source role := by
  intro role
  obtain ⟨_, edge, _, _, _, _, _, _, plans, same, _, _, _, _, _, loc⟩ := tests
  have taken := (plans false).2.2.2.2
  have eq : role = answer false false ∩ answer false true := by
    ext a
    constructor
    · intro ha
      have e : a = .source := ha.2.1
      subst a
      exact ⟨(taken false).2, (taken true).2⟩
    · intro ha
      have e := loc a (same a) (fun i _ _ => by
        cases i
        · exact ha.1
        · exact ha.2)
      exact e.symm ▸ edge
  have joined : combined .source role := .inr eq
  refine ⟨loc, taken, eq, ?_, fun _ _ h => ⟨Or.inl h.1, h.2⟩, joined, joined, edge⟩
  intro h
  rcases h with left | ⟨_, right⟩
  · have other : TransferRole.supporter ∈ role := by
      rw [left]
      simp [answer, response, probes, first, TruthCore.Causality.EndSetting.Control.policy]
    exact (by decide : TransferRole.supporter ≠ .source) other.2.1
  · have other : TransferRole.recipient ∈ role := by
      rw [right]
      simp [answer, response, probes, second, TruthCore.Causality.EndSetting.Control.policy]
    exact (by decide : TransferRole.recipient ≠ .source) other.2.1

end TruthCore.Results.Causality.SelfLocation
