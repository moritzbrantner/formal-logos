module

public import TruthCore.Results.Causality.SelfLocation.Solution

/-! Analyst tests of self-ascription and the information available to a subject.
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

open TruthCore.Causality.SelfLocation (Protocol Plan Isolation changes)
open TruthCore.Causality.EsseCauseEfficiency (EfficiencyProfile)
open TruthCore.Logic.CorrectionCriterion (AdmitsCriterion)

/-- Given the sets of switchers in the subject's own comparisons,
check whether every common member equals the fixed giver. This tests
the data without assuming direction or the subject's apprehension. -/
theorem ownSwitchers {B P R : Type} {q : EfficiencyProfile B P R}
    {pa : B → Prop} {tot : B → B → R → Prop} {trial : B → Set B → Prop}
    {plan : Plan B} (protocol : Protocol q pa trial plan)
    (iso : Isolation q pa tot plan) {x g : B} (hx : q.InAct x q.esse)
    (hp : pa x) (hg : g ∈ givers q tot x) :
    AdmitsCriterion (fun a i => changes (plan x a i)) (· = g) := by
  refine ⟨fun sets => ∀ b, (∀ i, b ∈ sets i) → b = g, ?_⟩
  intro a
  exact ⟨fun h => h a (fun i => (protocol x hx hp a i).2.2),
    fun e => by subst a; exact iso x hx hp g hg⟩

/-- In the repeated case just one extra fact suffices. Source and
supporter get both responses. Of those two, only supporter repeats
the same set. -/
theorem repeatedWithComparison :
    let same (a : Role) := changes (probes true .producer a false) =
      changes (probes true .producer a true)
    ¬ AdmitsCriterion (data true) (· = .source) ∧
    AdmitsCriterion (fun a => (data true a, same a)) (· = .source) ∧
    AdmitsCriterion (fun a i => changes (probes true .producer a i)) (· = .source) := by
  intro same
  obtain ⟨_, edge, _, _, _, _, _, _, plans, _, _, no, _⟩ := tests
  refine ⟨no, ⟨fun obs => (∀ i, obs.1.2 i) ∧ ¬ obs.2, ?_⟩,
    ownSwitchers (plans true).1 (plans true).2.1 trivial rfl edge⟩
  intro a
  constructor
  · rintro ⟨both, different⟩
    have yes := both false
    cases a
    · rfl
    · exact (different rfl).elim
    · simp [data, answer, response, probes, TruthCore.Causality.EndSetting.Control.policy] at yes
    · simp [data, answer, response, probes, TruthCore.Causality.EndSetting.Control.policy] at yes
  · intro eq
    subst a
    constructor
    · intro i
      exact ((plans true).2.2.2.2 i).2
    · intro e
      have h : TransferRole.supporter ∈ changes first := by simp [changes, first]
      change changes first = changes second at e
      rw [e] at h
      simp [changes, second] at h

end TruthCore.Results.Causality.SelfLocation
