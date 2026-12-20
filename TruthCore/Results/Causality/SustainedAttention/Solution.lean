module

public import TruthCore.Causality.SustainedAttention

@[expose] public section
namespace TruthCore.Results.Causality.SustainedAttention
open TruthCore.Causality.AppraisalInclination
open TruthCore.Causality.SustainedAttention
open TruthCore.Logic.ParetoDominance

theorem preference {A S K I X R B F : Type}
    {God : B → Prop} {primary : B → F} {D : B → F → Comparison S R}
    {E : B → F → Exercise A S K I X}
    (hf : ResponseFits God primary D E) (hl : OtherLoss God primary E) :
    OwnDifference God primary D := by
  intro g hg
  let e := E g (primary g)
  obtain ⟨_, i, hi, best⟩ := hf g hg
  obtain ⟨a, ha, gain⟩ := hl g hg i hi
  refine ⟨e.attitude a, e.attitude e.actual, Nat.lt_of_not_ge fun h => ?_⟩
  exact best a ha ⟨⟨gain.1, h⟩, fun back => gain.2 back.1⟩

theorem limits : Limits := by
  intro A S K I X R e d avail
  have fixed {P : Type} [Preorder P] (r : A → P)
      (det : Function.FactorsThrough r e.outcome) (fit : Fits e r) : ¬ Loss e := by
    intro loss
    obtain ⟨_, i, hi, best⟩ := fit
    obtain ⟨a, ha, gain⟩ := loss i hi
    exact best a ha ⟨⟨gain.1, le_of_eq (det ha.2.symm)⟩, fun back => gain.2 back.1⟩
  refine ⟨⟨fixed _ (by intro a b _; rfl), ?_⟩, @fixed, ?_, ?_⟩
  · intro noLoss
    unfold Loss at noLoss
    push Not at noLoss
    obtain ⟨i, hi, good⟩ := noLoss
    refine ⟨avail, i, hi, fun a ha bad => good a ha ?_⟩
    exact ⟨bad.1.1, fun back => bad.2 ⟨back, Nat.le_refl 0⟩⟩
  · rintro ⟨i, hi⟩ only loss
    obtain ⟨a, ha, gain⟩ := loss i hi
    rw [only a ha] at gain
    exact gain.2 gain.1
  · rintro ⟨a, ha, better⟩ i hi
    exact ⟨a, ha, better i hi⟩

open TruthCore.Causality.AppraisalInclination.Control (assessment)
open TruthCore.Causality.SustainedAttention.Example (trial idle)

theorem tests : TruthCore.Causality.SustainedAttention.Example.Tests := by
  obtain ⟨_, _, _, _, _, _, _, common, _, _, _⟩ := AppraisalInclination.tests
  have hm : Matched assessment := (common.2.2.1 true rfl rfl).2.2.2
  have hi := (AppraisalInclination.boundary _ hm).2.2
  have loss : Loss trial := by
    intro i _
    cases i
    · exact ⟨2, ⟨trivial, rfl⟩, fun x => by rw [Subsingleton.elim x 0]; exact Nat.zero_le _,
        fun back => Nat.not_succ_le_zero 0 (back 0)⟩
    · exact ⟨1, ⟨trivial, rfl⟩, fun x => by rw [Subsingleton.elim x 0]; exact Nat.zero_le _,
        fun back => Nat.not_succ_le_zero 0 (back 0)⟩
  have lim := limits trial assessment trivial
  have fits {P : Type} [Preorder P] (r : Bool × Bool → P)
      (differ : ¬ r (true, false) ≤ r (false, true)) : Fits trial (r ∘ trial.attitude) := by
    refine ⟨trivial, true, trivial, fun a _ bad => ?_⟩
    by_cases h : a = 0
    · subst a
      exact bad.2 bad.1
    · apply differ
      simpa [trial, h] using bad.1.2
  have direct : Fits trial (idle.meets ∘ trial.attitude) :=
    fits idle.meets (fun h => Bool.noConfusion (h (show true ∈ idle.meets (true, false) from rfl)))
  refine ⟨hm, common.2.2.2.1 true rfl, hi.1, hi.2.1, hi.2.2.2, loss,
    ?_, fits assessment.pull (Nat.not_succ_le_zero 0), fun h => lim.1.mp h loss,
    direct, fun det => lim.2.1 _ det direct loss, ?_⟩
  · rintro ⟨a, ha, better⟩
    exact assessmentControls.2.2.2.1 ⟨a, ha.1, better⟩
  · have one := limits { trial with available := {0} } assessment rfl
    exact one.1.mpr (one.2.2.1 ⟨true, trivial⟩ (fun _ h => h.1))

end TruthCore.Results.Causality.SustainedAttention
