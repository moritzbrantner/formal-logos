module

public import TruthCore.Explanation.EpisodeCorrection
public import TruthCore.Results.Explanation.RecipientReports.Solution
public import TruthCore.Results.Logic.CorrectionCriterion.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.EpisodeCorrection

open TruthCore.Explanation.EpisodeCorrection

private theorem agrees {n : Nat} {e : Evidence n} {x : Fin n → Bool}
    (fit : Fits e x) {b : Bool} (h : assess e = some b) : distinct x = b := by
  unfold assess at h
  split_ifs at h with gap full
  · obtain ⟨i, hi⟩ := gap
    cases h
    exact decide_eq_true ⟨i, fit i false hi⟩
  · cases h
    exact decide_eq_false (fun ⟨i, hi⟩ => Bool.noConfusion (hi.symm.trans (fit i true (full i))))

theorem evidenceTest : EvidenceTest := by
  intro n e
  let fill (b : Bool) (i : Fin n) := (e i).getD b
  have fit (b : Bool) : Fits e (fill b) := by
    intro i a h
    simp [fill, h]
  have undecided : assess e = none ↔ ∃ x y, Fits e x ∧ Fits e y ∧ distinct x ≠ distinct y := by
    constructor
    · intro h
      unfold assess at h
      split_ifs at h with gap full
      obtain ⟨i, hi⟩ := not_forall.mp full
      have empty : e i = none := by
        cases he : e i with
        | none => rfl
        | some b => cases b <;> first | exact (gap ⟨i, he⟩).elim | exact (hi he).elim
      have cont : distinct (fill true) = false := by
        apply decide_eq_false
        rintro ⟨j, hj⟩
        exact gap ⟨j, by cases he : e j <;> simp_all [fill]⟩
      have stop : distinct (fill false) = true :=
        decide_eq_true ⟨i, by simp [fill, empty]⟩
      exact ⟨_, _, fit true, fit false, by rw [cont, stop]; decide⟩
    · rintro ⟨x, y, hx, hy, different⟩
      cases h : assess e with
      | none => rfl
      | some b => exact (different ((agrees hx h).trans (agrees hy h).symm)).elim
  refine ⟨fun b => ⟨fun h x hx => agrees hx h, ?_⟩, undecided⟩
  intro all
  cases h : assess e with
  | none =>
    obtain ⟨x, y, hx, hy, different⟩ := undecided.mp h
    exact (different ((all x hx).trans (all y hy).symm)).elim
  | some a => exact congrArg some ((agrees (fit true) h).symm.trans (all _ (fit true)))

theorem withdrawal : Withdrawal := by
  intro n e i start
  have full : ∀ j, overlay e i j = some true := by
    unfold assess at start
    split_ifs at start <;> first | contradiction | assumption
  have other (j : Fin n) (h : j ≠ i) : e j = some true := by
    simpa [overlay, h] using full j
  have restored : assess e = (e i).map Bool.not := by
    have gap : (∃ j, e j = some false) ↔ e i = some false := by
      refine ⟨?_, fun h => ⟨i, h⟩⟩
      rintro ⟨j, hj⟩
      by_cases eq : j = i
      · exact eq ▸ hj
      · rw [other j eq] at hj
        contradiction
    have pain : (∀ j, e j = some true) ↔ e i = some true :=
      ⟨fun h => h i, fun h j => if eq : j = i then eq.symm ▸ h else other j eq⟩
    simp only [assess, gap, pain]
    cases e i with
    | none => rfl
    | some b => cases b <;> rfl
  refine ⟨restored, ?_⟩
  intro x endorses before after
  simp only [Revises, TruthCore.Logic.CognitiveReplacement.SameMatterRevision,
    TruthCore.Logic.CognitiveReplacement.ReplacementConditions, before, after, start, restored]
  cases e i with
  | none => simp
  | some b => cases b <;> simp

theorem decisionTest : DecisionTest := by
  have sampleChoice (n : Nat) (e : Evidence n) : signal e = assess e := by
    unfold signal
    cases assess e with
    | none => rfl
    | some b => cases b <;> decide
  refine ⟨sampleChoice, ?_, ?_⟩
  · intro n i
    constructor
    · intro x
      rw [sampleChoice]
      apply ((evidenceTest n _).1 _).mpr
      intro y hy
      have eq : y = x := funext fun j => hy j (x j) rfl
      rw [eq]
    · intro criterion
      let x : Fin n → Bool := fun _ => true
      let y := Function.update x i false
      have same : overlay (some ∘ x) i = overlay (some ∘ y) i := by
        funext j
        by_cases h : j = i <;> simp [overlay, y, h]
      have inv := (TruthCore.Results.Logic.CorrectionCriterion.characterization.1
        _ _ _ _).mp criterion x y same
      have stop : distinct y = true := decide_eq_true ⟨i, by simp [y]⟩
      simpa [distinct, x] using inv.mpr stop
  intro b c
  rw [RecipientReports.identityTest.1]
  constructor
  · intro h
    have pair := h.1 0 1
    cases b <;> cases c <;> simp_all [number]
  · rintro rfl
    exact ⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

end TruthCore.Results.Explanation.EpisodeCorrection
