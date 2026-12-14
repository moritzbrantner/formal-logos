module

public import TruthCore.Results.Causality.MatchedExercise.Solution
public import TruthCore.Results.Logic.AncestryTransfer.Solution
public import TruthCore.Results.Causality.ReceiptAllocation.Solution

/-! Worked applications of the existing price and three-way tests to
input 3 itself. Attribution deferred. No new likelihood estimates. -/
@[expose] public section
namespace TruthCore.Results.Causality.MatchedExercise

open MeasureTheory Set
open TruthCore.Causality.MatchedExercise.Test (live law)
open TruthCore.Causality.MatchedExercise.Test.Row
open TruthCore.Causality.RetainedGround.Model.Role
open TruthCore.Logic.AncestryTransfer hiding trial
open TruthCore.Logic.ContrastiveWorldview (Comparison posteriorW)
open TruthCore.Logic.EpistemicAccuracy (error)
open TruthCore.Logic.InvestigatorAssent (ForBelief)
open TruthCore.Results.Logic.InvestigatorAssent (scopeTest)
open TruthCore.Results.Logic.AncestryTransfer (threeWay)

/-- With the relay settled and both attribution policies admitted,
each assignment fits one policy. On their shared carrier, any positive
weights permit a price strictly favoring suspension on input 3. -/
theorem bothPolicies (μ : Measure Bool) [IsProbabilityMeasure μ]
    (weight : ∀ b, 0 < μ.real {b}) :
    (live relay true ∪ live relay false = univ) ∧
    ∀ k : ℝ, 0 < k → k < min (μ.real {true}) (μ.real {false}) →
      k < error (μ.real {b | law b}) 1 ∧ k < error (μ.real {b | law b}) 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, im, med⟩ := controls.1 relay
  constructor
  · rw [im, med]
    ext b
    cases b <;> simp
  · have eq : {b | law b} = TruthCore.Logic.InvestigatorAssent.Control.question := by
      change TruthCore.Logic.InvestigatorAssent.Control.events 3 = _
      simp [TruthCore.Results.Logic.InvestigatorAssent.tests.2.1]
    rw [eq]
    exact (scopeTest μ weight).2

/-- In these stipulated assignments the question about God
and input 3 have the same extension. The ancestry exception also
denies the cause link to the first intermediary. -/
theorem atInput : A 3 = C ∧
    (∀ b, some b ∈ A 3 ↔ b ∈ live relay true) ∧
    ∀ (c : Comparison) (t k : ℝ), c.likelihoodV ≤ c.likelihoodW →
      0 < t → t < 1 → 0 < k → k ≤ 1/2 →
      let q : ℝ := posteriorW c
      let μ := weights q t
      let f := subject μ k
      (ForBelief f () () id (A 3) ↔ 1 - k < q * t) ∧
      (ForBelief f () () id (A 3)ᶜ ↔ q * t < k) ∧
      ((k < error (μ.real (A 3)) 1 ∧ k < error (μ.real (A 3)) 0) ↔
        k < q * t ∧ q * t < 1 - k) := by
  obtain ⟨_, question, _, _, inputs, rates⟩ := threeWay
  have eq : A 3 = C := by
    rw [question]
    ext row
    cases row with
    | some b => simp [inputs b 3]
    | none =>
      have missed : none ∉ A 3 := by
        intro h
        have bad := h source ⟨.inl rfl, fun _ high => high.2.1 rfl⟩ target
          (by decide) (.inl rfl)
        exact bad.2 rfl
      simp [missed]
  refine ⟨eq, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, med⟩ := controls.1 relay
    intro b
    rw [eq, question, med]
    simp
  · intro c t k h ht cap hk cheap
    rw [eq]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, answers⟩ := rates c t k h ht cap hk cheap
    exact answers

namespace Load

open TruthCore.Causality.ExerciseContribution (Step ThroughAt)
open TruthCore.Causality.ReceiptAllocation (Window Allocation exercise)
open TruthCore.Causality.MatchedExercise.Test (trial Event)
open TruthCore.Explanation.InquiryPresence (AssentRequired Permitted)

abbrev through (r : TruthCore.Causality.MatchedExercise.Test.Row) :=
  ThroughAt (trial r) .stroke .result source (middle false) recipient

/-- The gate is open and the stroke fails on removing the drive.
Match the positive consumption of each inlet to the corresponding
productive input of this very stroke. No inference from mere receipt. -/
def readings (w : Window) : Set TruthCore.Causality.MatchedExercise.Test.Row :=
  {r | ¬ (trial r).occurs (false, true) .stroke ∧ ∃ a, w.fits a ∧
    (Step (exercise w a) .receipt .work ↔ Step (trial r) .drive .stroke) ∧
    (Step (exercise w a) .pool .work ↔ Step (trial r) .power .stroke)}

/-- Account for the selected stroke at the useful-output boundary.
All diverted units, including losses, are routed to the other outlet.
The balance and nonempty calibration concern this very window. -/
theorem preference (opening receipt other output stored loss : Nat)
    (balance : opening + receipt + other = output + (stored + loss))
    (shortfall : opening + other < output)
    (populated : (readings ⟨opening, receipt, other, output, stored + loss⟩).Nonempty) :
    AssentRequired (readings ⟨opening, receipt, other, output, stored + loss⟩) through := by
  let w : Window := ⟨opening, receipt, other, output, stored + loss⟩
  apply (TruthCore.Results.Explanation.InquiryPresence.inquiry.1 _ _ _ populated).mpr
  rintro r ⟨_, a, fit, input, _⟩
  have step := input.mp (((ReceiptAllocation.sharpRange w balance).2.mpr shortfall) a fit)
  have last : Step (trial r) .stroke .result := (controls.1 r).2.2.2.1
  exact ⟨rfl, rfl, ⟨.drive, rfl, .single step⟩, last⟩

private theorem named (r : TruthCore.Causality.MatchedExercise.Test.Row) :
    Step (trial r) .drive .stroke ↔ r = relay := by
  constructor
  · rintro ⟨_, _, g, _, h, input⟩
    cases g
    · exact input.resolve_left (by decide) |>.1
    · cases h
  · rintro rfl
    exact ⟨rfl, ⟨rfl, .inr rfl⟩, false, ⟨trivial, trivial⟩, rfl, .inr ⟨rfl, rfl⟩⟩

private theorem localInput (r : TruthCore.Causality.MatchedExercise.Test.Row) :
    Step (trial r) .power .stroke :=
  ⟨trivial, ⟨rfl, .inr rfl⟩, false, ⟨trivial, trivial⟩, rfl, .inl rfl⟩

private theorem counted {w : Window} {a : Allocation} {e : TruthCore.Causality.ReceiptAllocation.Event}
    (input : (exercise w a).occurs () e) (out : 0 < w.work)
    (used : e ∈ (exercise w a).groups.contributors ()) :
    Step (exercise w a) e .work :=
  ⟨input, out, (), ⟨out, out⟩, rfl, used⟩

/-- Identical inlets and one unit lost. At low load one more unit
remains in store. Even though output plus loss exceeds opening stock
in both windows, only the higher output forces a working contribution. -/
theorem twoLoads :
    let low : Window := ⟨2, 2, 0, 2, 1 + 1⟩
    let high : Window := ⟨2, 2, 0, 3, 0 + 1⟩
    low.balanced ∧ high.balanced ∧ relay ∈ readings low ∧ doubleLatch ∈ readings low ∧
    (∀ a, Permitted (readings low) through a) ∧
    relay ∈ readings high ∧ AssentRequired (readings high) through := by
  intro low high
  have pos := Nat.zero_lt_succ
  have both : relay ∈ readings low := by
    refine ⟨by simp [trial, TruthCore.Causality.MatchedExercise.Test.response],
      ⟨1, 1, 1, 1⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · exact iff_of_true (counted (pos _) (pos _) (pos _)) ((named _).mpr rfl)
    · exact iff_of_true (counted (pos _) (pos _) (pos _)) (localInput _)
  have stored : doubleLatch ∈ readings low := by
    refine ⟨by simp [trial, TruthCore.Causality.MatchedExercise.Test.response],
      ⟨0, 2, 2, 0⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · apply iff_of_false _ (fun h => by cases (named _).mp h)
      rintro ⟨_, _, _, _, _, bad⟩
      exact Nat.lt_irrefl 0 bad
    · exact iff_of_true (counted (pos _) (pos _) (pos _)) (localInput _)
  have used : relay ∈ readings high := by
    refine ⟨by simp [trial, TruthCore.Causality.MatchedExercise.Test.response],
      ⟨1, 1, 2, 0⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · exact iff_of_true (counted (pos _) (pos _) (pos _)) ((named _).mpr rfl)
    · exact iff_of_true (counted (pos _) (pos _) (pos _)) (localInput _)
  have hit (r) : through r ↔ r = relay := (controls.1 r).2.2.2.2.2.2.2.2.1
  exact ⟨rfl, rfl, both, stored,
    TruthCore.Results.Explanation.InquiryPresence.inquiry.2.1 _ _ _
      ⟨relay, both, (hit _).mpr rfl⟩ ⟨doubleLatch, stored, fun h => by cases (hit _).mp h⟩,
    used, preference 2 2 0 3 0 1 rfl (by decide) ⟨relay, used⟩⟩

end Load
end TruthCore.Results.Causality.MatchedExercise
