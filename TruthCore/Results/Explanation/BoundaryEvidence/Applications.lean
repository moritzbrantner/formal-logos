module

public import TruthCore.Explanation.BoundaryEvidence
public import TruthCore.Results.Causality.ContractiveBorrowedPower.Solution
public import TruthCore.Results.Causality.QuantitativeTransferPaths.Solution
public import TruthCore.Results.Causality.LocalObservationSelectsSolution.Solution
public import TruthCore.Results.Causality.FiniteGroundingLimitNotClosed.Solution
public import TruthCore.Results.Explanation.ContributionDescent.Solution

/-! Worked observation comparison for docs/notes/boundary-evidence.md.
The real amounts, binary activity and reason graph are different readings
of the successor pattern. No conversion to integer units is assumed. -/

@[expose] public section

namespace TruthCore.Results.Explanation.BoundaryEvidence

open Filter TruthCore.Causality TruthCore.Causality.QuantitativeTransferPaths
open TruthCore.Explanation.BoundaryEvidence.Model

/-- Even observing precise outputs at arbitrary finitely many positions
and a strict loss at each of them leaves a distant input compatible with
the source-free data. The truncated assignment is required to satisfy
the same balance except at the indicated input. -/
theorem finiteReadings (seen : Finset ℕ) (active : ℕ → Prop)
    (rule : LocalTransmission active) (on : active 0) :
    ¬ verdict .boundary ∧
    ¬ FinitelyGroundedPower SuccessorBorrowingLink (fun _ => False) 0 ∧
    (∀ n, chainP n = chainQ n * chainP (n+1) ∧
      0 < chainP n ∧ chainP n ≤ 1 ∧ 0 < chainQ n ∧ chainQ n < 1) ∧
    ∀ᶠ d : ℕ in atTop, ∃ P : ℕ → ℝ,
      P d = chainP d ∧ (∀ n, d < n → P n = 0) ∧
      (∀ n, n ≠ d → P n = chainQ n * P (n+1)) ∧
      ∀ n ∈ seen, n < d ∧ P n = chainP n ∧
        (active n ↔ FinitelyGroundedPower SuccessorBorrowingLink (IntrinsicSourceAt d) n) := by
  have readings := TruthCore.Results.Causality.ContractiveBorrowedPower.controls.2.1
  have eqn (n : ℕ) : chainP n = chainQ n * chainP (n+1) :=
    (congrFun TruthCore.Results.Causality.QuantitativeTransferPaths.nonuniformFixed.1 n).symm
  have allOn := (TruthCore.Results.Causality.LocalObservationSelectsSolution.localObservationSelectsSolution
    active rule).1 on
  obtain ⟨stable, _, _, _, no⟩ :=
    TruthCore.Results.Causality.FiniteGroundingLimitNotClosed.finiteGroundingLimitNotClosed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, noDet, _⟩ := ContributionDescent.checks
  refine ⟨noDet, no, ?_, ?_⟩
  · intro n
    obtain ⟨hp, hb, hq, hl, _⟩ := readings n
    exact ⟨eqn n, hp, hb, hq, hl⟩
  · have beyond : ∀ᶠ d : ℕ in atTop, ∀ n ∈ seen, n < d ∧
        FinitelyGroundedPower SuccessorBorrowingLink (IntrinsicSourceAt d) n := by
      apply (eventually_all_finset seen).mpr
      intro n _
      obtain ⟨cut, hcut⟩ := stable n
      exact (eventually_gt_atTop n).and (eventually_atTop.2 ⟨cut, hcut⟩)
    filter_upwards [beyond] with d hd
    refine ⟨fun n => if n ≤ d then chainP n else 0, ite_eq_left le_rfl,
      fun n hn => ite_eq_right hn.not_ge, ?_, ?_⟩
    · intro n hn
      dsimp only
      rcases lt_or_gt_of_ne hn with h | h
      · rw [ite_eq_left h.le, ite_eq_left (show n+1 ≤ d from h)]
        exact eqn n
      · rw [ite_eq_right h.not_ge, ite_eq_right (Nat.lt_succ_of_lt h).not_ge, mul_zero]
    · intro n hn
      obtain ⟨below, cert⟩ := hd n hn
      exact ⟨below, ite_eq_left below.le, fun _ => cert, fun _ => allOn n⟩

end TruthCore.Results.Explanation.BoundaryEvidence
