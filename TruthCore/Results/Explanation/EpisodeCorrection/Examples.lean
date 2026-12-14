module

public import TruthCore.Results.Explanation.EpisodeCorrection.Solution

/-! Three-slot instances of the withdrawal test. Analyst examples,
attribution deferred. The endorsement assignments are stipulated. -/

@[expose] public section

namespace TruthCore.Results.Explanation.EpisodeCorrection.Examples

open TruthCore.Explanation.EpisodeCorrection

def readings (middle : Option Bool) : Evidence 3 :=
  fun i => if i = 1 then middle else some true

def earlier := overlay (readings (some false)) 1

/-- All three older records support the same visible display under the
extra report. Withdrawing it can reverse the signal, preserve it or leave
the choice unsettled. -/
theorem table :
    (∀ m, overlay (readings m) 1 = earlier) ∧
    signal earlier = some false ∧
    signal (readings (some false)) = some true ∧
    signal (readings (some true)) = some false ∧
    signal (readings none) = none := by
  refine ⟨?_, by decide⟩
  intro m
  funext i
  by_cases h : i = 1 <;> simp [earlier, overlay, readings, h]

/-- Endorse just the determinate answers at the two times. -/
def follows (b t : Bool) : Prop :=
  assess (if t then readings (some false) else earlier) = some b

/-- The identical recommendations with an older report of relief support
different readings of the change. Check the facts and the endorsements
independently. The first actual trace has relief in the middle slot, the
second only in the last slot. In the last case the old belief persists. -/
theorem contrast :
    Revises (fun i : Fin 3 => decide (i ≠ 1)) follows ∧
    Revises (fun i : Fin 3 => decide (i ≠ 2)) follows ∧
    ¬ Revises (fun _ : Fin 3 => true) follows ∧
    ¬ Revises (fun i : Fin 3 => decide (i ≠ 1)) (fun b _ => b = false) := by
  have applyTest (x : Fin 3 → Bool) := (withdrawal 3 (readings (some false)) 1
    (by decide)).2 x follows (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  rw [applyTest, applyTest, applyTest]
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro h
  exact h.2.2.2.2.2.2.1 rfl

end TruthCore.Results.Explanation.EpisodeCorrection.Examples
