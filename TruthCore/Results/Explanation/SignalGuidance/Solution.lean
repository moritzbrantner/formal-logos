module

public import TruthCore.Explanation.SignalGuidance
public import TruthCore.Results.Explanation.SignalReason.Solution
public import TruthCore.Results.Logic.CorrectionCriterion.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.SignalGuidance

open TruthCore.Alternatives.ChineseRoom
open TruthCore.Explanation.SignalReason
open TruthCore.Explanation.SignalGuidance
open TruthCore.Results.Explanation.SignalReason (response)

private theorem comparisonAt (c p b : Bool) :
    compareAt true c (priority p) b (!b) ↔ b = c.xor p := by
  cases c <;> cases p <;> cases b <;>
    first
    | exact ⟨fun _ => rfl, fun _ => ⟨trivial, Bool.noConfusion⟩⟩
    | exact ⟨fun h => Bool.noConfusion h.1, Bool.noConfusion⟩

private theorem meets {A : Type} (setting : List A → Setting) (recommend : List A → Bool)
    (all : Function.Surjective setting)
    (right : ∀ w, recommend w = (setting w).1.xor (setting w).2) :
    Test setting recommend := by
  constructor
  · intro w b
    rw [(response true).2.1, right]
    exact comparisonAt _ _ _
  intro Present
  constructor
  · rintro ⟨w, x, y, _, hx | hy⟩
    · exact ⟨w, x, hx⟩
    · exact ⟨w, y, hy⟩
  rintro ⟨w, b, hb⟩
  obtain ⟨v, hv⟩ := all ((setting w).1, !(setting w).2)
  have different : recommend v ≠ recommend w := by
    rw [right v, right w, hv]
    cases (setting w).1 <;> cases (setting w).2 <;> decide
  refine ⟨w, recommend w, !(recommend w), ?_, ?_⟩
  · refine ⟨(comparisonAt _ _ _).mpr (right w), ⟨rfl, ?_⟩, v, ?_, ?_, ?_⟩
    · cases recommend w <;> decide
    · simpa only using congrArg Prod.fst hv
    · exact fun h => different ((right v).trans ((comparisonAt _ _ _).mp h).symm)
    · exact fun h => different h.1.symm
  · have eq : b = recommend w ∨ b = !(recommend w) := by
      cases b <;> cases recommend w <;> decide
    rcases eq with rfl | rfl
    · exact Or.inl hb
    · exact Or.inr hb

private theorem pulseFits (w : List Bool) :
    pulse.eval w = (toggles w).1.xor (toggles w).2 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    unfold toggles at *
    rw [DFA.eval_append_singleton, DFA.eval_append_singleton, ih]
    generalize Models.wholeManProgram.dfa.eval w = q
    change Bool × Bool at q
    obtain ⟨c, p⟩ := q
    cases c <;> cases p <;> cases a <;> rfl

private theorem readBack (P : Program Order) (h : SameBehaviour P reference) (w : List Order) :
    probes P (P.dfa.eval w) = ((register.eval w).1 = true, (register.eval w).2 = true) := by
  have next (a : Order) : P.dfa.step (P.dfa.eval w) a ∈ P.dfa.accept ↔
      register.step (register.eval w) a ∈ register.accept := by
    rw [← DFA.eval_append_singleton, ← DFA.eval_append_singleton, ← DFA.mem_accepts,
      ← DFA.mem_accepts]
    exact Set.ext_iff.mp h _
  apply Prod.ext
  · apply propext
    refine (next (.inr false)).trans ?_
    change (register.eval w).1 ≠ false ↔ (register.eval w).1 = true
    cases (register.eval w).1 <;> decide
  · apply propext
    refine (next (.inl false)).trans ?_
    change false ≠ (register.eval w).2 ↔ (register.eval w).2 = true
    cases (register.eval w).2 <;> decide

theorem comparison : Comparison := by
  refine ⟨meets _ _ ?_ pulseFits, ?_, meets _ _ (fun q => ⟨load q, rfl⟩) (fun _ => rfl), ?_⟩
  · rintro ⟨(_ | _), (_ | _)⟩
    · exact ⟨[], rfl⟩
    · exact ⟨[false], rfl⟩
    · exact ⟨[true], rfl⟩
    · exact ⟨[true, false], rfl⟩
  · intro h
    have same := (TruthCore.Results.Logic.CorrectionCriterion.characterization.1
      _ _ _ _).mp h
    exact Bool.noConfusion (show false = true from (same [true, false] [] rfl).mp rfl)
  intro P h
  refine ⟨readBack P h, ?_⟩
  intro q r e
  have eq := congrArg (probes P) e
  rw [readBack P h, readBack P h] at eq
  change (q.1 = true, q.2 = true) = (r.1 = true, r.2 = true) at eq
  simpa [Prod.ext_iff] using eq

end TruthCore.Results.Explanation.SignalGuidance
