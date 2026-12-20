module

public import TruthCore.Explanation.SignalReason
public import TruthCore.Causality.ImpersonalFoundationJoint
public import TruthCore.Alternatives.ChineseRoomModels
public import TruthCore.Logic.CorrectionCriterion

/-!
# What must be retained to revise the recommendation? (#2145, X1)

Analyst tests on finite instruction strings. Attribution deferred.
Each program recommends a signal. Acceptance encodes recommendation 1.
No signal production, bearer or apprehension is assumed. The value
interpretation of the comparison is open. See docs/notes/signal-reason.md.
-/

@[expose] public section

namespace TruthCore.Explanation.SignalGuidance

open TruthCore.Alternatives.ChineseRoom
open TruthCore.Causality.GoodFavouring
open TruthCore.Causality.ImpersonalFoundationJoint (GoodGeneral)
open TruthCore.Explanation.SignalReason
open TruthCore.Logic.CorrectionCriterion (AdmitsCriterion)

/-- First coordinate is the code. Second is false for the extra preference
for inclusion and true for its reverse. The original tie stays fixed. -/
abbrev Setting := Bool × Bool

def priority (reverse : Bool) : Rank := if reverse then flip inclusion else inclusion

/-- At every transcript the recommendation exactly fits the extra comparison
on the coded rule. Holding the code fixes which signal includes the companion.
Present concerns the two candidate signals, distinct from the instructions. -/
def Test {A : Type} (setting : List A → Setting) (recommend : List A → Bool) : Prop :=
  (∀ w b, favoured true (priority (setting w).2) ((setting w).1, b) ↔ b = recommend w) ∧
  ∀ Present, GoodGeneral
    (fun w => compareAt true (setting w).1 (priority (setting w).2))
    (fun w => (setting w).1) Present (fun w => outcomeFavour (recommend w)) ↔
      ∃ w b, ¬ Present w b

/-- True toggles the code, false toggles the preference. Only the transition
table and start state of this earlier example are used. -/
def toggles (w : List Bool) : Setting := Models.wholeManProgram.dfa.eval w

/-- A single bit flips on receipt of either instruction, ignoring which. -/
def pulse : DFA Bool Bool := Models.rulebookProgram.dfa.comap (fun _ => true)

/-- In contrast, the new value of one coordinate is specified absolutely.
The other coordinate is left alone. -/
abbrev Order := Bool ⊕ Bool

def register : DFA Order Setting where
  start := (false, false)
  step q
    | .inl c => (c, q.2)
    | .inr p => (q.1, p)
  accept := {q | q.1 ≠ q.2}

def reference : Program Order := ⟨Setting, register⟩

/-- Two possible continuations at the same state. Reset the preference to
inclusion to read the code, or reset the code to zero to read the preference.
A logical test of acceptance, with no decidability condition on the program. -/
def probes (P : Program Order) (q : P.State) : Prop × Prop :=
  (P.dfa.step q (.inr false) ∈ P.dfa.accept, P.dfa.step q (.inl false) ∈ P.dfa.accept)

def load (q : Setting) : List Order := [.inl q.1, .inr q.2]

/-- Test both instructions over arbitrary finite strings. In the second
test reading the two coordinates is forced on reachable states for any
program with the same behaviour. No claim about its internal layout. -/
def Comparison : Prop :=
  Test toggles pulse.eval ∧
  ¬ AdmitsCriterion pulse.eval (fun w => (toggles w).2 = true) ∧
  Test register.eval (fun w => (register.eval w).1.xor (register.eval w).2) ∧
  ∀ P : Program Order, SameBehaviour P reference →
    (∀ w, probes P (P.dfa.eval w) =
      ((register.eval w).1 = true, (register.eval w).2 = true)) ∧
    Function.Injective (fun q => P.dfa.eval (load q))

end TruthCore.Explanation.SignalGuidance
