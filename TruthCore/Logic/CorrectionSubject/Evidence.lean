module

public import TruthCore.Logic.CorrectionSubject
public import Mathlib.Data.Set.Finite.List

/-! Analyst test for #143. Attribution deferred. Two checks on treating a
correction task as evidence about the source's whole program. -/

@[expose] public section
namespace TruthCore.Logic.CorrectionSubject.Evidence
open TruthCore.Alternatives.ChineseRoom

/-- Bounds on the inputs needed to reach and distinguish states. -/
def Bounds {α : Type} (P : Program α) (d k : Nat) : Prop :=
  (∀ s, ∃ w, List.length w ≤ d ∧ P.dfa.eval w = s) ∧
  ∀ s t, (∀ v, List.length v ≤ k → (v ∈ P.dfa.acceptsFrom s ↔ v ∈ P.dfa.acceptsFrom t)) →
    s = t

def Matches {α : Type} (P Q : Program α) (n : Nat) : Prop :=
  ∀ w, List.length w ≤ n → (w ∈ P.dfa.accepts ↔ w ∈ Q.dfa.accepts)

def Boundary : Prop :=
  Bounds procedure 2 1 ∧
  (∀ (α : Type) (P Q : Program α) (d k : Nat),
    Bounds P d k → Bounds Q d k → Matches P Q (d + 1 + k) → SameProgram P Q) ∧
  ∀ n, ∃ Q : Program (Option Bool), Finite Q.State ∧ Reduced Q ∧ Matches procedure Q n ∧
    ¬ SameBehaviour procedure Q ∧ ¬ SameProgram procedure Q

end TruthCore.Logic.CorrectionSubject.Evidence
