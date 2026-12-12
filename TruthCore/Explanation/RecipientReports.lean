module

public import TruthCore.Explanation.SignalGuidance
public import TruthCore.Causality.AxiarchicGuidance
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.Finset.Card

/-!
# Is the recipient helped? (#2145, X1)

Analyst tests, attribution deferred. Code 0 always makes signal 0 include
the same recipient. A fixed presumption in favour of inclusion counts for
one unit. Each distinct reported benefit counts for two units in favour of
inclusion, each distinct reported harm for two against. These are stipulated
weights on reasons, with no welfare assigned to a nonexistent recipient.
See docs/notes/signal-reason.md for the open interpretation.
-/

@[expose] public section

namespace TruthCore.Explanation.RecipientReports

open TruthCore.Alternatives.ChineseRoom
open TruthCore.Causality.AxiarchicFoundation
open TruthCore.Causality.AxiarchicGuidance
open TruthCore.Causality.GoodFavouring
open TruthCore.Causality.ImpersonalFoundationJoint (GoodGeneral)
open TruthCore.Explanation.SignalGuidance (priority)
open TruthCore.Explanation.SignalReason (favoured)

/-- Numbers identify episodes within each kind. An identical report can
recur arbitrarily often, always for the same episode. -/
abbrev Report := Nat ⊕ Nat
abbrev History := List Report
abbrev Record := Finset Nat × Finset Nat

/-- Acceptance recommends omission. Only the sets of episodes matter. -/
def collect : DFA Report Record where
  start := (∅, ∅)
  step q
    | .inl i => (insert i q.1, q.2)
    | .inr i => (q.1, insert i q.2)
  accept := {q | q.1.card < q.2.card}

def procedure : Program Report := ⟨Record, collect⟩

def weights (w : History) (respect signal : Bool) : Nat :=
  match respect, signal with
  | false, false => 1 + 2 * (collect.eval w).1.card
  | true, true => 2 * (collect.eval w).2.card
  | _, _ => 0

def better (w : History) (x y : Bool) : Prop :=
  weights w false y + weights w true y < weights w false x + weights w true x

def preferOmission (w : History) := decide ((collect.eval w).1.card < (collect.eval w).2.card)
def recommend (w : History) := outcomeFavour (preferOmission w)

def initial : History := [.inl 0, .inr 0]

/-- At fixed code and presumption, increasing the reason against inclusion
can reverse the recommendation. Treat the two candidate signals as absent
from the reports. Test realization by items for a stipulated bearer. -/
def Assessment : Prop :=
  Tracks recommend better ∧
  (∀ w b, favoured true (priority (preferOmission w)) (false, b) ↔ b = preferOmission w) ∧
  GuidedByOutweighed weights better (fun _ => ()) recommend initial true false true ∧
  GoodGeneral better (fun _ => ()) (fun _ _ => False) recommend ∧
  FavouringRealizedOnItems (fun (_ : Unit) φ => φ = recommend) id
    (fun _ x => x) (fun _ φ s => φ s) ∧
  (∀ (C : Type) (item : Bool → C) (rel : History → C → C → Prop),
    (∀ w x y, recommend w x y ↔ InvImage (rel w) item x y) → item false ≠ item true) ∧
  (∀ w, ∃ u v, better (w ++ u) false true ∧ better (w ++ v) true false)

/-- Two transcripts allow exactly the same future recommendations iff
they report the same episodes. Every matching implementation must
distinguish different records, even with identical counts. -/
def Retention : Prop :=
  (∀ w v, collect.accepts.leftQuotient w = collect.accepts.leftQuotient v ↔
    collect.eval w = collect.eval v) ∧
  ∀ P : Program Report, SameBehaviour P procedure →
    (∀ w v, P.dfa.eval w = P.dfa.eval v → collect.eval w = collect.eval v) ∧
    Function.Injective (fun i : Nat => P.dfa.eval [.inr i])

/-- The numbers now denote descriptions. The two maps supply which
episode each description picks out, separately for benefits and harms. -/
def interpret (benefit harm : Nat → Nat) : Program Report :=
  ⟨Record, collect.comap (Sum.map benefit harm)⟩

/-- Which distinctions can be recovered when only recommendations are
observable? The fixed presumption breaks the symmetry between the two
kinds of report. The maps need not use the same names for episodes. -/
def IdentityTest : Prop :=
  (∀ b h c k, SameBehaviour (interpret b h) (interpret c k) ↔
    (∀ i j, h i = h j ↔ k i = k j) ∧
    ((∃ i j, h i ≠ h j) → ∀ i j, b i = b j ↔ c i = c j)) ∧
  SameBehaviour (interpret id (fun _ => 0)) (interpret (fun _ => 0) (fun _ => 0)) ∧
  ¬ SameBehaviour (interpret id id) (interpret (fun _ => 0) id)

end TruthCore.Explanation.RecipientReports
