module

public import TruthCore.Explanation.ExistenceAncestry

/-!
# Local descent among existence facts

Analyst formulations for #143, attribution deferred. See docs/notes/local-descent.md.
The paths use the supplied bare reasons. Their endpoints are existence facts,
but the intermediate facts need not be.
-/

@[expose] public section

namespace TruthCore.Explanation.LocalDescent

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.AbstractValueFoundation.Control (Fact prof bareE holdsOf)
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.ExistenceAncestry.Control (regress step chain links)
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)

/-- A positive length path of reasons between the designated existence facts.
The order concerns explanations at w, with no temporal ordering assumed. -/
def Earlier {W B F : Type} (A : Arena W B F) (w : W) (y x : B) : Prop :=
  Relation.TransGen (A.explains w) (A.exist y) (A.exist x)

/-- OPEN. If there are contingent existence facts at w, at least one of them
admits well-founded descent through existence facts, all of its earlier
existence facts being true there. This does not impose factivity on every
link, or restrict paths with no earlier existence fact. -/
def LocalDescentAt {W B F : Type} (A : Arena W B F) (w : W) : Prop :=
  SomeContingentExistenceAt A w →
    ∃ z, Contingent A w (A.exist z) ∧ Acc (Earlier A w) z ∧
      ∀ y, Earlier A w y z → A.holds w (A.exist y)

namespace Example

/-- Only 0 and 1 exist at both worlds, and 0 grounds 1 at false. -/
def mixed : Profile Bool Nat where
  ontic := { frame := ⟨fun _ _ => True⟩
             ExistsAt := fun v n => v = false ∨ n < 2
             Causes := fun _ _ _ => False }
  concrete := fun _ => True
  grounds := fun v y x => v = false ∧ y = 0 ∧ x = 1

def holds (v : Bool) : Nat ⊕ Nat → Prop
  | .inl n => mixed.ontic.ExistsAt v n
  | .inr _ => v = false

/-- At false, 0 → 1 → 2 among existence facts. From 3 on, each existence
fact has its successor's existence as a reason. The right summand supplies
a separate infinite chain of other reasons entering the existence of 2. -/
def reasons (w : Bool) (r f : Nat ⊕ Nat) : Prop :=
  w = false ∧ match r, f with
    | .inl y, .inl x => (x ≤ 2 ∧ x = y + 1) ∨ (3 ≤ x ∧ y = x + 1)
    | .inr n, .inl x => n = 0 ∧ x = 2
    | .inr n, .inr m => n = m + 1
    | .inl _, .inr _ => False

def arena := arenaOn mixed holds .inl reasons

/-- Combine the bare population with a direct existence reason from the
other world. This deliberately fails truth of the earlier fact. -/
def absent := prof bareE (fun _ => True)

def absentFacts := holdsOf bareE (fun _ => False)

def unsound := arenaOn absent absentFacts .ex (links false)

end Example

open Example in
/-- Strictness with a supported necessary individual. Omit accessibility
and then truth of earlier facts, holding the other route premises fixed. -/
def DescentControls : Prop :=
  (Coherent arena ∧ Factive arena ∧ Contingent arena false (.inl 2) ∧
    ContingentExistenceHasAncestor mixed holds .inl reasons false ∧
    NecessarySupportHasReasonPath mixed false .inl reasons ∧
    mixed.grounds false 0 1 ∧ Acc (Earlier arena false) 2 ∧
    ¬ Acc (reasons false) (.inl 2) ∧ Contingent arena false (.inl 3) ∧
    ¬ Acc (Earlier arena false) 3 ∧ LocalDescentAt arena false ∧
    ¬ FactiveWellFoundedAt arena false ∧ NecessaryActualRootAt mixed false) ∧
  (Coherent regress ∧ Factive regress ∧ SomeContingentExistenceAt regress false ∧
    ContingentExistenceHasAncestor chain causeOnly.holds id step false ∧
    NecessarySupportHasReasonPath chain false id step ∧
    ¬ LocalDescentAt regress false ∧ ¬ NecessaryConcreteAt chain false) ∧
  (Coherent unsound ∧ WellFounded (links false false) ∧
    Contingent unsound false (.ex false) ∧ ¬ unsound.holds false (.ex true) ∧
    ContingentExistenceHasAncestor absent absentFacts Fact.ex (links false) false ∧
    NecessarySupportHasReasonPath absent false .ex (links false) ∧
    ¬ LocalDescentAt unsound false ∧ ¬ NecessaryConcreteAt absent false)

end TruthCore.Explanation.LocalDescent
