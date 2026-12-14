module

public import TruthCore.Causality.RootReplacement
public import TruthCore.Causality.NecessarilyUnderived
public import TruthCore.Modal.FiniteHitting.Vocabulary

/-! Analyst comparison of actual roots by their presence at alternatives.
The original frame can be arbitrary. The universal frame of finite hitting
will range over a subtype of successors of one fixed world. -/

@[expose] public section
namespace TruthCore.Causality.RootPanel
open BruteFoundationBoundary (Profile)
open NecessaryRootFork (ActualRoot)
open NecessarilyUnderived (ActualReflexive)
open NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open RootReplacement (Supplied Reflected)
open SubtractionArgument (ConcretePresence NoNewcomer SubtractableAt)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual
open TruthCore.Modal.FiniteHitting (OneFinite Hitting Survivor)

variable {W B : Type}

/-- An actual root need only exist there. Its grounding can change. -/
def present (m : Profile W B) (w : W) (x : {b // ActualRoot m w b})
    (v : {u // m.ontic.frame.access w u}) : Prop :=
  m.ontic.ExistsAt v.val x.val

/-- A fixed finite list of actual roots hits the accessible populations
containing no newcomers. Other roots may also exist. -/
def Panel (m : Profile W B) (w : W) : Prop :=
  Hitting (fun x (v : {u // m.ontic.frame.access w u ∧ NoNewcomer m w u}) =>
    present m w x ⟨v.val, v.property.1⟩)

/-- At one successor only finitely many of the actual roots exist. -/
def Sparse (m : Profile W B) (w : W) : Prop := OneFinite (present m w)

/-- Exact test and commitments of a populated alternative without a
necessary actual root. The latter part adds supply and reflection. -/
def Comparison : Prop :=
  ∀ {W B : Type} (m : Profile W B) (w : W), ActualReflexive m.ontic w →
    AbsenceAmalgamation m.ontic.frame (ConcretePresence m) w →
    (Panel m w ↔ NecessaryActualRootAt m w) ∧
    (Supplied m w → Reflected m w → ¬ NecessaryActualRootAt m w →
      Survivor (present m w))

namespace Control
open RetainedGround.Model (table pair swap)
open ActualRootUniqueness (UniqueActualRootAt)

def tails : Profile Nat Nat := table (fun v x => finiteCoverTailPresent x v) (fun _ _ => False)

/-- Each right-hand individual depends on the same left-hand root.
All other left-hand roots are absent in the second world. -/
def family : Profile Bool (Nat ⊕ Nat) :=
  table (fun v x => v = false ∨ x = .inl 0 ∨ ∃ n, x = .inr n)
    (fun y x => y = .inl 0 ∧ ∃ n, x = .inr n)

def remote : Profile Bool Bool :=
  { swap with ontic := { swap.ontic with frame := ⟨fun _ v => v = true⟩ } }

def Tests : Prop :=
  (ActualReflexive tails.ontic 0 ∧
    AbsenceAmalgamation tails.ontic.frame (ConcretePresence tails) 0 ∧
    Supplied tails 0 ∧ Reflected tails 0 ∧ SubtractableAt tails 0 ∧
    ¬ NecessaryActualRootAt tails 0 ∧ ¬ Panel tails 0 ∧ Survivor (present tails 0)) ∧
  (let m := pair false
   ActualReflexive m.ontic none ∧ Supplied m none ∧ Reflected m none ∧
    SubtractableAt m none ∧ Panel m none ∧
    ¬ AbsenceAmalgamation m.ontic.frame (ConcretePresence m) none ∧
    ¬ NecessaryActualRootAt m none) ∧
  (AbsenceAmalgamation remote.ontic.frame (ConcretePresence remote) false ∧
    ¬ ActualReflexive remote.ontic false ∧ Panel remote false ∧
    ¬ SubtractableAt remote false ∧ ¬ NecessaryActualRootAt remote false) ∧
  (ActualReflexive family.ontic false ∧
    AbsenceAmalgamation family.ontic.frame (ConcretePresence family) false ∧
    Supplied family false ∧ Reflected family false ∧ Sparse family false ∧
    Panel family false ∧ NecessaryActualRootAt family false ∧
    (∀ n, ActualRoot family false (.inl n)) ∧
    (∀ v n, family.grounds v (.inl 0) (.inr n)) ∧
    ¬ UniqueActualRootAt family false)

end Control
end TruthCore.Causality.RootPanel
