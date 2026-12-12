module

public import TruthCore.Explanation.AbstractValueFoundation
public import TruthCore.Causality.NecessarySupportCoverage
public import TruthCore.Causality.NecessaryRootUniqueness

/-!
# Support for a necessary individual and paths of reasons

Analyst formulations, attribution deferred. See `docs/notes/producer-root.md`.
The two relations are independent inputs. The bridge asks for a positive
length path at the selected world, with the existence facts of the actual
supporter and the supported individual as endpoints. It never turns an
explanatory edge into a ground or asserts transitivity of either relation.
-/

@[expose] public section

namespace TruthCore.Explanation.ProducerRoot

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.NecessaryConcreteUnderived
open TruthCore.Causality.NecessarySupportCoverage
open TruthCore.Causality.Round2Grounding (EsseCausesAreConcrete)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.AbstractValueFoundation

/-- OPEN. For each actual necessary concretum with an actual concrete ground,
at least one such ground has its existence linked by reasons to that of
the concretum. The ground need not be necessary. -/
def NecessarySupportHasReasonPath {W B F : Type} (m : Profile W B) (w : W)
    (exist : B → F) (explains : W → F → F → Prop) : Prop :=
  ∀ x, ActualConcrete m w x → NecessaryAt m.ontic w x →
    (∃ y, ActualConcreteGround m w y x) →
    ∃ y, ActualConcreteGround m w y x ∧ Relation.TransGen (explains w) (exist y) (exist x)

namespace Example
open TruthCore.Causality.NecessarySupportCoverage.Control (Tri)

/-- All individuals are concrete. The middle individual t1 exists only at
false. At false t1 supports the necessary t2. The second row adds t1 → t0.
The separate ontic cause relation is unused. -/
def model (extra : Bool) : Profile Bool Tri where
  ontic := { frame := ⟨fun _ _ => True⟩,
             ExistsAt := fun v b => match b with
               | .t1 => v = false
               | _ => True
             Causes := fun _ _ _ => False }
  concrete := fun _ => True
  grounds := fun v a b =>
    v = false ∧ a = .t1 ∧ (b = .t2 ∨ extra = true ∧ b = .t0)

/-- Existence facts are tagged by their bearers. The remaining fact
`none` is true exactly at false. -/
def holds (v : Bool) : Option Tri → Prop
  | some b => (model false).ontic.ExistsAt v b
  | none => v = false

/-- At false existence of t0 explains the extra fact, which explains the
existence of t1, which in turn explains the existence of t2. -/
def reasons (w : Bool) (r f : Option Tri) : Prop :=
  w = false ∧ ((r = some .t0 ∧ f = none) ∨ (r = none ∧ f = some .t1) ∨
    (r = some .t1 ∧ f = some .t2))

def causes (a b : Tri) (_ : Unit) : Prop := a = .t0 ∧ b = .t1

def arena (extra : Bool) := arenaOn (model extra) holds some reasons

end Example

open Example in
/-- The selected support relation is well-founded at the selected world
in both rows. Both allow a contingent supporter of a necessary individual.
The extra support edge breaks the path bridge and removes the last
necessary actual root, despite unchanged facts and reasons. -/
def PathControls : Prop :=
  (∀ e, Coherent (arena e) ∧ FactiveWellFoundedAt (arena e) false ∧
    ContingentExistenceNecessitatedAt (arena e) false ∧
    ContingentExistenceReasonsAreExercisesAt (arena e) causes () false ∧
    EsseCausesAreConcrete (model e) causes () ∧ SomeContingentExistenceAt (arena e) false ∧
    ActualGroundingWF (model e) false ∧ NecessarySupportActuallyCovered (model e) false ∧
    ¬ NoContingentConcreteSupport (model e) false) ∧
  NecessarySupportHasReasonPath (model false) false some reasons ∧
  NecessaryActualRootAt (model false) false ∧
  ¬ NecessarySupportHasReasonPath (model true) false some reasons ∧
  ¬ NecessaryActualRootAt (model true) false

end TruthCore.Explanation.ProducerRoot
