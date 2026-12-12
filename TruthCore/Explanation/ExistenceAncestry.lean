module

public import TruthCore.Explanation.ProducerRoot
public import TruthCore.Explanation.ValueSelection.Maxima

/-!
# Existence facts among reasons for contingent existence

Analyst formulations for the producer argument, attribution deferred.
This tests whether the argument needs a necessitating reason or a producer
to obtain its weaker conclusions. See docs/notes/existence-ancestry.md.
-/

@[expose] public section

namespace TruthCore.Explanation.ExistenceAncestry

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.AbstractValueFoundation.Control
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ValueSelection.Example (changing isolatedD)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)

/-- OPEN. Each contingent existence fact at w has, along some nonempty
path of reasons at w, an earlier existence fact that is contingent there
or is the existence fact of a concrete individual. Earlier concerns path
order only. No cause, modal sufficiency or ground is required. -/
def ContingentExistenceHasAncestor {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W) : Prop :=
  ∀ x, Contingent (arenaOn m holds exist explains) w (exist x) →
    ∃ y, Relation.TransGen (explains w) (exist y) (exist x) ∧
      (m.concrete y ∨ Contingent (arenaOn m holds exist explains) w (exist y))

/-- A contingent existence fact for which all earlier existence facts,
if any, concern nonconcrete individuals existing here and at every
accessible world. This leaves other sorts of reason unrestricted. -/
def AncestryGap {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W) : Prop :=
  ∃ x, Contingent (arenaOn m holds exist explains) w (exist x) ∧
    ∀ y, Relation.TransGen (explains w) (exist y) (exist x) →
      ¬ m.concrete y ∧ m.ontic.ExistsAt w y ∧ NecessaryAt m.ontic w y

namespace Control

/-- Two variants with the same rooted population and no causes of esse.
The first uses an intermediate fact and the second only existence facts.
The extra fact holds only in the first variant, at the selected world. -/
def links (mediated : Bool) (w : Bool) (r f : Fact) : Prop :=
  if mediated then exerciseReasons w r f
  else w = false ∧ r = .ex true ∧ f = .ex false

def facts (mediated : Bool) := holdsOf rootedE (if mediated then (· = false) else fun _ => False)

def rooted := prof rootedE (fun _ => True)

def test (mediated : Bool) := arenaOn rooted (facts mediated) .ex (links mediated)

/-- Keep the population and existence facts of causeOnly. Here the existence
of the successor also gives a reason at false by explicit assignment. -/
def chain : Profile Bool Nat := ⟨causeOnly.ontic, fun _ => True, fun _ _ _ => False⟩

def step (w : Bool) (y x : Nat) : Prop := w = false ∧ y = x + 1

def regress := arenaOn chain causeOnly.holds id step

end Control

open Control in
/-- Two separations in a common rooted profile. Two boundaries for the
weaker route, drawn from bare X1 and from an infinite regress. -/
def AncestryControls : Prop :=
  (∀ b, Coherent (test b) ∧ FactiveWellFoundedAt (test b) false ∧
    SomeContingentExistenceAt (test b) false ∧ ContingentPSR (test b) false ∧
    ContingentExistenceHasAncestor rooted (facts b) .ex (links b) false ∧
    NecessarySupportHasReasonPath rooted false .ex (links b) ∧
    NecessaryActualRootAt rooted false) ∧
  (ContingentExistenceNecessitatedAt (test true) false ∧
    ¬ ContingentExistenceReasonsAreExercisesAt (test true) noCauses () false) ∧
  (¬ ContingentExistenceNecessitatedAt (test false) false ∧
    ContingentExistenceReasonsAreExercisesAt (test false) noCauses () false) ∧
  (BareValueFoundationAt (changing isolatedD) (fun _ => True) false ∧
    Coherent realizationArena ∧ FactiveWellFoundedAt realizationArena false ∧
    SomeContingentExistenceAt realizationArena false ∧ ContingentPSR realizationArena false ∧
    ContingentExistenceNecessitatedAt realizationArena false ∧
    AncestryGap (prof bareE fun _ => True)
      (holdsOf bareE (· = false)) .ex realizationReasons false ∧
    ¬ ContingentExistenceHasAncestor (prof bareE fun _ => True)
      (holdsOf bareE (· = false)) .ex realizationReasons false ∧
    ¬ NecessaryConcreteAt (prof bareE fun _ => True) false) ∧
  (Coherent regress ∧ Factive regress ∧ SomeContingentExistenceAt regress false ∧
    ContingentExistenceNecessitatedAt regress false ∧
    ContingentExistenceHasAncestor chain causeOnly.holds id step false ∧
    ¬ WellFounded (step false) ∧ ¬ NecessaryConcreteAt chain false)

end TruthCore.Explanation.ExistenceAncestry
