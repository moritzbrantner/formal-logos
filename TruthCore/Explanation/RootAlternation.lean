module

public import TruthCore.Explanation.ContributionDescent
public import TruthCore.Causality.ConcreteRootAccess
public import TruthCore.Causality.ActualRootUniqueness
public import TruthCore.Case.Catholicism.StageOne.CausalFinitism

/-!
# When the existence of a recipient helps explain an actual root

Analyst formulations for #143. Attribution deferred. See docs/notes/root-alternation.md.
The selected grounding relation is unchanged. Walking a path of grounds
adds no edges to the explanation relation, even at the ends of that path.
-/

@[expose] public section

namespace TruthCore.Explanation.RootAlternation

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.CogitoNecessaryConcrete (GroundAncestor)
open TruthCore.Causality.NecessaryRootFork
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.ConcreteRootAccess (UniversalRootAccess)
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Causality.Round2Grounding (EsseCausesAreConcrete)
open TruthCore.Causality.WorldSourceRegress (AnchoredRegress)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.LocalDescent (Earlier)
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Logic.Regress (Graph)
open TruthCore.Case.Catholicism.StageOne.CausalFinitism (FiniteDistinctAncestry)

abbrev Roots {W B : Type} (m : Profile W B) (w : W) := {x // ActualRoot m w x}

/-- If an actual root has a contingent existence fact, some actual
concrete individual's existence fact lies earlier among its reasons. -/
def EarlierForRoots {W B F : Type} (m : Profile W B) (holds : W → F → Prop)
    (exist : B → F) (explains : W → F → F → Prop) (w : W) : Prop :=
  ∀ x, ActualRoot m w x → Contingent (arenaOn m holds exist explains) w (exist x) →
    ∃ y, ActualConcrete m w y ∧ Earlier (arenaOn m holds exist explains) w y x

/-- An arrow r → s records that r reaches an actual concrete y by zero
or more actual concrete grounds and the existence fact of that same y
reaches the existence fact of s by one or more reasons. Both r and s
are actual roots. The second leg need not be a grounding path. -/
def links {W B F : Type} (m : Profile W B) (w : W)
    (exist : B → F) (explains : W → F → F → Prop) : Graph (Roots m w) :=
  ⟨fun r s => ∃ y, ActualConcrete m w y ∧ GroundAncestor m w r.val y ∧
    Relation.TransGen (explains w) (exist y) (exist s.val)⟩

/-- OPEN. No nonempty sequence of these arrows returns to its start. -/
def NoReturn {W B F : Type} (m : Profile W B) (w : W)
    (exist : B → F) (explains : W → F → F → Prop) : Prop :=
  (links m w exist explains).NoCycles

/-- OPEN. For each root only finitely many distinct roots reach it by
one or more arrows. This counts individuals, with no bound on path length. -/
def FiniteHistory {W B F : Type} (m : Profile W B) (w : W)
    (exist : B → F) (explains : W → F → F → Prop) : Prop :=
  FiniteDistinctAncestry (links m w exist explains).edge

/-- Consequence of denying the necessary actual root under the other
assumptions of the route, with no finiteness assumption. -/
def RegressAtEveryRoot {W B F : Type} (m : Profile W B) (w : W)
    (exist : B → F) (explains : W → F → F → Prop) : Prop :=
  ∀ x, AnchoredRegress (links m w exist explains) x

namespace Example

inductive Individual
  | stable (i : Nat)
  | changing (i : Nat)
open Individual

/-- At false every individual exists. Only the stable individuals remain
at true. With a common root, stable 0 reaches the other stable individuals
directly. The chain through the changing individuals is still present. -/
def model (common : Bool) : Profile Bool Individual where
  ontic := { frame := ⟨fun _ _ => True⟩
             ExistsAt := fun v x => match x with
               | stable _ => True
               | changing _ => v = false
             Causes := fun _ _ _ => False }
  concrete := fun _ => True
  grounds := fun v a b => v = false ∧ match a, b with
    | changing i, stable j => i = j ∧ (common = false ∨ j ≠ 0)
    | stable i, changing j => common = true ∧ i = j+1
    | stable i, stable j => common = true ∧ i = 0 ∧ j ≠ 0
    | _, _ => False

abbrev Fact := Individual ⊕ Nat
def holds (v : Bool) : Fact → Prop
  | .inl x => (model false).ontic.ExistsAt v x
  | .inr _ => v = false

/-- The extra fact at i is the intermediate reason for changing i. -/
def reasons (w : Bool) (a b : Fact) : Prop :=
  w = false ∧ match a, b with
    | .inl (stable i), .inr j => i = j+1
    | .inr i, .inl (changing j) => i = j
    | _, _ => False

def causes (a b : Individual) (_ : Unit) : Prop :=
  ∃ i, a = stable (i+1) ∧ b = changing i

def scene (c : Bool) := arenaOn (model c) holds Sum.inl reasons

def Background (c : Bool) : Prop :=
  Coherent (scene c) ∧ FactiveWellFoundedAt (scene c) false ∧
  ContingentExistenceNecessitatedAt (scene c) false ∧
  ContingentExistenceReasonsAreExercisesAt (scene c) causes () false ∧
  EsseCausesAreConcrete (model c) causes () ∧ SomeContingentExistenceAt (scene c) false ∧
  UniversalRootAccess (model c) false ∧ NoReturn (model c) false Sum.inl reasons ∧
  ¬ NecessarySupportHasReasonPath (model c) false Sum.inl reasons

end Example

open Example Example.Individual in
/-- The old cyclic example and two countable controls. A necessary
explanatory source in the positive control can itself have a ground. -/
def Controls : Prop :=
  (UniqueActualRootAt (ProducerRoot.Example.model true) false ∧
    UniversalRootAccess (ProducerRoot.Example.model true) false ∧
    ¬ NoReturn (ProducerRoot.Example.model true) false some ProducerRoot.Example.reasons ∧
    ¬ NecessaryActualRootAt (ProducerRoot.Example.model true) false) ∧
  (∀ c, Background c) ∧
  (ActualGroundingWF (model false) false ∧
    ¬ NecessaryActualRootAt (model false) false ∧
    RegressAtEveryRoot (model false) false Sum.inl reasons ∧
    ¬ FiniteHistory (model false) false Sum.inl reasons) ∧
  (UniqueActualRootAt (model true) false ∧
    FiniteHistory (model true) false Sum.inl reasons ∧
    NecessaryActualRootAt (model true) false ∧
    ¬ ActualGroundingWF (model true) false ∧
    (∀ i, (model true).grounds false (changing (i+1)) (stable (i+1))) ∧
    (∀ z x, Contingent (scene true) false (.inl z) →
      Earlier (scene true) false x z → ¬ ActualRoot (model true) false x))

end TruthCore.Explanation.RootAlternation
