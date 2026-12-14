module

public import TruthCore.Explanation.LocalDescent
public import TruthCore.Causality.WorldSourceRegress

/-!
# Which contributions does transmission determine?

Analyst formulations for #143, attribution deferred. See docs/notes/contribution-descent.md.
Graph membership tracks a proposed contribution, not truth at a world.
-/

@[expose] public section

namespace TruthCore.Explanation.ContributionDescent

open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.WorldSourceRegress (SourcePath)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.ExistenceAncestry.Control (regress step chain)
open TruthCore.Explanation.LocalDescent (Earlier LocalDescentAt)
open TruthCore.Explanation.LocalDescent.Example (mixed)
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Logic.Regress (Graph)

/-- Inclusion at x in every solution of the disjunctive transmission
equation with these inputs. Other nodes can vary between solutions. -/
def Forced {B : Type} (G : Graph B) (input : B → Prop) (x : B) : Prop :=
  ∀ S : Set B, G.transmission input S = S → x ∈ S

/-- An eligible earlier existence fact concerns a concrete individual
or is itself contingent. Each arrow can span several reason steps. -/
def graph {W B F : Type} (A : Arena W B F) (w : W) (concrete : B → Prop) : Graph B :=
  ⟨fun y x => Earlier A w y x ∧ (concrete y ∨ Contingent A w (A.exist y))⟩

/-- OPEN. Keep the earlier truth clause of LocalDescentAt. At one contingent
starting point demand inclusion in every assignment generated locally by
the sources and the rule that one included predecessor suffices. -/
def DeterminationAt {W B F : Type} (A : Arena W B F) (w : W) (concrete : B → Prop) : Prop :=
  SomeContingentExistenceAt A w →
    ∃ z, Contingent A w (A.exist z) ∧
      (∀ y, Earlier A w y z → A.holds w (A.exist y)) ∧
      Forced (graph A w concrete) (graph A w concrete).Source z

namespace Model

/-- Keep the population and grounding of LocalDescent.Example.mixed.
Now every contingent existence fact has its successor's existence as a
reason. The links 0 → 1 → 2 still reach the selected contingent fact. -/
def links (w : Bool) (y x : Nat) : Prop :=
  w = false ∧ ((x ≤ 2 ∧ x = y + 1) ∨ (2 ≤ x ∧ y = x + 1))

def arena := arenaOn mixed mixed.ontic.ExistsAt id links

def ray := graph regress false chain.concrete

end Model

open Model in
/-- The first graph has an endless chain at the selected fact as well as a
source path. On the second graph the inputs for each k are at k alone.
Compare these separate contributions with the source rule for existence. -/
def ContributionControls : Prop :=
  (∀ (B : Type) (G : Graph B) (x : B), Forced G G.Source x ↔ SourcePath G x) ∧
  (Coherent arena ∧ Factive arena ∧ Contingent arena false 2 ∧
    ContingentExistenceHasAncestor mixed mixed.ontic.ExistsAt id links false ∧
    NecessarySupportHasReasonPath mixed false id links ∧ mixed.grounds false 0 1 ∧
    (∀ n, 2 ≤ n → Earlier arena false (n+1) n) ∧
    DeterminationAt arena false mixed.concrete ∧ ¬ LocalDescentAt arena false ∧
    NecessaryActualRootAt mixed false) ∧
  (Coherent regress ∧ Factive regress ∧ SomeContingentExistenceAt regress false ∧
    ContingentExistenceNecessitatedAt regress false ∧
    ContingentExistenceHasAncestor chain causeOnly.holds id step false ∧
    NecessarySupportHasReasonPath chain false id step ∧
    (∀ k n : Nat, Forced ray (· = k) n ↔ n ≤ k) ∧
    ray.transmission ray.Source Set.univ = Set.univ ∧
    ray.transmission ray.Source ∅ = ∅ ∧
    ¬ DeterminationAt regress false chain.concrete ∧ ¬ NecessaryConcreteAt chain false)

end TruthCore.Explanation.ContributionDescent
