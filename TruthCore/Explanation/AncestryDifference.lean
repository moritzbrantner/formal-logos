module

public import TruthCore.Explanation.AncestryExceptions
public import TruthCore.Logic.StrengthComparison

/-!
# Where the two ancestry comparisons differ

Analyst formulations for #143. Attribution deferred.
See docs/notes/ancestry-exceptions.md.
-/

@[expose] public section

namespace TruthCore.Explanation.AncestryDifference

open TruthCore.Causality (FiniteCausalPath)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Explanation.AbstractValueFoundation (arenaOn SomeContingentExistenceAt)
open TruthCore.Explanation.AncestryEvidence (Covered)
open TruthCore.Explanation.AncestryExceptions
open TruthCore.Explanation.ContributionDescent
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.LocalDescent (Earlier)
open TruthCore.Explanation.PSRStrength
open TruthCore.Logic.StrengthComparison (ComparisonSpec)

/-- Test the reachable sources against nonempty sets only. With no
such sets this asks only for an eligible target given contingency. -/
def SourcesOutside {W B F : Type} (A : Arena W B F) (w : W) (c : B → Prop)
    (P : Set (Set B)) : Prop :=
  SomeContingentExistenceAt A w →
    ∃ z, Contingent A w (A.exist z) ∧
      (∀ y, Earlier A w y z → A.holds w (A.exist y)) ∧
      ∀ E ∈ P, E.Nonempty →
        ¬ {x | FiniteCausalPath (graph A w c).edge z x ∧ (graph A w c).Source x} ⊆ E

def comparison {W B F : Type} (A : Arena W B F) (w : W) (c : B → Prop)
    (P : Set (Set B)) : ComparisonSpec where
  stronger := Resilient A w c P
  weaker := DeterminationAt A w c
  delta := SourcesOutside A w c P

def TransmissionDifference : Prop :=
  ∀ {W B F : Type} (A : Arena W B F) (w : W) (c : B → Prop) (P : Set (Set B)),
    Resilient A w c P ↔ DeterminationAt A w c ∧ SourcesOutside A w c P

/-- On the successor chain ordinary determination fails either way.
Only the family of allowed removals varies. -/
def RegressTest : Prop :=
  let A := Control.regress
  let c := Control.chain.concrete
  ¬ DeterminationAt A false c ∧ SourcesOutside A false c ∅ ∧
    ¬ SourcesOutside A false c {{0}}

/-- At the profile used in the original implication, test ancestry
also on the union of all permitted exceptions. -/
def CoverageDifference : Prop :=
  ∀ {W B F : Type} (m : Profile W B) (h : W → F → Prop) (e : B → F)
      (r : W → F → F → Prop) (w : W) (P : Set (Set B)),
    ContingentExistenceHasAncestor m h e r w ↔
      Limited (arenaOn m h e r) w m.concrete P ∧
      Covered (arenaOn m h e r) w m.concrete
        {x | x ∈ ⋃₀ P ∧ Contingent (arenaOn m h e r) w (e x)}

end TruthCore.Explanation.AncestryDifference
