module

public import TruthCore.Causality.CompactAncestry
public import TruthCore.Causality.RetainedGround
public import TruthCore.Causality.ActualUnderivedEssenceEsse
public import TruthCore.Case.Catholicism.StageOne.NecessaryIndividual.FinitePopulationCover

/-! Analyst conditions on rigid candidates. The topology is on individuals.
Only existence varies in the modal test. The supplier relation is evaluated
at the designated world throughout. Attribution deferred. -/

@[expose] public section
namespace TruthCore.Causality.CompactSuppliers
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualGroundingWF ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.SubtractionArgument (ConcretePresence)
open TruthCore.Causality.CompactAncestry (CompactPopulation)
open TruthCore.Causality.RetainedGround (Shared Retention)
open TruthCore.Causality.NecessaryConcreteUnderived (concreteOntic concreteSupport)
open TruthCore.Causality.ActualUnderivedEssenceEsse (ActualNecessaryWellFounded)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)

variable {W B : Type}

/-- At any accessible world, exclusion from its concrete population
can be detected on an open neighbourhood of the excluded candidate. -/
def ClosedPresence (m : Profile W B) (w : W) (T : TopologicalSpace B) : Prop :=
  ∀ v, m.ontic.frame.access w v → @IsClosed B T {x | ConcretePresence m x v}

/-- Passage from de dicto to de re for a compact set of candidates.
This alone does not assert that any such set meets every population. -/
def CompactWitness (m : Profile W B) (w : W) (T : TopologicalSpace B) : Prop :=
  ∀ s : Set B, @IsCompact B T s →
    DeDicto m.ontic.frame (fun x v => x ∈ s ∧ ConcretePresence m x v) w →
      ∃ x ∈ s, m.concrete x ∧ NecessaryAt m.ontic w x

/-- Only the immediate actual concrete grounds of necessary actual
concreta are tested. The empty set of grounds is allowed. -/
def CompactSupplies (m : Profile W B) (w : W) (T : TopologicalSpace B) : Prop :=
  ∀ x, ActualConcrete m w x → NecessaryAt m.ontic w x →
    @IsCompact B T {y | ActualConcreteGround m w y x}

/-- If there is any actual concrete ground, some such ground exists
throughout. Other grounds may be absent elsewhere. -/
def NecessarySupply (m : Profile W B) (w : W) : Prop :=
  ∀ x, ActualConcrete m w x → NecessaryAt m.ontic w x →
    (∃ y, ActualConcreteGround m w y x) →
      ∃ y, ActualConcreteGround m w y x ∧ NecessaryAt m.ontic w y

/-- The selected-world restriction on the concrete subtype. Necessity
guards both endpoints. Actual presence guards the supplier. -/
def SupplierDescent (m : Profile W B) (w : W) : Prop :=
  ActualNecessaryWellFounded (concreteOntic m) (concreteSupport m) w

namespace Model

/-- Everyone else directly grounds the fixed recipient when present.
Naturals other than the recipient follow the earlier tail populations.
The extra point and the recipient persist. -/
def scene (r : Option Nat) : Profile Nat (Option Nat) :=
  RetainedGround.Model.table
    (fun n x => x = r ∨ x.elim True (fun k => finiteCoverTailPresent k n))
    (fun y x => y ≠ r ∧ x = r)

abbrev topology : TopologicalSpace (Option Nat) :=
  inferInstanceAs (TopologicalSpace (OnePoint Nat))

def Common (r : Option Nat) : Prop :=
  let m := scene r
  AccessibleSuccessor m.ontic.frame 0 ∧
  AbsenceAmalgamation m.ontic.frame (ConcretePresence m) 0 ∧
  ClosedPresence m 0 topology ∧ CompactPopulation m 0 topology ∧
  Shared m 0 ∧ Retention m 0 ∧ ActualGroundingWF m 0 ∧
  NecessaryAt m.ontic 0 r ∧ (∀ n, ∃ y, ActualConcreteGround m n y r) ∧
  (∀ k, ActualRoot m 0 (some (k+1)) ∧ ActualConcreteGround m 0 (some (k+1)) r ∧
    ¬ NecessaryAt m.ontic 0 (some (k+1)))

/-- As recipient the extra point is missing from the set of suppliers.
As supplier it belongs to that set and is a necessary actual root. -/
def Comparison : Prop :=
  (Common none ∧ ¬ NecessarySupply (scene none) 0 ∧ ¬ NecessaryActualRootAt (scene none) 0 ∧
    ∀ T, ¬ (ClosedPresence (scene none) 0 T ∧ CompactSupplies (scene none) 0 T)) ∧
  (Common (some 0) ∧ CompactSupplies (scene (some 0)) 0 topology ∧
    NecessarySupply (scene (some 0)) 0 ∧ NecessaryActualRootAt (scene (some 0)) 0 ∧
    ActualRoot (scene (some 0)) 0 none ∧ NecessaryAt (scene (some 0)).ontic 0 none)
/-- The recipient at zero has a necessary direct ground and also
a contingent direct ground. -/
def Difference : Prop :=
  NecessarySupply (scene (some 0)) 0 ∧
    ¬ NecessarySupportActualScope.ActualNoContingentConcreteSupport (scene (some 0)) 0
end Model
end TruthCore.Causality.CompactSuppliers
