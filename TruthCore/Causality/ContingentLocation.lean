module

public import TruthCore.Causality.GroundedOccupantRegress
public import TruthCore.Causality.NecessaryConcreteRouteBridge
public import TruthCore.Ontology.ConcreteAbstract

/-! Analyst restriction of a thesis predicate P to the contingent part
of the actual concrete population. The application uses Located F. -/
@[expose] public section
namespace TruthCore.Causality.ContingentLocation
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.GroundedOccupantRegress
open TruthCore.Causality.NecessaryConcreteUnderived (witnessProfile)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.German.Kant.CosmologicalInference (ContingentAt)
open TruthCore.Ontology.Naturalism (ConcreteNaturalism)
open TruthCore.Ontology.Spatiotemporal (Frame Located)

def Restricted {W B : Type} (m : Profile W B) (w : W) (P : B → Prop) : Prop :=
  ∀ x, m.concrete x → ContingentAt m.ontic w x → P x

/-- Both individuals exist here. Only survivor exists elsewhere.
The same false-to-true edge holds here alone. -/
def scene (survivor : Bool) : Profile Bool Bool :=
  { witnessProfile with
    -- Both roles have esse in re at the selected world, by stipulation.
    concrete := TruthCore.Ontology.ConcreteAbstract.HasEsseInRe (fun _ _ => True) ()
    ontic := { witnessProfile.ontic with
      ExistsAt := fun v x => v = false ∨ x = survivor } }

def frame : Frame Bool :=
  { allLocatedFrame true with locatedAt := fun x _ => x = true }

/-- Test both directions of variation without an empty alternative world.
In each case the occupant actually has an unlocated concrete ground. -/
def Switch : Prop :=
  ∀ b, let m := scene b
       LocatedActualConcreteGroundedAt m false frame ∧
       UnlocatedRootPath m false frame ⟨true, trivial, Or.inl rfl⟩ ∧
       ¬ ConcreteNaturalism m.ontic m.concrete (Located frame) false ∧
       (Restricted m false (Located frame) ↔ b = false) ∧
       (NecessaryActualRootAt m false ↔ b = false)

end TruthCore.Causality.ContingentLocation
