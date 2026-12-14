module

public import TruthCore.Results.Causality.CompactAncestry.Solution
public import TruthCore.Results.Causality.ConcreteRootAccess.Solution

@[expose] public section
namespace TruthCore.Results.Causality.CompactAncestry
open TruthCore.Causality.BruteFoundationBoundary (Profile EveryContingentGroundedAt)
open TruthCore.Causality.CompactAncestry
open TruthCore.Causality.ConcreteRootAccess (UniversalRootAccess)
open TruthCore.Causality.GroundedOccupantRegress
open TruthCore.Causality.NecessaryConcreteUnderived (witnessProfile)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Ontology.Spatiotemporal (Frame Located)
open TruthCore.Ontology.NaturalismConsequences (ConcreteNaturalismFails)

/-- Apply both routes on one profile. Contingent dependence enters only
the first projection. Coverage of located occupants enters only the second. -/
theorem consequences {W B : Type} (m : Profile W B) (w : W) (T : TopologicalSpace B)
    (F : Frame B) (hCompact : CompactPopulation m w T) (hClosed : ClosedCones m w T)
    (hAcyclic : ActualConcreteGroundingAcyclicAt m w)
    (hPop : InhabitedConcreteAt m.ontic m.concrete w) :
    (EveryContingentGroundedAt m w → NecessaryActualRootAt m w) ∧
    (LocatedActualConcreteGroundedAt m w F →
      ConcreteNaturalismFails m.ontic m.concrete (Located F) w) := by
  have ha := access m w T hCompact hClosed hAcyclic
  constructor
  · exact fun hd => ClosedGroundingRoots.necessaryActualRootOfClosedRooted m w hPop
      (ConcreteRootAccess.closedOfAccess m w ha) hd Classical.em
  · intro hc
    obtain ⟨x, hx⟩ := hPop
    exact GroundedOccupantRegress.concreteNaturalismFails_of_unlocatedRoot m w F
      ⟨x, hx⟩ (unlocated m w F ⟨x, hx⟩ ha hc)

/-- The located field can grant the entire argument through root access
and even grant contingent dependence and a necessary actual root. -/
theorem fieldAndMode :
    FundamentalFieldControl ∧ CompactPopulation witnessProfile false ⊥ ∧
    ClosedCones witnessProfile false ⊥ ∧ UniversalRootAccess witnessProfile false ∧
    EveryContingentGroundedAt witnessProfile false ∧ NecessaryActualRootAt witnessProfile false := by
  let : TopologicalSpace Bool := ⊥
  have h := GroundedOccupantRegress.fundamentalFieldControl
  have hc : CompactPopulation witnessProfile false ⊥ :=
    (Set.toFinite {x | ActualConcrete witnessProfile false x}).isCompact
  have hf : ClosedCones witnessProfile false ⊥ := fun _ _ => isClosed_discrete _
  have hd : EveryContingentGroundedAt witnessProfile false := by
    rintro (_ | _) _ _ ⟨_, v, _, hn⟩
    · exact (hn (Or.inl rfl)).elim
    · exact ⟨false, h.2.2.1⟩
  exact ⟨h, hc, hf, access _ _ ⊥ hc hf h.2.1, hd,
    (consequences witnessProfile false ⊥ (allLocatedFrame false) hc hf h.2.1
      ⟨false, trivial, Or.inl rfl⟩).1 hd⟩

end TruthCore.Results.Causality.CompactAncestry
