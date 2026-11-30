module

public import TruthCore.Causality.NecessarySupportCoverage
public import TruthCore.Results.Causality.ExistenceAccountIntegration.Solution

@[expose] public section

namespace TruthCore.Results.Causality.SameWitnessDiagonal

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.ExistenceAccountIntegration
open TruthCore.Causality.NecessaryConcreteUnderived
open TruthCore.Causality.NecessarySupportCoverage (NoNecessaryConcretaMutualSupport)
open TruthCore.German.Kant.CosmologicalInference (MostRealUnique NecessaryIsMostReal RealityProfile)

/-- With the rigid reality profile, a concrete supporter would coincide with
the actual necessary exemplar. Use the diagonal of the existing prohibition
on mutual necessary support in the world witnessing the edge. -/
theorem underivedOfNoMutualSupport {W B : Type} (m : Profile W B)
    (p : RealityProfile B) (w : W)
    (hActual : ActualConcreteProfile m p w)
    (hPopulation : NecessaryProfilePopulation m p w)
    (hUnique : MostRealUnique p)
    (hIdentify : NecessaryIsMostReal m.ontic p w)
    (hNoContingent : NoContingentConcreteSupport m w)
    (hNoMutual : NoNecessaryConcretaMutualSupport m w) :
    NecessaryConcreteUnderivedAt m w := by
  obtain ⟨n, hnConcrete, hnActual, hnNecessary⟩ :=
    TruthCore.Results.Causality.ExistenceAccountIntegration.necessaryConcrete
      m p w hActual hPopulation hUnique
  refine ⟨n, hnConcrete, hnActual, hnNecessary, ?_⟩
  intro v a haConcrete haPresent haGrounds
  have haNecessary :=
    hNoContingent v ⟨a, haConcrete⟩ ⟨n, hnConcrete⟩ haPresent hnNecessary haGrounds
  have haEq : a = n := hUnique a n (hIdentify a haNecessary) (hIdentify n hnNecessary)
  subst a
  exact hNoMutual ⟨n, n, v, v, hnConcrete, hnConcrete, hnNecessary, hnNecessary,
    haPresent, haGrounds, haPresent, haGrounds⟩

end TruthCore.Results.Causality.SameWitnessDiagonal
