import TruthCore.Causality.NecessarySupportCoverage
import TruthCore.Results.Causality.ExistenceAccountIntegration.Solution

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
  sorry

end TruthCore.Results.Causality.SameWitnessDiagonal
