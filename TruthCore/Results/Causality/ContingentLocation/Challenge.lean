import TruthCore.Causality.ContingentLocation

namespace TruthCore.Results.Causality.ContingentLocation
open TruthCore.Causality.BruteFoundationBoundary (Profile EveryContingentGroundedAt)
open TruthCore.Causality.GroundedOccupantRegress
open TruthCore.Causality.ContingentLocation
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Ontology.Naturalism (ConcreteNaturalism)
open TruthCore.Ontology.Spatiotemporal (Frame Located)
open TruthCore.Logic (ExcludedMiddle)

theorem restrict {W B : Type} (m : Profile W B) (w : W) (P : B → Prop)
    (h : ConcreteNaturalism m.ontic m.concrete P w) : Restricted m w P := by
  sorry

theorem atRoot {W B : Type} (m : Profile W B) (w : W) (F : Frame B)
    (x : {b // ActualConcrete m w b}) (hPath : UnlocatedRootPath m w F x)
    (hLoc : Restricted m w (Located F)) (em : ExcludedMiddle) : NecessaryActualRootAt m w := by
  sorry

theorem grounded {W B : Type} (m : Profile W B) (w : W) (F : Frame B)
    (hLoc : Restricted m w (Located F)) (hCoverage : LocatedActualConcreteGroundedAt m w F) :
    EveryContingentGroundedAt m w := by
  sorry

theorem switchTest : Switch := by
  sorry

end TruthCore.Results.Causality.ContingentLocation
