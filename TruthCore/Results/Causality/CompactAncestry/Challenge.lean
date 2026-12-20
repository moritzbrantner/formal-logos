import TruthCore.Causality.CompactAncestry

namespace TruthCore.Results.Causality.CompactAncestry
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround GroundAncestor)
open TruthCore.Causality.ConcreteExistentialSupply (graph)
open TruthCore.Causality.SelectedAncestry (Cone)
open TruthCore.Causality.ConcreteRootAccess (UniversalRootAccess RootAccess)
open TruthCore.Causality.GroundedOccupantRegress
open TruthCore.Causality.CompactAncestry
open TruthCore.Ontology.Spatiotemporal (Frame)

theorem access {W B : Type} (m : Profile W B) (w : W) (T : TopologicalSpace B)
    (hCompact : CompactPopulation m w T) (hClosed : ClosedCones m w T)
    (hAcyclic : ActualConcreteGroundingAcyclicAt m w) : UniversalRootAccess m w := by
  sorry

theorem unlocated {W B : Type} (m : Profile W B) (w : W) (F : Frame B)
    (x : {b // ActualConcrete m w b}) (hAccess : UniversalRootAccess m w)
    (hCoverage : LocatedActualConcreteGroundedAt m w F) : UnlocatedRootPath m w F x := by
  sorry

theorem limitTest : LimitTest := by
  sorry

theorem successorTest : SuccessorTest := by
  sorry

end TruthCore.Results.Causality.CompactAncestry
