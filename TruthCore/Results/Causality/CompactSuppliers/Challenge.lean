import TruthCore.Causality.CompactSuppliers
import TruthCore.Results.Causality.ActualUnderivedEssenceEsse.Solution
import TruthCore.Results.Causality.NecessarySupportCoverage.Solution

namespace TruthCore.Results.Causality.CompactSuppliers
open TruthCore.Causality.CompactSuppliers
open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryRootFork (ActualGroundingWF)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.SubtractionArgument (ConcretePresence)
open TruthCore.Causality.CompactAncestry (CompactPopulation)
open TruthCore.Causality.RetainedGround (Shared Retention)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual (AccessibleSuccessor AbsenceAmalgamation)
open TruthCore.Logic (ExcludedMiddle)

theorem witness {W B : Type} (m : Profile W B) (w : W) (T : TopologicalSpace B)
    (hAccess : AccessibleSuccessor m.ontic.frame w)
    (hMeet : AbsenceAmalgamation m.ontic.frame (ConcretePresence m) w)
    (hClosed : ClosedPresence m w T) : CompactWitness m w T := by
  sorry

theorem individual {W B : Type} (m : Profile W B) (w : W) (T : TopologicalSpace B)
    (hFind : CompactWitness m w T) (hPop : CompactPopulation m w T)
    (hShared : Shared m w) : NecessaryConcreteAt m w := by
  sorry

theorem supply {W B : Type} (m : Profile W B) (w : W) (T : TopologicalSpace B)
    (hFind : CompactWitness m w T) (hSup : CompactSupplies m w T)
    (hKeep : Retention m w) : NecessarySupply m w := by
  sorry

theorem restrict {W B : Type} (m : Profile W B) (w : W) (hWF : ActualGroundingWF m w) :
    SupplierDescent m w := by
  sorry

theorem root {W B : Type} (m : Profile W B) (w : W) (hEM : ExcludedMiddle)
    (hSome : NecessaryConcreteAt m w) (hSupply : NecessarySupply m w)
    (hDesc : SupplierDescent m w) : NecessaryActualRootAt m w := by
  sorry

theorem comparison : Model.Comparison := by
  sorry

theorem fromAll {W B : Type} (m : Profile W B) (w : W)
    (hAll : TruthCore.Causality.NecessarySupportActualScope.ActualNoContingentConcreteSupport m w) :
    NecessarySupply m w := by
  sorry

theorem difference : Model.Difference := by
  sorry

end TruthCore.Results.Causality.CompactSuppliers
