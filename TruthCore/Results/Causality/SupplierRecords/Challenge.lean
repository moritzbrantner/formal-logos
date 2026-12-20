import TruthCore.Causality.SupplierRecords
import TruthCore.Results.Causality.CompactSuppliers.Solution

namespace TruthCore.Results.Causality.SupplierRecords
open TruthCore.Causality.SupplierRecords
open TruthCore.Causality.JointGroups (Exercise)
open TruthCore.Causality.ExerciseContribution (Step)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.CompactAncestry (CompactPopulation)
open TruthCore.Causality.CompactSuppliers (CompactSupplies NecessarySupply)
open TruthCore.Causality.CompactSuppliers.Model (scene topology)
open TruthCore.Causality.SubtractionArgument (ConcretePresence)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open Test

theorem compact {W B E G S : Type} (m : Profile W B) (w : W) (T : TopologicalSpace B)
    (e : Exercise B E G S) (esse : E → Prop)
    (hPop : CompactPopulation m w T) (hMatch : Matches m w e esse)
    (hClosed : ClosedRows m w T e esse) (hCover : FiniteCover m w e esse) :
    CompactSupplies m w T := by
  sorry

theorem finite {W B E G S : Type} (m : Profile W B) (w : W) (T : TopologicalSpace B)
    (e : Exercise B E G S) (esse : E → Prop)
    (hSup : CompactSupplies m w T) (hMatch : Matches m w e esse)
    (hOpen : OpenRows m w T e esse) : FiniteCover m w e esse := by
  sorry

theorem obstruction {W B E G S : Type} (m : Profile W B) (w : W)
    (e : Exercise B E G S) (esse : E → Prop) (hMatch : Matches m w e esse)
    (x : B) (hx : ActualConcrete m w x) (hn : NecessaryAt m.ontic w x)
    (hDep : ∃ y, ActualConcreteGround m w y x) (hir : ¬ ActualConcreteGround m w x x) :
    ¬ ClosedRows m w (byAbsence m w) e esse := by
  sorry

theorem comparison : Test.Comparison := by
  sorry

end TruthCore.Results.Causality.SupplierRecords
