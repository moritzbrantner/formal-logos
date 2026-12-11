import TruthCore.Explanation.LocalDescent
import TruthCore.Results.Explanation.ExistenceAncestry.Solution

namespace TruthCore.Results.Explanation.LocalDescent

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.LocalDescent
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Logic.RootDescent

theorem ofGlobal {W B F : Type} (A : Arena W B F) (w : W)
    (hSound : FactiveWellFoundedAt A w) : LocalDescentAt A w := by
  sorry

theorem necessaryConcrete {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hLocal : LocalDescentAt (arenaOn m holds exist explains) w)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w) :
    NecessaryConcreteAt m w := by
  sorry

theorem actualRoot {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hLocal : LocalDescentAt (arenaOn m holds exist explains) w)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (hPath : NecessarySupportHasReasonPath m w exist explains) :
    NecessaryActualRootAt m w := by
  sorry

theorem checks : DescentControls := by
  sorry

end TruthCore.Results.Explanation.LocalDescent
