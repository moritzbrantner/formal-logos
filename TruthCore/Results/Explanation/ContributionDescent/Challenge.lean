import TruthCore.Explanation.ContributionDescent
import TruthCore.Results.Causality.WorldSourceRegress.Solution
import TruthCore.Results.Explanation.ExistenceAncestry.Solution

namespace TruthCore.Results.Explanation.ContributionDescent

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.LocalDescent
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Logic.RootDescent
open TruthCore.Logic.Regress (Graph)
open TruthCore.Causality (FiniteCausalPath)
open TruthCore.Causality.WorldSourceRegress (SourcePath)
open TruthCore.Explanation.ContributionDescent
open TruthCore.Explanation.ContributionDescent.Model
open TruthCore.Explanation.LocalDescent.Example (mixed)
open TruthCore.Explanation.ExistenceAncestry.Control (regress step chain)

theorem ofLocal {W B F : Type} (A : Arena W B F) (w : W) (concrete : B → Prop)
    (hLocal : LocalDescentAt A w) : DeterminationAt A w concrete := by
  sorry

theorem necessaryConcrete {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hDet : DeterminationAt (arenaOn m holds exist explains) w m.concrete)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w) :
    NecessaryConcreteAt m w := by
  sorry

theorem actualRoot {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hDet : DeterminationAt (arenaOn m holds exist explains) w m.concrete)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (hPath : NecessarySupportHasReasonPath m w exist explains) :
    NecessaryActualRootAt m w := by
  sorry

theorem checks : ContributionControls := by
  sorry

end TruthCore.Results.Explanation.ContributionDescent
