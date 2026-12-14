import TruthCore.Explanation.ExistenceDesignation
import TruthCore.Results.Explanation.ContributionDescent.Solution

namespace TruthCore.Results.Explanation.ExistenceDesignation

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation (arenaOn SomeContingentExistenceAt)
open TruthCore.Explanation.ContributionDescent (DeterminationAt)
open TruthCore.Explanation.ContributionDescent.Model (links)
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)
open TruthCore.Explanation.ExistenceAncestry.Control (chain)
open TruthCore.Explanation.ExistencePSR (ExistenceFact)
open TruthCore.Explanation.LocalDescent.Example (mixed)
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Explanation.PSRStrength
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Explanation.ExistenceDesignation
open TruthCore.Explanation.ExistenceDesignation.Example

theorem sound {W B F : Type} (A : Arena W B F) (w : W)
    (h : Coherent A) : SoundAt A w := by
  sorry

theorem necessaryConcrete {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (h : SoundAt (arenaOn m holds exist explains) w)
    (hDet : DeterminationAt (arenaOn m holds exist explains) w m.concrete)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w) :
    NecessaryConcreteAt m w := by
  sorry

theorem actualRoot {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (h : SoundAt (arenaOn m holds exist explains) w)
    (hDet : DeterminationAt (arenaOn m holds exist explains) w m.concrete)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (hPath : NecessarySupportHasReasonPath m w exist explains) :
    NecessaryActualRootAt m w := by
  sorry

theorem designation : TagTest := by
  sorry

theorem checks : Controls := by
  sorry

end TruthCore.Results.Explanation.ExistenceDesignation
