import TruthCore.Explanation.RootAlternation
import TruthCore.Results.Case.Catholicism.CausalFinitism.Solution
import TruthCore.Results.Explanation.ContributionDescent.Solution
import TruthCore.Results.Explanation.LocalDescent.Solution
import TruthCore.Results.Explanation.ProducerRoot.Solution

namespace TruthCore.Results.Explanation.RootAlternation

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.CogitoNecessaryConcrete (GroundAncestor ActualConcreteGround)
open TruthCore.Causality.NecessaryRootFork
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.ConcreteRootAccess (UniversalRootAccess RootAccess)
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.LocalDescent (Earlier)
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.RootAlternation
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Logic.RootDescent
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)

theorem earlier {W B F : Type} (m : Profile W B) (holds : W → F → Prop)
    (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (coh : Coherent (arenaOn m holds exist explains))
    (sound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (ancestry : ContingentExistenceHasAncestor m holds exist explains w) :
    EarlierForRoots m holds exist explains w := by
  sorry

theorem finite {W B F : Type} (m : Profile W B) (w : W)
    (exist : B → F) (explains : W → F → F → Prop)
    (one : UniqueActualRootAt m w) : FiniteHistory m w exist explains := by
  sorry

theorem actualRoot {W B F : Type} (m : Profile W B) (holds : W → F → Prop)
    (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (pop : InhabitedConcreteAt m.ontic m.concrete w)
    (coh : Coherent (arenaOn m holds exist explains))
    (prior : EarlierForRoots m holds exist explains w)
    (access : UniversalRootAccess m w)
    (acyclic : NoReturn m w exist explains)
    (history : FiniteHistory m w exist explains) :
    NecessaryActualRootAt m w := by
  sorry

theorem controls : TruthCore.Explanation.RootAlternation.Controls := by
  sorry

end TruthCore.Results.Explanation.RootAlternation
