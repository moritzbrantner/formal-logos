import TruthCore.Explanation.InquiryPresence
import TruthCore.Results.Causality.ConcreteExistentialSupply.Solution
import TruthCore.Results.Causality.GroundedOccupantRegress.Solution
import TruthCore.Results.Explanation.ContributionDescent.Solution
import TruthCore.Results.Explanation.RepresentedOccurrence.Solution
import TruthCore.Results.Logic.AssertionRetorsion.Solution

namespace TruthCore.Results.Explanation.InquiryPresence

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.ContingentBeingNode (EveryActualConcreteNecessaryAt)
open TruthCore.Causality.ConcreteExistentialSupply (ActualConcreteSupply graph)
open TruthCore.Causality.GroundedOccupantRegress
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ActualPopulationApplications (necessaryOrContingentFromActual)
open TruthCore.Explanation.ContributionDescent (DeterminationAt)
open TruthCore.Explanation.EmptyHistoryCausalAvailability (necessaryOfActualNoncontingent)
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)
open TruthCore.Explanation.InquiryPresence
open TruthCore.Explanation.PSRStrength
open TruthCore.German.Kant.CosmologicalInference (ContingentAt)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Logic.CogitoSubject (ThoughtOccurs)
open TruthCore.Logic.ParetoDominance (StrictInEvery)

theorem fromPresence {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hPop : InhabitedConcreteAt m.ontic m.concrete w)
    (hEM : ExcludedMiddle)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hDet : DeterminationAt (arenaOn m holds exist explains) w m.concrete)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w) :
    NecessaryConcreteAt m w := by
  sorry

theorem inquiry : InquiryTest := by
  sorry

theorem population : PopulationTest := by
  sorry

theorem roots : RootTest := by
  sorry

end TruthCore.Results.Explanation.InquiryPresence
