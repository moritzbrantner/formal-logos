import TruthCore.Explanation.ExistenceAncestry
import TruthCore.Results.Explanation.AbstractValueFoundation.Solution
import TruthCore.Results.Explanation.ValueSelection.Maxima.Solution

namespace TruthCore.Results.Explanation.ExistenceAncestry

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.Round2Grounding (EsseCausesAreConcrete)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.AbstractValueFoundation.Control
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.ExistenceAncestry.Control
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ValueSelection.Example (changing isolatedD)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)

theorem ofProducers {W B F R : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop)
    (CausesIn : B → B → R → Prop) (esse : R) (w : W)
    (hSound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (hNec : ContingentExistenceNecessitatedAt (arenaOn m holds exist explains) w)
    (hEx : ContingentExistenceReasonsAreExercisesAt (arenaOn m holds exist explains)
      CausesIn esse w)
    (hConc : EsseCausesAreConcrete m CausesIn esse) :
    ContingentExistenceHasAncestor m holds exist explains w := by
  sorry

theorem necessaryConcrete {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hSound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w) :
    NecessaryConcreteAt m w := by
  sorry

theorem actualRoot {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hSound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (hPath : NecessarySupportHasReasonPath m w exist explains) :
    NecessaryActualRootAt m w := by
  sorry

theorem bareGap {W B F X : Type} (V : ValueAccount W B X) (concrete : B → Prop)
    (grounds : W → B → B → Prop) (holds : W → F → Prop) (exist : B → F)
    (explains : W → F → F → Prop) (w : W)
    (hBare : BareValueFoundationAt V concrete w)
    (hCoh : Coherent (arenaOn ⟨V.ontic, concrete, grounds⟩ holds exist explains))
    (hSound : FactiveWellFoundedAt (arenaOn ⟨V.ontic, concrete, grounds⟩ holds exist explains) w) :
    AncestryGap ⟨V.ontic, concrete, grounds⟩ holds exist explains w := by
  sorry

theorem checks : AncestryControls := by
  sorry

end TruthCore.Results.Explanation.ExistenceAncestry
