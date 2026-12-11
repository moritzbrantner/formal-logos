import TruthCore.Explanation.AbstractValueFoundation
import TruthCore.Results.Explanation.PSRStrength.Solution
import TruthCore.Results.Causality.PurityCriteria.Solution

namespace TruthCore.Results.Explanation.AbstractValueFoundation
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.PSRStrength
open TruthCore.German.Kant.CosmologicalInference (Ontic NecessaryAt ContingentAt)
open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.Round2Grounding (EsseCausesAreConcrete)
open TruthCore.Explanation.BruteContingencyParity
  (NoBruteContingentExistenceAt ContingentExistenceNotSelfExplained)

/-! ## Laws of a value order with a realization law -/

/-! ## The producer derivation -/

/-- **A necessary concretum from exercises.** Let the existence facts of the arena
agree with existence in the profile, reasons be factive and well-founded at `w`,
every contingent existence fact at `w` have a necessitating reason there, every
contingent truth that is no existence fact and is a reason for a being's existence
be an exercise by a being that causes that being's esse, and whatever causes esse be
concrete. If some being's existence is contingent at `w`, some concretum exists at
`w` and at every accessible world. -/
theorem necessaryConcreteOfExercises (m : Profile W B) (holds : W → F → Prop)
    (exist : B → F) (explains : W → F → F → Prop) (CausesIn : B → B → R → Prop) (esse : R)
    (w : W) (hCoh : Coherent (arenaOn m holds exist explains))
    (hSound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (hNec : ContingentExistenceNecessitatedAt (arenaOn m holds exist explains) w)
    (hEx : ContingentExistenceReasonsAreExercisesAt (arenaOn m holds exist explains)
      CausesIn esse w)
    (hConc : EsseCausesAreConcrete m CausesIn esse)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w) :
    NecessaryConcreteAt m w := by
  sorry

/-! ## Controls -/

namespace Control
open TruthCore.Explanation.AbstractValueFoundation.Control

end Control

open TruthCore.Explanation.AbstractValueFoundation.Control in
/-- The certificate of `ValueFoundationProfile`. -/
theorem valueFoundationProfile : ValueFoundationProfile := by
  sorry

end TruthCore.Results.Explanation.AbstractValueFoundation
