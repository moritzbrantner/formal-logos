import TruthCore.Causality.NonlimitingConcreteExistence
import TruthCore.Results.Causality.NonlimitingConcreteExistence.Solution

/-! The nonlimiting-concrete-existence route recomposed with an explicit
NECESSARY_17 → NECESSARY_2 bridge (#2342). The earlier result
(`Results.Causality.NonlimitingConcreteExistence.necessaryConcrete`) passed
from the failure of the frame box of an inclusion to individual necessity
inside its proof, through excluded middle. Here that passage is the bridge
`BoxedInclusionFailureGivesNecessaryAt`, derived from excluded middle alone
(`boxedInclusionFailureGivesNecessaryAt`), and the route uses it as a premise
in place of excluded middle (`necessaryConcrete`). Analyst formulation,
attribution deferred. -/

namespace TruthCore.Results.Causality.NonlimitingConcreteExistenceBridged
open TruthCore.Causality.NonlimitingConcreteExistence
open TruthCore.Causality.BruteFoundationBoundary
open TruthCore.Causality.NecessarilyUnderived (ActualReflexive)
open TruthCore.Modal.LimitationPossibility (BackwardClosedAt)
open TruthCore.Modal.FrameBox (FrameNecessaryAt)
open TruthCore.Modal (Euclidean)
open TruthCore.Isabelle.AFP.GoedelGod (Property)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Logic (ExcludedMiddle)

/-- Excluded middle derives the NECESSARY_17 → NECESSARY_2 bridge for every
profile and world. Three uses: on the bridge's consequent (to argue by
contradiction), on possible absence at an accessible world (a failed box
gives a counterexample there) and on presence at each world accessible from
it (no possible absence gives NecessaryAt). -/
theorem boxedInclusionFailureGivesNecessaryAt {W B : Type} (m : Profile W B) (w : W)
    (hEM : ExcludedMiddle) : BoxedInclusionFailureGivesNecessaryAt m w := by
  sorry

/-- Six explicit inputs derive an actual necessary concrete individual: the
known limitation of possible absence, the nonlimitation of concrete
existence, backward closure under the frame box of an inclusion
(NECESSARY_17), the bridge from that box's failure to individual necessity
(NECESSARY_2), a Euclidean frame and actual reflexivity. Closure turns the
two classifier inputs into the failure of the boxed inclusion without
excluded middle; the bridge is the only passage between the senses. -/
theorem necessaryConcrete {W B : Type} (m : Profile W B)
    (L : Property W B → W → Prop) (w : W)
    (hKnown : KnownAbsenceLimitingAt m L w)
    (hTarget : ConcreteExistenceNonlimitingAt m L w)
    (hClosure : BackwardClosedAt m.ontic.frame L w)
    (hBridge : BoxedInclusionFailureGivesNecessaryAt m w)
    (hEuclidean : Euclidean m.ontic.frame) (hReflexive : ActualReflexive m.ontic w) :
    NecessaryConcreteAt m w := by
  sorry

/-- Nonvacuity under excluded middle: on the earlier route's control (the
unchanged mixed ontology with an analyst classifier), the bridge holds at the
selected world together with the earlier six-input configuration, so the
inputs of the two recomposed arguments hold together there. -/
theorem checks (hEM : ExcludedMiddle) :
    BoxedInclusionFailureGivesNecessaryAt controlProfile false ∧ JointControl := by
  sorry

end TruthCore.Results.Causality.NonlimitingConcreteExistenceBridged
