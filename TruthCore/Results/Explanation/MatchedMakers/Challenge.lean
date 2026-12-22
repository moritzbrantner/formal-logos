import TruthCore.Explanation.MatchedMakers

namespace TruthCore.Results.Explanation.MatchedMakers

open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.TruthmakerTheories
open TruthCore.Explanation.StoppingPoints (NecessaryFact)
open TruthCore.German.Kant.CosmologicalInference
open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Explanation.MatchedMakers

/-- Adapter to `NecessaryConcreteAt`: a world-immanent uniform maker of a fact,
every maker belonging to the rigid concrete extension `C`, and self-access of the
selected world give one concretum that exists there and at every world accessible
from it. The witness is the uniform maker itself. The grounding relation of the
profile is arbitrary and plays no role. -/
theorem necessaryConcrete {W B F : Type} (A : Arena W B F) (M : Making W B F)
    (C : B → Prop) (gr : W → B → B → Prop) (a : W) (d : F)
    (hImm : WorldImmanent A M) (hConc : ConcreteMaker M (fun _ x => C x))
    (hSelf : Access A a a) (hUni : UniformMaker A M a d) :
    NecessaryConcreteAt (Profile.mk A.ontic C gr) a := by
  sorry

/-- The matched comparison of local, uniform lawlike and uniform concrete makers of
one necessary concrete-existential fact, the two relocation results, and the four
adapter omission controls with a model of all adapter premises. No root premise is
discharged. -/
theorem matched : MatchedMap := by
  sorry

end TruthCore.Results.Explanation.MatchedMakers
