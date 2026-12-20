import TruthCore.Causality.DeterminationIdentity

namespace TruthCore.Results.Causality.DeterminationIdentity
open TruthCore.Causality.DeterminationIdentity
open TruthCore.Causality.RootJudgment
open TruthCore.Causality.PureActThisness
open TruthCore.Causality.PartFreePlurality

theorem byDeterminations {B D : Type} (Has : B → D → Prop)
    (individuate : RealDeterminationsIndividuate Has)
    (stable : StableFacts Has) : StableIdentity B := by
  sorry

theorem plurality : Plurality := by
  sorry

end TruthCore.Results.Causality.DeterminationIdentity
