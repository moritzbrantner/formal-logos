module

public import TruthCore.Causality.DeterminationIdentity

@[expose] public section

namespace TruthCore.Results.Causality.DeterminationIdentity
open TruthCore.Causality.DeterminationIdentity
open TruthCore.Causality.RootJudgment
open TruthCore.Causality.PureActThisness
open TruthCore.Causality.PartFreePlurality

theorem byDeterminations {B D : Type} (Has : B → D → Prop)
    (individuate : RealDeterminationsIndividuate Has)
    (stable : StableFacts Has) : StableIdentity B := by
  intro x y nn
  apply individuate
  intro d
  exact ⟨fun hx => stable y d fun miss => nn fun e => miss (e ▸ hx),
    fun hy => stable x d fun miss => nn fun e => miss (e.symm ▸ hy)⟩

theorem plurality : Plurality := by
  obtain ⟨all, pure, two, noThis, fail, plural⟩ := PureActThisness.bareRival
  have stable : StableIdentity Being := by
    intro x y nn
    cases x <;> cases y <;> first | rfl | exact (nn fun e => nomatch e).elim
  refine ⟨all, pure, two, noThis, fail, plural, ?_, stable,
    (RootJudgment.identityBoundary Being).mpr stable⟩
  intro x d nn
  cases x <;> cases d <;> first | exact trivial | exact nn (fun h => h)

end TruthCore.Results.Causality.DeterminationIdentity
