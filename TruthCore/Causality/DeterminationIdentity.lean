module

public import TruthCore.Results.Causality.RootJudgment.Solution
public import TruthCore.Results.Causality.PureActThisness.Solution

/-! Identity stability in the root inference and in the recorded bare
plurality rival. Analyst formulations. -/
@[expose] public section

namespace TruthCore.Causality.DeterminationIdentity
open TruthCore.Causality.PartFreePlurality
open TruthCore.Causality.PureActThisness
open TruthCore.Causality.PureActThisness.Control
open TruthCore.Causality.RootJudgment

/-- Each attribution in the selected vocabulary of real determinations
admits double-negation elimination. No decision procedure is required. -/
def StableFacts {B D : Type} (Has : B → D → Prop) : Prop :=
  ∀ x d, ¬¬ Has x d → Has x d

/-- Keep the entire earlier model on the bare plurality side. The
root inference here is a general implication over the same carrier,
not an assertion that the first movers meet its premises. -/
def Plurality : Prop :=
  FirstMoverHasEveryPureDetermination moved moves actHas allPure ∧
  FirstMoverDeterminationsArePure moved moves actHas allPure ∧
  BarelyDistinctFirstMovers moved moves actHas ∧
  ¬ FirstMoverHasRealThisness moved moves actHas ∧
  ¬ RealDeterminationsIndividuate actHas ∧
  ¬ TruthCore.Case.Catholicism.AtMostOneFirstUnmovedMover moved moves ∧
  StableFacts actHas ∧ StableIdentity Being ∧ Test.FromRoot Being

end TruthCore.Causality.DeterminationIdentity
