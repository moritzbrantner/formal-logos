module

public import TruthCore.Explanation.B2GroundingActuality
public import TruthCore.Explanation.B2IndependentReason

@[expose] public section

namespace TruthCore.Results.Explanation.B2IndependentWarrant

/-- The exact actuality boundary of the quantified grounding route. -/
theorem groundingActuality : TruthCore.Explanation.B2GroundingActuality.Certificate :=
  TruthCore.Explanation.B2GroundingActuality.certificate

/-- The fixed full-record candidate reasons and separate causal interface. -/
theorem independentReasonControls : TruthCore.Explanation.B2IndependentReason.Controls :=
  TruthCore.Explanation.B2IndependentReason.controls

end TruthCore.Results.Explanation.B2IndependentWarrant
