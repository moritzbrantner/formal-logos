import TruthCore.Explanation.ContingentPSRProjection
import TruthCore.Results.Explanation.PSRStrength.Solution

namespace TruthCore.Results.Explanation.ContingentPSRProjection

open TruthCore.Explanation.BruteContingencyParity (NoBruteContingentExistenceAt)
open TruthCore.Explanation.ContingentPSRProjection
open TruthCore.Explanation.ExistencePSR (ExistenceFact Reason)
open TruthCore.Explanation.PSRStrength
open TruthCore.German.Kant.CosmologicalInference (ContingentAt)

/-- Apply the propositional PSR to the existence fact, then use the explicit
coverage bridge at the same actual world and for the same being. -/
theorem localExistenceOfContingentFacts {W B F : Type} (A : Arena W B F)
    (tokens : W → Reason B → ExistenceFact B → Prop) (w : W)
    (hPSR : ContingentPSR A w) (hProjection : ExistenceProjectionAt A tokens w) :
    NoBruteContingentExistenceAt ⟨A.ontic, tokens⟩ w := by
  sorry

/-- Same `ground false` arena on both sides. The reason-token assignment is the
only change; no claim about metaphysical bruteness follows. -/
theorem tokenTransferControl : TokenTransferControl := by
  sorry

end TruthCore.Results.Explanation.ContingentPSRProjection
