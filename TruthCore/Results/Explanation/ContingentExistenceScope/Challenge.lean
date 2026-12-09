import TruthCore.Explanation.ContingentExistenceScope

namespace TruthCore.Results.Explanation.ContingentExistenceScope

open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ContingentExistenceScope
open TruthCore.Explanation.ContingentPSRProjection
open TruthCore.Explanation.BruteContingencyParity (NoBruteContingentExistenceAt)
open TruthCore.Explanation.ExistencePSR (ExistenceFact Reason)

theorem contingentExistenceOfContingentPSR {W B F : Type} (A : Arena W B F)
    (w : W) (hPSR : ContingentPSR A w) : ContingentExistencePSR A w := by
  sorry

theorem contingentExistenceOfExistencePSR {W B F : Type} (A : Arena W B F)
    (w : W) (hPSR : ExistencePSR A w) (hCoherent : Coherent A) :
    ContingentExistencePSR A w := by
  sorry

theorem localExistenceOfContingentExistence {W B F : Type} (A : Arena W B F)
    (tokens : W → Reason B → ExistenceFact B → Prop) (w : W)
    (hPSR : ContingentExistencePSR A w)
    (hProjection : ExistenceProjectionAt A tokens w) :
    NoBruteContingentExistenceAt ⟨A.ontic, tokens⟩ w := by
  sorry

theorem strictScopeControl : StrictScopeControl := by
  sorry

theorem bruteBearerControl : BruteBearerControl := by
  sorry

end TruthCore.Results.Explanation.ContingentExistenceScope
