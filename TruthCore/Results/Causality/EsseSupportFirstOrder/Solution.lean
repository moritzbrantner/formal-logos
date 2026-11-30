module

public import TruthCore.Causality.EsseSupportFirstOrder

@[expose] public section

namespace TruthCore.Results.Causality.EsseSupportFirstOrder
open TruthCore.Causality.EsseSupportFirstOrder

/-- Composes the adequacy lemma, the two independence certificates, the finite
strict-order lemma, the compactness-based non-axiomatizability theorem and
the bounded-depth theorem and the successor-chain local-finiteness witness. -/
theorem boundary : SupportPremiseFirstOrderBoundary :=
  ⟨fun _ _ m supportsEsse w₀ => wellFoundedPresentEsseSupport_iff m supportsEsse w₀,
    source_independent_irrefl, source_independent_strict,
    fun M _ _ _ h => finite_strict_model_source M h,
    not_axiomatizable_wellFounded,
    fun T hT => entails_wellFounded_implies_bounded_depth T hT,
    succ_locally_finite_not_wellFounded⟩

end TruthCore.Results.Causality.EsseSupportFirstOrder
