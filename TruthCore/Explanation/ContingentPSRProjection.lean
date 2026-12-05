module

public import TruthCore.Explanation.BruteContingencyParity

/-!
Projection of the contingent-proposition PSR onto the actual existence facts
of contingent beings. Compare Pruss, *Leibnizian Cosmological Arguments*,
§2.1 (scope) and §2.3.2.3 (actual explanation, without insisting on the best
kind). The projection is an analyst formulation about the existing #755 arena
and #312 token vocabulary. Both use the arena's unchanged ontology.
-/

@[expose] public section

namespace TruthCore.Explanation.ContingentPSRProjection

open TruthCore.Explanation.BruteContingencyParity (NoBruteContingentExistenceAt)
open TruthCore.Explanation.ExistencePSR (ExistenceFact Model Reason)
open TruthCore.Explanation.PSRStrength
open TruthCore.German.Kant.CosmologicalInference (ContingentAt)

/-- The selected existence label is true at `w` when the being exists there,
and cannot be true at an accessible world where the being is absent. These
are the directions needed to preserve contingency of a positive existence fact. -/
def ExistenceTruthPreservedAt {W B F : Type} (A : Arena W B F) (w : W) : Prop :=
  (∀ x, A.ontic.ExistsAt w x → A.holds w (A.exist x)) ∧
  (∀ x v, Access A w v → A.holds v (A.exist x) → A.ontic.ExistsAt v x)

/-- On one fixed token relation, an explained existence proposition for a
being contingent at `w` has a token for that being's existence at `w`. This
asserts coverage of explained targets, with no identity claim about explanans
and token contents. -/
def ExistenceReasonTransferredAt {W B F : Type} (A : Arena W B F)
    (tokens : W → Reason B → ExistenceFact B → Prop) (w : W) : Prop :=
  ∀ x, ContingentAt A.ontic w x → Explained A w (A.exist x) → ∃ r, tokens w r (.fact x)

/-- The projection requires both preservation of the fact's contingency and
coverage by the separate token relation. -/
def ExistenceProjectionAt {W B F : Type} (A : Arena W B F)
    (tokens : W → Reason B → ExistenceFact B → Prop) (w : W) : Prop :=
  ExistenceTruthPreservedAt A w ∧ ExistenceReasonTransferredAt A tokens w

/-- One specified token assignment for the existing `ground false` arena. The
admitted token is about its necessary bearer and targets its contingent choice. -/
def groundTokens : Bool → Reason GroundFact → ExistenceFact GroundFact → Prop :=
  fun w r f => w = false ∧ r = .circumstance .ground ∧ f = .fact .choice

/-- Change only the #312 tokens in `ground false` with the fact arena and
world fixed. On the empty assignment the projection fails, even though the
contingent-fact PSR holds at every world and the existence label is coherent.
With the specified assignment, the projection and the local token PSR hold.
These are claims about the existing finite interpretation. -/
def TokenTransferControl : Prop :=
  let A := ground false
  (∀ w, ContingentPSR A w) ∧ Coherent A ∧ ContingentAt A.ontic false .choice ∧
  ¬ ExistenceReasonTransferredAt A (fun _ _ _ => False) false ∧
  ¬ NoBruteContingentExistenceAt ⟨A.ontic, fun _ _ _ => False⟩ false ∧
  ExistenceProjectionAt A groundTokens false ∧
  NoBruteContingentExistenceAt ⟨A.ontic, groundTokens⟩ false

end TruthCore.Explanation.ContingentPSRProjection
