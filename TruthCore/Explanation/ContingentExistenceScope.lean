module

public import TruthCore.Explanation.ContingentPSRProjection

/-!
# The contingent-existence scope actually used by the local PSR route

Analyst formulations, attribution deferred. The root-facing target is the local
contingent-existence token coverage `608a262d`, through the existing projection
`0879cb85`. Restrict the existing fact PSR to the image of the supplied existence
representation. No new ontology or explanation relation is introduced.

The controls test scope, not the truth or adequacy of the admitted explanations.
The first has an actually contingent explained bearer and an unrelated brute
event. The second keeps a brute contingent bearer alongside an explained detector
and a nonempty epistemic-support relation whose selected datum truth-tracks that
bearer's existence throughout the specified accessible worlds. This is not a
definition of knowledge, an empirical reliability finding, or a proof that this
model exhausts epistemically relevant possibilities.
-/

@[expose] public section

namespace TruthCore.Explanation.ContingentExistenceScope

open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.PSRSelfApplication
open TruthCore.German.Kant.CosmologicalInference (ContingentAt)

/-- The facts designated as the existence of some bearer. Membership is fixed by
the supplied `exist` representation, independently of whether a reason is admitted. -/
def ExistenceFacts {W B F : Type} (A : Arena W B F) (f : F) : Prop :=
  ∃ x, A.exist x = f

/-- The existing `RestrictedPSR` on the existence-image domain. This is coverage
of contingent *facts*; relating fact contingency to bearer contingency still
requires the existing truth-preservation part of the projection. -/
def ContingentExistencePSR {W B F : Type} (A : Arena W B F) (w : W) : Prop :=
  RestrictedPSR A w (ExistenceFacts A)

/-! ## Nonvacuous strict scope restriction -/

/-- Extend `ground false` by an independent Boolean coordinate and one event
fact. The first coordinate controls the existing choice bearer; the second
controls the new event. Preserve all original explanation edges and admit none
for the added event. -/
def scopeArena : Arena (Bool × Bool) GroundFact (GroundFact ⊕ Unit) where
  ontic := {
    frame := ⟨everywhere⟩
    ExistsAt := fun w x => (ground false).ontic.ExistsAt w.1 x
    Causes := fun w y x => (ground false).ontic.Causes w.1 y x }
  holds := fun w f => match f with
    | .inl f => (ground false).holds w.1 f
    | .inr _ => w.2 = false
  exist := Sum.inl
  explains := fun w r f => match r, f with
    | .inl r, .inl f => (ground false).explains w.1 r f
    | .inl _, .inr _ => False
    | .inr _, .inl _ => False
    | .inr _, .inr _ => False
  conjunct := fun g f => g = f

/-- The exact nonvacuous strictness certificate. The extra event and the choice
existence fact have different extensions, witnessed in both directions. The
fixed reason relation remains factive and contingently irreflexive, while no
adequacy or metaphysical-possibility claim is asserted. -/
def StrictScopeControl : Prop :=
  let A := scopeArena
  let w := (false, false)
  let e : GroundFact ⊕ Unit := .inr ()
  Coherent A ∧ Factive A ∧ IrreflexiveContingent A ∧
    ContingentAt A.ontic w .choice ∧
    Explained A w (A.exist .choice) ∧
    Contingent A w e ∧ ¬ Explained A w e ∧
    ¬ ExistenceFacts A e ∧
    (A.holds (true, false) e ∧ ¬ A.holds (true, false) (A.exist .choice)) ∧
    (A.holds (false, true) (A.exist .choice) ∧ ¬ A.holds (false, true) e) ∧
    ContingentExistencePSR A w ∧ ¬ ContingentPSR A w

/-! ## The narrow premise still excludes a brute contingent bearer -/

/-- Three worlds: the primitive bearer (`false`) exists at `a` and `b`; the
detector (`true`) exists only at `a`; neither exists at `c`. Thus the detector's
existence implies the same bearer's existence throughout this frame, whereas
the converse fails at `b`. -/
def primitiveHolds : Scene → Bool → Prop
  | .a, false => True
  | .a, true => True
  | .b, false => True
  | .b, true => False
  | .c, false => False
  | .c, true => False

/-- At `a` the primitive bearer is an admitted explanation and ordinary cause
of the detector. Nothing explains the primitive bearer's existence. Causes and
explanations are assigned the same finite edges only in this control; there is
no general identification or bridge between those two relations. -/
def primitiveArena : Arena Scene Bool Bool where
  ontic := {
    frame := ⟨everywhere⟩
    ExistsAt := primitiveHolds
    Causes := fun w r f => w = .a ∧ r = false ∧ f = true }
  holds := primitiveHolds
  exist := id
  explains := fun w r f => w = .a ∧ r = false ∧ f = true
  conjunct := fun g f => g = f

/-- The selected detector datum supports belief in the primitive bearer at the
actual world. The support assignment is stipulated; the certificate separately
checks its evidence truth and the frame-wide truth condition of the target. -/
def primitiveInquiry : Inquiry Scene Bool :=
  ⟨fun w e p => w = .a ∧ e = true ∧ p = false⟩

/-- A brute contingent bearer with a causally and explanatorily related detector
and an admitted true datum that entails that same bearer's existence throughout
the represented accessible worlds. This denies the narrowed coverage while
preserving a nonempty local explanatory and evidential practice. The conditional
truth-tracking property is not sufficient for knowledge and does not show that
the represented worlds cover all epistemically relevant alternatives. -/
def BruteBearerControl : Prop :=
  let A := primitiveArena
  let I := primitiveInquiry
  Coherent A ∧ Factive A ∧ IrreflexiveContingent A ∧ ReasonIndependent A ∧
    ContingentAt A.ontic .a false ∧
    ContingentAt A.ontic .a true ∧
    ¬ Explained A .a (A.exist false) ∧
    A.explains .a (A.exist false) (A.exist true) ∧
    A.ontic.Causes .a false true ∧
    I.supports .a (A.exist true) (A.exist false) ∧
    EvidenceTrue A I ∧
    (∀ v, Access A .a v → A.holds v (A.exist true) → A.holds v (A.exist false)) ∧
    ¬ ContingentExistencePSR A .a

end TruthCore.Explanation.ContingentExistenceScope
