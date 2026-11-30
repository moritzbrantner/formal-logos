module

public import TruthCore.Explanation.IntrinsicReasonBoundary
public import TruthCore.Explanation.FoundationalExistenceApplications

/-!
# Fixed full-record reasons and the B2 causal interface

Analyst structural controls, not metaphysical adequacy certificates. The three
states have truth profiles q & p, p without q, and neither. The target's
existence is p; the separately specified feature q is sufficient for p but
not equivalent to it. This excludes a copied label and truth-profile identity,
not every hidden presupposition of the target. The external bearer exists in
all three states. Changing the
CAUSE_2 field changes neither these profiles nor reason content, full-record
membership, or the stipulated directed grounding edge. Because no reason-side
predicate mentions `CausesIn`, the B2/BX2 switch is fixed by the vocabulary's
signature. The model's substantive content is the nonvacuity of the
strengthened reason profile with a contingent target and its
intrinsic/deletion contrasts, not a discriminating test of BX2. The admitted
token relation `ex` and the full `record` are specified separately and linked
by the same q-trigger and bearer tag by construction; the type does not
identify them.

`ActualRecord` proves actual truth and worldwise sufficiency of the entire
record. It supplies neither genuine explanatory direction nor metaphysical
adequacy. The self-borne variant is only a nature-TAGGED candidate whose q
feature varies across worlds: it is not an existence-independent essence.
The deletion control removes admitted reasons without changing truth; calling
that a real brute fact still requires the intended explanation interpretation.
-/

@[expose] public section

namespace TruthCore.Explanation.B2IndependentReason

open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Causality.FirstMoverNecessity (ContingentHasDistinctEsseCause groundProfile)
open TruthCore.Causality.BruteFoundationBoundary (EveryContingentGroundedAt)
open TruthCore.German.Kant.CosmologicalInference (ContingentAt)
open TruthCore.Explanation.ExistencePSR (Reason ExistenceFact Sound)
open TruthCore.Explanation.BruteContingencyParity
open TruthCore.Explanation.FoundationalExistenceApplications (SomeExternalReasonAvailable)
open TruthCore.Explanation.IntrinsicReasonBoundary

inductive State where
  | both | targetOnly | neither
  deriving DecidableEq

def targetPresent : State → Prop
  | .both | .targetOnly => True
  | .neither => False

def contentHolds (w : State) : Prop := w = .both

/-- `false` is the always-existing external bearer; `true` is the target. -/
def existsAt (w : State) (x : Bool) : Prop := x = false ∨ targetPresent w

/-- Only the CAUSE_2 field varies. Efficient causes and strict giving remain
empty, so no identification between those senses is made. -/
def frame (causal : Bool) : CausalityFrame State Bool Unit Unit where
  history := ⟨⟨⟨fun _ _ => True⟩, existsAt, fun _ _ _ => False⟩,
    fun w x _ => existsAt w x, ()⟩
  GivesAt := fun _ _ _ _ => False
  CausesIn := fun c x _ => causal = true ∧ c = false ∧ x = true
  MovesIn := fun _ _ _ => False
  DependsForBeing := fun _ _ => False
  PriorSimply := fun _ _ => False
  esse := ()

def ingredient (self : Bool) : Item Bool Unit Unit :=
  if self then .inr (.nature true ()) else .inr (.external false ())

/-- A full singleton contributor record, with its empty enabler set retained. -/
def record (self : Bool) : Groups (Item Bool Unit Unit) Unit where
  contributors := fun _ => {ingredient self}
  enablers := fun _ => ∅
  effect := fun _ => positive true
  admitted := fun _ => True

/-- Fixed content assignment, independent of every causal field. -/
def holds (w : State) : Item Bool Unit Unit → Prop
  | .inl (.fact x) => existsAt w x
  | .inr (.nature x _) => x = true ∧ contentHolds w
  | .inr (.external x _) => x = false ∧ contentHolds w
  | .inr (.global _) => False

def token (self : Bool) : Reason Bool :=
  if self then .intrinsic true else .circumstance false

/-- Admission follows the fixed q-content, not an esse-causal predicate or p. -/
def ex (self : Bool) (w : State) (r : Reason Bool) : ExistenceFact Bool → Prop
  | .fact x => x = true ∧ r = token self ∧ contentHolds w

def model (causal self : Bool) := reasonModel (frame causal) (ex self)

/-- A fixed one-way candidate ground, present when its q-content obtains. -/
def grounds (w : State) (c x : Bool) : Prop :=
  contentHolds w ∧ c = false ∧ x = true

private theorem member (self : Bool) (i : Item Bool Unit Unit) :
    i ∈ (record self).members () ↔ i = ingredient self := by
  change (i = ingredient self ∨ False) ↔ i = ingredient self
  exact ⟨fun h => h.elim id False.elim, Or.inl⟩

private theorem ingredientTruth (self : Bool) (w : State) :
    holds w (ingredient self) ↔ contentHolds w := by
  cases self <;> exact ⟨And.right, fun h => ⟨rfl, h⟩⟩

private theorem contingency (causal : Bool) (x : Bool) :
    ContingentAt (frame causal).history.ontic .both x ↔ x = true := by
  constructor
  · intro h
    cases x with
    | false =>
      obtain ⟨_, v, _, habs⟩ := h
      exact (habs (Or.inl rfl)).elim
    | true => rfl
  · rintro rfl
    refine ⟨Or.inr trivial, .neither, trivial, ?_⟩
    rintro (h | h)
    · cases h
    · exact h

/-- The same full record is actual and worldwise sufficient in either
causal interpretation and under either bearer tag. -/
theorem actualRecord (causal self : Bool) :
    ActualRecord (frame causal).history.ontic (record self) holds .both true () := by
  refine ⟨trivial, rfl, ⟨ingredient self, (member self _).mpr rfl⟩, ?_,
    Or.inr trivial, ?_⟩
  · intro i hi
    rw [(member self i).mp hi]
    exact (ingredientTruth self .both).mpr rfl
  · intro v _ hv
    have hq := (ingredientTruth self v).mp (hv _ ((member self _).mpr rfl))
    cases hq
    exact Or.inr trivial

/-- q is a strict sufficient condition for p. In particular the full record
is not the positive existence-fact label, and p is true without q elsewhere. -/
theorem contentBoundary (self : Bool) :
    (∀ w, contentHolds w → existsAt w true) ∧
    existsAt .targetOnly true ∧ ¬ contentHolds .targetOnly ∧
    ¬ existsAt .neither true ∧
    (positive true : Item Bool Unit Unit) ∉ (record self).members () := by
  refine ⟨?_, Or.inr trivial, ?_, ?_, ?_⟩
  · intro w h
    cases h
    exact Or.inr trivial
  · intro h
    cases h
  · rintro (h | h)
    · cases h
    · exact h
  · intro h
    have heq := (member self _).mp h
    cases self <;> cases heq

theorem soundAndCoverage (causal self : Bool) :
    Sound (model causal self) ∧
    NoBruteContingentExistenceAt (model causal self) .both := by
  constructor
  · intro w x r ⟨hx, _, hw⟩
    cases hx
    cases hw
    exact Or.inr trivial
  · intro x hx
    have heq := (contingency causal x).mp hx
    exact ⟨token self, heq, rfl, rfl⟩

theorem externalAndGrounded (causal : Bool) :
    ContingentExistenceNotSelfExplained (model causal false) .both ∧
    SomeExternalReasonAvailable (model causal false) .both ∧
    EveryContingentGroundedAt (groundProfile (frame causal) (fun _ => True) grounds) .both ∧
    (∀ w c x, grounds w c x →
      (frame causal).history.ontic.ExistsAt w c ∧
      (frame causal).history.ontic.ExistsAt w x ∧ c ≠ x) := by
  have hExternal : ContingentExistenceNotSelfExplained (model causal false) .both := by
    intro x r _ ⟨hx, hr, _⟩
    cases hx
    cases hr
    decide
  refine ⟨hExternal, ?_, ?_, ?_⟩
  · exact FoundationalExistenceApplications.externalAvailableOfNoSelfExplanation _ _ hExternal
  · intro x _ _ hx
    have heq := (contingency causal x).mp hx
    exact ⟨false, trivial, Or.inl rfl, rfl, rfl, heq⟩
  · rintro w c x ⟨hw, hc, hx⟩
    cases hw
    cases hc
    cases hx
    exact ⟨Or.inl rfl, Or.inr trivial, by decide⟩

/-- Independent causal switching settles B2 and BX2 without changing reasons,
actuality, sufficient-record content, externality, or grounds. The switch is
fixed by the signatures: no reason-side predicate mentions `CausesIn`. -/
theorem causalBoundary (causal : Bool) :
    (ContingentHasDistinctEsseCause (frame causal) .both ↔ causal = true) ∧
    (ExistenceReasonSourceCausesEsse (frame causal) (model causal false) .both ↔
      causal = true) := by
  constructor
  · constructor
    · intro h
      obtain ⟨c, _, hc⟩ := h true ((contingency causal true).mpr rfl)
      exact hc.1
    · intro h x hx
      exact ⟨false, by rw [(contingency causal x).mp hx]; decide,
        h, rfl, (contingency causal x).mp hx⟩
  · constructor
    · intro h
      exact (h true (.circumstance false) ((contingency causal true).mpr rfl)
        ⟨rfl, rfl, rfl⟩ (by decide)).1
    · intro h x r _ ⟨hx, hr, _⟩ _
      cases hx
      cases hr
      exact ⟨h, rfl, rfl⟩

/-- The self-borne candidate remains sufficient but supplies no external
reason. Its varying feature is not an unconditionally available essence. -/
theorem intrinsicBoundary (causal : Bool) :
    IntrinsicOnlyRecord (frame causal).history.ontic (record true) holds .both true ∧
    ¬ ContingentExistenceNotSelfExplained (model causal true) .both ∧
    ¬ SomeExternalReasonAvailable (model causal true) .both := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(), actualRecord causal true, ⟨(), (member true _).mpr rfl⟩, ?_⟩
    intro i hi
    exact ⟨(), (member true i).mp hi⟩
  · intro h
    exact h true (.intrinsic true) ((contingency causal true).mpr rfl)
      ⟨rfl, rfl, rfl⟩ rfl
  · intro h
    obtain ⟨r, hr, hne⟩ := h true ((contingency causal true).mpr rfl)
      ⟨.intrinsic true, rfl, rfl, rfl⟩
    cases hr.2.1
    exact hne rfl

/-- Deleting reason admission preserves the ontology, even when B2 holds.
This is absence of a represented token, not an adequacy verdict. -/
theorem deletionBoundary (causal : Bool) :
    Sound (reasonModel (frame causal) (fun _ _ _ => False)) ∧
    ¬ NoBruteContingentExistenceAt (reasonModel (frame causal) (fun _ _ _ => False)) .both := by
  refine ⟨fun _ _ _ h => h.elim, ?_⟩
  intro h
  obtain ⟨_, hr⟩ := h true ((contingency causal true).mpr rfl)
  exact hr

/-- CAUSE_2 alone supplies neither the efficient-cause sense nor the strict
world/moment giving sense. Their separate bridges have not been assumed. -/
theorem modeBoundary :
    ContingentHasDistinctEsseCause (frame true) .both ∧
    (∀ w c x, ¬ (frame true).history.ontic.Causes w c x) ∧
    (∀ w c x t, ¬ (frame true).GivesAt w c x t) := by
  exact ⟨((causalBoundary true).1).mpr rfl, fun _ _ _ h => h, fun _ _ _ _ h => h⟩

/-- One registration target retaining the actual record, candidate token,
modal direction, target contingency, actual grounds, bridge switch, intrinsic
candidate, reason deletion and distinct causal-mode boundaries together. -/
def Controls : Prop :=
  (model false false = model true false) ∧
  (∀ causal self,
    ActualRecord (frame causal).history.ontic (record self) holds .both true () ∧
    Sound (model causal self) ∧
    NoBruteContingentExistenceAt (model causal self) .both) ∧
  (∀ self,
    (∀ w, contentHolds w → existsAt w true) ∧
    existsAt .targetOnly true ∧ ¬ contentHolds .targetOnly ∧
    ¬ existsAt .neither true ∧
    (positive true : Item Bool Unit Unit) ∉ (record self).members ()) ∧
  (∀ causal,
    ContingentAt (frame causal).history.ontic .both true ∧
    ContingentExistenceNotSelfExplained (model causal false) .both ∧
    SomeExternalReasonAvailable (model causal false) .both ∧
    EveryContingentGroundedAt (groundProfile (frame causal) (fun _ => True) grounds) .both ∧
    (∀ w c x, grounds w c x →
      (frame causal).history.ontic.ExistsAt w c ∧
      (frame causal).history.ontic.ExistsAt w x ∧ c ≠ x)) ∧
  (∀ causal,
    (ContingentHasDistinctEsseCause (frame causal) .both ↔ causal = true) ∧
    (ExistenceReasonSourceCausesEsse (frame causal) (model causal false) .both ↔
      causal = true)) ∧
  (∀ causal,
    IntrinsicOnlyRecord (frame causal).history.ontic (record true) holds .both true ∧
    ¬ ContingentExistenceNotSelfExplained (model causal true) .both ∧
    ¬ SomeExternalReasonAvailable (model causal true) .both) ∧
  (∀ causal,
    Sound (reasonModel (frame causal) (fun _ _ _ => False)) ∧
    ¬ NoBruteContingentExistenceAt (reasonModel (frame causal) (fun _ _ _ => False)) .both) ∧
  (ContingentHasDistinctEsseCause (frame true) .both ∧
    (∀ w c x, ¬ (frame true).history.ontic.Causes w c x) ∧
    (∀ w c x t, ¬ (frame true).GivesAt w c x t))

theorem controls : Controls :=
  ⟨rfl, fun causal self => ⟨actualRecord causal self, soundAndCoverage causal self⟩,
    contentBoundary,
    fun causal => ⟨(contingency causal true).mpr rfl, externalAndGrounded causal⟩,
    causalBoundary, intrinsicBoundary, deletionBoundary, modeBoundary⟩

end TruthCore.Explanation.B2IndependentReason
