module

public import TruthCore.Logic.EpistemicCredentialing
public import TruthCore.Logic.EpistemicReasonBearer

/-!
Analyst comparison, attribution deferred. Which member of the credential
bundle (97736a08) must give way when the same belief and warrant data also
meet the two support assumptions of b3ddb7c4 (0e2bbd59, 6b4e3331)?

`joint` identifies the carriers: the reliability frame's subjects, contents,
acceptance, warrant and truth are literally those of the credential frame
and its data. Only the basis roster and its assessment relations are added.
The basis type is not mapped to the frame's considerations; that a surviving
basis and the consideration presenting the resulting reason coincide is not
assumed. No actual epistemic priority, credential or warrant is established.
-/

@[expose] public section

namespace TruthCore.Logic.CredentialPriority

open TruthCore.Logic.EpistemicReasons
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.EpistemicCredentialing
open TruthCore.Logic.EpistemicUnderminers
open TruthCore.Logic.EpistemicReasonBearer
open TruthCore.Logic.GlobalThesisBoundaries

/-- The basis roster and its assessment relations added to a credential
frame. Nothing about subjects, contents, belief or warrant is new. -/
structure BasisData (f : Frame) where
  Basis : Type
  supports : f.Agent → Basis → f.Content → Prop
  undercuts : f.Agent → Basis → Prop
  assessesLow : f.Agent → Basis → Prop
  cannotAssess : f.Agent → Basis → Prop

/-- Carrier identification: acceptance is the credential data's belief and
warrant is its warrant predicate, for the same subjects and contents. -/
abbrev joint (f : Frame) (d : CredentialData f) (b : BasisData f) : ReliabilityFrame where
  Agent := f.Agent
  Content := f.Content
  Basis := b.Basis
  accepts := d.believes
  assessesLow := b.assessesLow
  cannotAssess := b.cannotAssess
  supports := b.supports
  undercuts := b.undercuts
  warranted := d.warranted
  holds := f.Holds

/-- Some active reason instance has a credential for which the same subject
has at least one attributed belief reason, and no attributed reason for that
credential is related to the instance by the supplied priority relation.
The reason for the credential exists; only its priority fails. -/
def CredentialWithoutPriorReason (f : Frame) (d : CredentialData f) : Prop :=
  ∃ a x c, Active f a x ∧ Credential f d a x c ∧ (∃ s, Active f a (s, c)) ∧
    ∀ s, Active f a (s, c) → ¬ d.prior a (s, c) x

/-- One basis supporting every content, never undercut or assessed. -/
def openBasis (f : Frame) : BasisData f where
  Basis := Unit
  supports := fun _ _ _ => True
  undercuts := fun _ _ => False
  assessesLow := fun _ _ => False
  cannotAssess := fun _ _ => False

/-- One subject and one consideration, which presents a reason for every
content. A structural surrogate, not an account of actual grounds. -/
def directFrame : Frame where
  Agent := Unit
  Consideration := Unit
  Content := Bool
  Attitude := Bool
  Preference := Unit
  about := id
  believe := id
  beliefAbout := fun _ => rfl
  Reason := fun _ _ => True
  CountsAsReason := fun _ _ _ => True
  assessable := fun _ => True
  applies := fun _ _ _ => True
  favors := fun _ _ _ => True
  Holds := fun _ => True
  produces := fun _ _ _ => False
  rewards := fun _ _ _ => False
  force := fun _ _ _ _ => False
  actualPreference := fun _ => ()

/-- Every content believed and warranted; `true` certifies every reason
instance, including the instance of its own reason; the priority relation is
empty. This says nothing about temporal order. -/
def directData : CredentialData directFrame where
  believes := fun _ _ => True
  warranted := fun _ _ => True
  certifies := fun _ c _ => c = true
  prior := fun _ _ _ => False

/-- Two diagnostics on the same carrier identification. First, no basis data
lets the earlier flat C, not-T, W profile (`flatData`, in 1583ce3d) meet both
support assumptions: its warranted belief in `rain` has no reason. Second,
the direct profile meets the six epistemic premises, lacks prior transfer,
and has a credential certifying both a first-order instance and the instance
of its own reason. Stipulated interpretations only. -/
def CredentialPriorityControls : Prop :=
  (∀ b : BasisData goalRelative,
    ¬ (AcceptedWarrantNeedsBasis (joint goalRelative flatData b) ∧
      SurvivingBasisGivesReason (joint goalRelative flatData b) goalRelative.Reason)) ∧
  (SomeJustifiedBelief directData.believes directData.warranted ∧
    AcceptedWarrantNeedsBasis (joint directFrame directData (openBasis directFrame)) ∧
    SurvivingBasisGivesReason (joint directFrame directData (openBasis directFrame))
      directFrame.Reason ∧
    ConsiderationPresentation directFrame ∧ UniversalCredential directFrame directData ∧
    CredentialWellFounded directFrame directData ∧
    ¬ PriorCredentialReason directFrame directData ∧
    CredentialWithoutPriorReason directFrame directData ∧
    Credential directFrame directData () ((), false) true ∧
    Credential directFrame directData () ((), true) true)

end TruthCore.Logic.CredentialPriority
