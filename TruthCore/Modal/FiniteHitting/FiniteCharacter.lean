module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import TruthCore.Modal.FiniteHitting.Vocabulary

/-! # Finite character of admissible profile sets (#484, targets 2 and 3)
Analyst formulations; attribution deferred. Same arena as #561: admissible
complete existence profiles `S ⊆ I → Bool` with the Mathlib product of
discrete Bool spaces, rigid candidates and universal accessibility on `S`.
Closedness of `S` is an OPEN modal policy, never inferred from a frame,
from finite omission or from a finitely written sentence. Nothing here says
which profiles are metaphysically possible. Finite character is relative to
the chosen coordinates (presence of roster candidates); it is not Tukey's
finite character of a family of sets. #561's `CompactLaws` uses genuine
`IsCompact`; `ClosedIffCompact` and `ClosedIffFiniteCharacter` show that in
this arena the two coincide with finite character. -/

@[expose] public section
namespace TruthCore.Modal.FiniteHitting.FiniteCharacter
open TruthCore.Modal.FiniteHitting

/-- The completely empty profile: no candidate concretely present. For
`I = ℕ` it is definitionally the existing `LimitAdmission.falseProfile`. -/
def emptyProfile (I : Type) : I → Bool := fun _ => false

/-- A finite impossibility certificate for the complete profile `v`: a finite
list of candidates such that every admissible profile differs from `v` at
some candidate of the list (which one may depend on the profile). The
certificate is about coordinates of profiles, not about the length of any
sentence describing `S`. -/
def FiniteCertificate {I : Type} (S : Set (I → Bool)) (v : I → Bool) : Prop :=
  ∃ xs : List I, ∀ u ∈ S, ∃ x ∈ xs, u x ≠ v x

/-- Finite character: every complete profile outside `S` has a finite
impossibility certificate. -/
def HasFiniteCharacter {I : Type} (S : Set (I → Bool)) : Prop :=
  ∀ v, v ∉ S → FiniteCertificate S v

/-- Target 2: in the product topology closedness is exactly finite character. -/
def ClosedIffFiniteCharacter : Prop :=
  ∀ (I : Type) (S : Set (I → Bool)), IsClosed S ↔ HasFiniteCharacter S

/-- In this compact ambient product, closedness coincides with the #561
compactness premise K, so the two are one policy here, not two. -/
def ClosedIffCompact : Prop :=
  ∀ (I : Type) (S : Set (I → Bool)), IsClosed S ↔ IsCompact S

/-- A finite certificate against the empty profile is the same as a finite
hitting list (a finite necessary disjunction), and both are the failure of
finite joint omission. -/
def EmptyCertificate : Prop :=
  ∀ (I : Type) (S : Set (I → Bool)),
    (FiniteCertificate S (emptyProfile I) ↔ Hitting (profilePresent S)) ∧
    (Hitting (profilePresent S) ↔ ¬ FiniteOmission (profilePresent S))

/-- Target 3: closed admissibility plus finite joint omission admits the
empty profile. Both inputs are explicit hypotheses. -/
def EmptyAdmission : Prop :=
  ∀ (I : Type) (S : Set (I → Bool)),
    IsClosed S → FiniteOmission (profilePresent S) → emptyProfile I ∈ S

/-- Over a finite candidate type every admissible set has finite character;
the premise only bites over an infinite candidate type. -/
def FiniteDomain : Prop :=
  ∀ (I : Type) [Finite I] (S : Set (I → Bool)), HasFiniteCharacter S

/-- Omission controls for `EmptyAdmission`:
(1) drop closedness: the existing tail worlds have finite joint omission and
    omit the empty profile;
(2) drop finite omission: the closed singleton of the full profile;
(3) a finitely written condition ("some candidate is present") over `ℕ` has
    finite joint omission, omits the empty profile and lacks finite character. -/
def Controls : Prop :=
  (FiniteOmission (profilePresent TruthCore.Logic.LimitAdmission.tailWorlds) ∧
    emptyProfile ℕ ∉ TruthCore.Logic.LimitAdmission.tailWorlds ∧
    ¬ IsClosed TruthCore.Logic.LimitAdmission.tailWorlds ∧
    ¬ HasFiniteCharacter TruthCore.Logic.LimitAdmission.tailWorlds) ∧
  (IsClosed ({fun _ => true} : Set (Unit → Bool)) ∧
    ¬ FiniteOmission (profilePresent ({fun _ => true} : Set (Unit → Bool))) ∧
    emptyProfile Unit ∉ ({fun _ => true} : Set (Unit → Bool))) ∧
  (FiniteOmission (profilePresent {v : ℕ → Bool | ∃ x, v x = true}) ∧
    emptyProfile ℕ ∉ {v : ℕ → Bool | ∃ x, v x = true} ∧
    ¬ HasFiniteCharacter {v : ℕ → Bool | ∃ x, v x = true})

/-- Full #484 targets 2–3 certificate. The last conjunct is the existing #486
`ModalTransfer` (closed admission over the tail worlds), recovered here as a
special case of `EmptyAdmission` rather than kept as a parallel law. -/
def Package : Prop :=
  ClosedIffFiniteCharacter ∧ ClosedIffCompact ∧ EmptyCertificate ∧
  EmptyAdmission ∧ FiniteDomain ∧ Controls ∧
  TruthCore.Logic.LimitAdmission.ModalTransfer

end TruthCore.Modal.FiniteHitting.FiniteCharacter
