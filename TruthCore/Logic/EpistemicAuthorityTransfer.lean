module

public import TruthCore.Logic.EpistemicAuthority

/-!
# Explicit passages from ordinary-role to preference-independent reasons (#1376)

Analyst formulations; attribution deferred. Disambiguation `339c6bf8`
separates the ordinary-role sense of "there are epistemic reasons"
(`EpistemicRole`, through `OrdinaryInstance`) from the preference-independent
sense (`IndependentInstance`). The two existentials differ only in the clause
`∀ d, f.force a r t d`, force at every supplied preference alternative.

An argument that passes from the first sense to the second needs a premise
that relates them. The propositions below state such relations pointwise, as
conditionals from one sense to the other, so a route can name the passage it
uses instead of treating the target existential as a relation between senses:

* `ActualForceTransfer`: an ordinary-role reason for a belief that has force
  at its subject's actual preference is preference independent. It keeps the
  actual-force antecedent; it says nothing about reasons without actual force.
* `OrdinaryTransfer`: every ordinary-role instance is preference independent.
* `GoalRelativeIndependenceCriterion aims`: an instance is preference
  independent exactly when it is an ordinary-role instance and every supplied
  preference satisfies `aims`.

None of these is asserted. Each can fail (see the controls in the results
module), and none relates the shared comparison `Frame` to a meaning: `Frame`
is the dictionary in which all three senses are stated.
-/

@[expose] public section

namespace TruthCore.Logic.EpistemicAuthorityTransfer

open TruthCore.Logic.EpistemicReasons
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.EpistemicAuthority

/-- Restricted passage from the ordinary-role sense to the
preference-independent sense: for belief attitudes, an attributed ordinary-role
reason with force at its subject's actual preference has force at every
supplied preference. -/
def ActualForceTransfer (f : Frame) : Prop :=
  ∀ a r p, OrdinaryInstance f a r (f.believe p) →
    f.force a r (f.believe p) (f.actualPreference a) →
    IndependentInstance f a r (f.believe p)

/-- Unrestricted passage: every attributed ordinary-role instance, for any
attitude, is preference independent. -/
def OrdinaryTransfer (f : Frame) : Prop :=
  ∀ a r t, OrdinaryInstance f a r t → IndependentInstance f a r t

/-- Goal-relative criterion relating the two senses: an instance is preference
independent exactly when it is an ordinary-role instance and every supplied
preference satisfies the supplied aim. -/
def GoalRelativeIndependenceCriterion (f : Frame) (aims : f.Preference → Prop) : Prop :=
  ∀ a r t, IndependentInstance f a r t ↔ (OrdinaryInstance f a r t ∧ ∀ d, aims d)

/-- A frame with the independent evidence profile in which a consideration that
is not an attributed reason (reassurance) has force for the even answer only at
the comfort preference. The ordinary count reason keeps force everywhere. -/
def mixedForce : Frame :=
  { independent with
      force := fun _ r t d =>
        (r = .count ∧ t = .even) ∨ (r = .reassurance ∧ t = .even ∧ d = .comfort) }

/-- Finite controls (analyst interpretations, not actual normative facts):
(1) `goalRelative` has the actual-force concession and an ordinary reason but
fails the restricted transfer and the target; (2) `forceless` has the
restricted transfer (vacuously) without the concession or the target;
(3) `independent` has the concession, the restricted transfer and the target;
(4) `mixedForce` has the restricted transfer but not belief answerability, so
answerability is strictly stronger than the transfer it yields; (5)
`goalRelative` with the accuracy aim has goal-relative force and an ordinary
reason but fails the unrestricted transfer, the constitutive aim and the
target; (6) `goalRelative` with the all-preferences aim has the constitutive
aim but not goal-relative force, the unrestricted transfer or the
goal-relative independence criterion; (7) `remaining`
has the unrestricted transfer (vacuously) but no ordinary reason and no target;
(8) `independent` with the all-preferences aim has goal-relative force, the
constitutive aim, the unrestricted transfer, an ordinary reason and the target. -/
def TransferControls : Prop :=
  (ActualForceConcession goalRelative ∧ SomeOrdinaryReason goalRelative ∧
    ¬ ActualForceTransfer goalRelative ∧ ¬ SomePreferenceIndependentReason goalRelative) ∧
  (ActualForceTransfer forceless ∧ ¬ ActualForceConcession forceless ∧
    ¬ SomePreferenceIndependentReason forceless) ∧
  (ActualForceConcession independent ∧ ActualForceTransfer independent ∧
    SomePreferenceIndependentReason independent) ∧
  (ActualForceTransfer mixedForce ∧ ¬ BeliefAnswerability mixedForce) ∧
  (GoalRelativeForce goalRelative accuracyAim ∧ SomeOrdinaryReason goalRelative ∧
    ¬ ConstitutiveAim goalRelative accuracyAim ∧ ¬ OrdinaryTransfer goalRelative ∧
    ¬ SomePreferenceIndependentReason goalRelative) ∧
  (ConstitutiveAim goalRelative allAim ∧ ¬ GoalRelativeForce goalRelative allAim ∧
    ¬ OrdinaryTransfer goalRelative ∧
    ¬ GoalRelativeIndependenceCriterion goalRelative allAim) ∧
  (OrdinaryTransfer remaining ∧ ¬ SomeOrdinaryReason remaining ∧
    ¬ SomePreferenceIndependentReason remaining) ∧
  (GoalRelativeForce independent allAim ∧ ConstitutiveAim independent allAim ∧
    OrdinaryTransfer independent ∧ SomeOrdinaryReason independent ∧
    SomePreferenceIndependentReason independent)

end TruthCore.Logic.EpistemicAuthorityTransfer
