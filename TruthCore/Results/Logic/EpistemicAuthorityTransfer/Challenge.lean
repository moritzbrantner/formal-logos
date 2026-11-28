import TruthCore.Logic.EpistemicAuthorityTransfer

/-!
# Explicit sense passages for the two epistemic-authority routes (#1376)

The two routes to `SomePreferenceIndependentReason` retained as lemmas in
`TruthCore.Results.Logic.EpistemicAuthority` (`authorityFromAnswerability`,
`constitutiveAimAuthority`) are decomposed here so that each passage from the
ordinary-role sense to the preference-independent sense is a named premise:

* answerability yields the restricted transfer (`answerabilityTransfer`), and
  the actual-force concession with that transfer yields the target
  (`authorityFromActualForceTransfer`);
* goal-relative force yields the independence criterion
  (`goalRelativeIndependence`); with universal aim satisfaction it yields the
  unrestricted transfer (`constitutiveAimTransfer`), and an ordinary-role
  reason with that transfer yields the target (`authorityFromOrdinaryTransfer`).

Analyst formulations; attribution deferred. No theorem here establishes any
premise.
-/

namespace TruthCore.Results.Logic.EpistemicAuthorityTransfer

open TruthCore.Logic.EpistemicReasons
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.EpistemicAuthority
open TruthCore.Logic.EpistemicAuthorityTransfer

/-- Belief answerability yields the restricted passage from the ordinary-role
sense to the preference-independent sense: actual force carries over to every
supplied preference. -/
theorem answerabilityTransfer (f : Frame)
    (hAnswer : BeliefAnswerability f) :
    ActualForceTransfer f := by
  sorry

/-- The actual-force concession and the restricted transfer give a
preference-independent reason for the conceded belief. -/
theorem authorityFromActualForceTransfer (f : Frame)
    (hConcession : ActualForceConcession f)
    (hTransfer : ActualForceTransfer f) :
    SomePreferenceIndependentReason f := by
  sorry

/-- Under goal-relative force, preference independence is ordinary-role
status plus satisfaction of the aim by every supplied preference. -/
theorem goalRelativeIndependence (f : Frame) (aims : f.Preference → Prop)
    (hGoal : GoalRelativeForce f aims) :
    GoalRelativeIndependenceCriterion f aims := by
  sorry

/-- Goal-relative force and universal aim satisfaction give the unrestricted
passage from the ordinary-role sense to the preference-independent sense over
the supplied comparison class. The aim's constitutive origin is not encoded. -/
theorem constitutiveAimTransfer (f : Frame) (aims : f.Preference → Prop)
    (hGoal : GoalRelativeForce f aims)
    (hAim : ConstitutiveAim f aims) :
    OrdinaryTransfer f := by
  sorry

/-- An ordinary-role reason and the unrestricted transfer give a
preference-independent reason. -/
theorem authorityFromOrdinaryTransfer (f : Frame)
    (hOrdinary : SomeOrdinaryReason f)
    (hTransfer : OrdinaryTransfer f) :
    SomePreferenceIndependentReason f := by
  sorry

theorem transferControls : TransferControls := by
  sorry

end TruthCore.Results.Logic.EpistemicAuthorityTransfer
