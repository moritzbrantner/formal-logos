module

public import TruthCore.Logic.EpistemicAuthorityTransfer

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

@[expose] public section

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
  intro a r p hOrd hForce
  exact ⟨hOrd, fun d => hAnswer a r p _ d hForce⟩

/-- The actual-force concession and the restricted transfer give a
preference-independent reason for the conceded belief. -/
theorem authorityFromActualForceTransfer (f : Frame)
    (hConcession : ActualForceConcession f)
    (hTransfer : ActualForceTransfer f) :
    SomePreferenceIndependentReason f := by
  obtain ⟨a, r, p, hOrd, hForce⟩ := hConcession
  exact ⟨a, r, f.believe p, hTransfer a r p hOrd hForce⟩

/-- Under goal-relative force, preference independence is ordinary-role
status plus satisfaction of the aim by every supplied preference. -/
theorem goalRelativeIndependence (f : Frame) (aims : f.Preference → Prop)
    (hGoal : GoalRelativeForce f aims) :
    GoalRelativeIndependenceCriterion f aims := by
  intro a r t
  constructor
  · rintro ⟨hOrd, hAll⟩
    exact ⟨hOrd, fun d => ((hGoal a r t d).mp (hAll d)).2⟩
  · rintro ⟨hOrd, hAims⟩
    exact ⟨hOrd, fun d => (hGoal a r t d).mpr ⟨hOrd.2, hAims d⟩⟩

/-- Goal-relative force and universal aim satisfaction give the unrestricted
passage from the ordinary-role sense to the preference-independent sense over
the supplied comparison class. The aim's constitutive origin is not encoded. -/
theorem constitutiveAimTransfer (f : Frame) (aims : f.Preference → Prop)
    (hGoal : GoalRelativeForce f aims)
    (hAim : ConstitutiveAim f aims) :
    OrdinaryTransfer f := by
  intro a r t hOrd
  exact (goalRelativeIndependence f aims hGoal a r t).mpr ⟨hOrd, hAim⟩

/-- An ordinary-role reason and the unrestricted transfer give a
preference-independent reason. -/
theorem authorityFromOrdinaryTransfer (f : Frame)
    (hOrdinary : SomeOrdinaryReason f)
    (hTransfer : OrdinaryTransfer f) :
    SomePreferenceIndependentReason f := by
  obtain ⟨a, r, t, hOrd⟩ := hOrdinary
  exact ⟨a, r, t, hTransfer a r t hOrd⟩

private theorem ordinaryCount :
    OrdinaryInstance goalRelative () .count .even :=
  ⟨⟨rfl, rfl⟩, trivial, trivial, rfl, rfl⟩

private theorem goalNoAuthority : ¬ SomePreferenceIndependentReason goalRelative := by
  rintro ⟨_, _, _, _, hAll⟩
  exact absurd (hAll .comfort).2.2 (by intro h; cases h)

private theorem goalForceAccuracy : GoalRelativeForce goalRelative accuracyAim := by
  intro _ r t d
  constructor
  · rintro ⟨hr, ht, hd⟩
    exact ⟨⟨trivial, trivial, hr, ht⟩, hd⟩
  · rintro ⟨⟨_, _, hr, ht⟩, hd⟩
    exact ⟨hr, ht, hd⟩

private theorem independentSome : SomePreferenceIndependentReason independent :=
  ⟨(), .count, .even, ⟨⟨rfl, rfl⟩, trivial, trivial, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

private theorem independentTransfer : ActualForceTransfer independent := by
  intro _ _ _ hOrd hForce
  exact ⟨hOrd, fun _ => hForce⟩

private theorem independentGoalAll : GoalRelativeForce independent allAim := by
  intro _ _ _ _
  exact ⟨fun h => ⟨⟨trivial, trivial, h⟩, trivial⟩, fun h => h.1.2.2⟩

theorem transferControls : TransferControls := by
  refine ⟨⟨⟨(), .count, .even, ordinaryCount, rfl, rfl, rfl⟩,
      ⟨(), .count, .even, ordinaryCount⟩, ?_, goalNoAuthority⟩,
    ⟨fun _ _ _ _ h => h.elim, ?_, ?_⟩,
    ⟨⟨(), .count, .even, ⟨⟨rfl, rfl⟩, trivial, trivial, rfl, rfl⟩, rfl, rfl⟩,
      independentTransfer, independentSome⟩,
    ⟨?_, ?_⟩,
    ⟨goalForceAccuracy, ⟨(), .count, .even, ordinaryCount⟩, ?_, ?_, goalNoAuthority⟩,
    ⟨fun _ => trivial, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩,
    ⟨independentGoalAll, fun _ => trivial,
      constitutiveAimTransfer independent allAim independentGoalAll (fun _ => trivial),
      ⟨(), .count, .even, ⟨⟨rfl, rfl⟩, trivial, trivial, rfl, rfl⟩⟩, independentSome⟩⟩
  -- (1) the restricted transfer fails in `goalRelative`
  · intro h
    exact absurd ((h () .count .even ordinaryCount ⟨rfl, rfl, rfl⟩).2 .comfort).2.2
      (by intro h; cases h)
  -- (2) `forceless` has no concession and no target
  · rintro ⟨_, _, _, _, hForce⟩
    exact hForce
  · rintro ⟨_, _, _, _, hAll⟩
    exact hAll .accuracy
  -- (4) `mixedForce`: transfer holds, answerability fails
  · intro _ _ _ hOrd _
    refine ⟨hOrd, fun _ => Or.inl hOrd.1⟩
  · intro h
    rcases h () .reassurance .even .comfort .accuracy (Or.inr ⟨rfl, rfl, rfl⟩) with
      ⟨h, _⟩ | ⟨_, _, h⟩
    · cases h
    · cases h
  -- (5) `goalRelative` with the accuracy aim
  · intro h
    have hComfort := h .comfort
    cases hComfort
  · intro h
    exact goalNoAuthority ⟨(), .count, .even, h () .count .even ordinaryCount⟩
  -- (6) `goalRelative` with the all-preferences aim
  · intro h
    exact absurd ((h () .count .even .comfort).mpr ⟨⟨trivial, trivial, rfl, rfl⟩, trivial⟩).2.2
      (by intro h; cases h)
  · intro h
    exact goalNoAuthority ⟨(), .count, .even, h () .count .even ordinaryCount⟩
  · intro h
    exact goalNoAuthority
      ⟨(), .count, .even, (h () .count .even).mpr ⟨ordinaryCount, fun _ => trivial⟩⟩
  -- (7) `remaining`: vacuous transfer, no ordinary reason, no target
  · intro _ _ _ hOrd
    exact hOrd.2.2.2.elim
  · rintro ⟨_, _, _, hOrd⟩
    exact hOrd.2.2.2
  · rintro ⟨_, _, _, hOrd, _⟩
    exact hOrd.2.2.2

end TruthCore.Results.Logic.EpistemicAuthorityTransfer
