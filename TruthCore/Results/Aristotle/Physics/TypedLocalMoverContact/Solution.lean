module

public import TruthCore.Greek.Aristotle.Physics.Typed.LocalMoverContact

@[expose] public section

namespace TruthCore.Results.Aristotle.Physics.TypedLocalMoverContact

open TruthCore.Greek.Aristotle.Physics.Typed (PrimaryLocalMoverTouchesReading)
open TruthCore.Greek.Aristotle.Physics.Typed.LocalMoverContact

/-- *Physics* VII.2, 243a11-244b2, typed and by cases: a primary local mover is in the
moved or moves it as another; as another it pulls, pushes, carries or twirls; each
kind leaves nothing between (twirling through pulling or pushing). -/
theorem noIntermediateBetweenPrimaryLocalMoverAndMoved {B R : Type}
    (IsLocal : R → Prop) (MovesIn : B → B → R → Prop)
    (MovesPrimarily MoverIn MovesAsAnother Pulls Pushes Carries Twirls NothingBetween
      PartOf : B → B → Prop)
    (hCases : LocomotionBySelfOrAnother IsLocal MovesIn MovesPrimarily MoverIn MovesAsAnother)
    (hInner : InnerMoverHasNothingBetween MoverIn NothingBetween)
    (hKinds : LocomotionByAnotherHasFourKinds MovesAsAnother Pulls Pushes Carries Twirls)
    (hPullPush : PullingAndPushingLeaveNothingBetween Pulls Pushes NothingBetween)
    (hTwirl : TwirlingPullsOrPushesSomePart PartOf Pulls Pushes Twirls)
    (hPart : PartPullOrPushIsWholePullOrPush PartOf Pulls Pushes)
    (hCarry : CarryingLeavesNothingBetween Carries NothingBetween) :
    NoIntermediateBetweenPrimaryLocalMoverAndMoved IsLocal MovesIn MovesPrimarily
      NothingBetween := by
  intro y x r hLocal hPrimary hMoves
  rcases hCases y x r hLocal hPrimary hMoves with hIn | hOther
  · exact hInner y x hIn
  · rcases hKinds y x hOther with hPull | hPush | hCarried | hTwirled
    · exact hPullPush.1 y x hPull
    · exact hPullPush.2 y x hPush
    · exact hCarry y x hCarried
    · rcases hPart y x (hTwirl y x hTwirled) with hPull | hPush
      · exact hPullPush.1 y x hPull
      · exact hPullPush.2 y x hPush

/-- VII.1's contact premise by VII.2's cases: pulling and pushing touch (244a14-b1),
twirling is a pulling or a pushing, and only the inner-mover and carrying cases pass
through "nothing between" and the open bridge that nothing between is contact. -/
theorem primaryLocalMoverTouchesByCases {B R : Type}
    (IsLocal : R → Prop) (MovesIn : B → B → R → Prop)
    (MovesPrimarily MoverIn MovesAsAnother Pulls Pushes Carries Twirls NothingBetween
      Touches PartOf : B → B → Prop)
    (hCases : LocomotionBySelfOrAnother IsLocal MovesIn MovesPrimarily MoverIn MovesAsAnother)
    (hInner : InnerMoverHasNothingBetween MoverIn NothingBetween)
    (hKinds : LocomotionByAnotherHasFourKinds MovesAsAnother Pulls Pushes Carries Twirls)
    (hTouch : PullingAndPushingRequireTouching Pulls Pushes Touches)
    (hTwirl : TwirlingPullsOrPushesSomePart PartOf Pulls Pushes Twirls)
    (hPart : PartPullOrPushIsWholePullOrPush PartOf Pulls Pushes)
    (hCarry : CarryingLeavesNothingBetween Carries NothingBetween)
    (hContact : NothingBetweenIsContact NothingBetween Touches) :
    PrimaryLocalMoverTouchesReading IsLocal MovesIn MovesPrimarily Touches := by
  intro y x r hLocal hPrimary hMoves
  rcases hCases y x r hLocal hPrimary hMoves with hIn | hOther
  · exact hContact y x (hInner y x hIn)
  · rcases hKinds y x hOther with hPull | hPush | hCarried | hTwirled
    · exact hTouch.1 y x hPull
    · exact hTouch.2 y x hPush
    · exact hContact y x (hCarry y x hCarried)
    · rcases hPart y x (hTwirl y x hTwirled) with hPull | hPush
      · exact hTouch.1 y x hPull
      · exact hTouch.2 y x hPush

/-- The contact-by-cases probe holds for every carrier and relations. -/
theorem contactByCasesProbe {B R : Type} (IsLocal : R → Prop) (MovesIn : B → B → R → Prop)
    (MovesPrimarily Touches : B → B → Prop) :
    ContactByCasesProbe IsLocal MovesIn MovesPrimarily Touches := by
  constructor
  · rintro ⟨MoverIn, MovesAsAnother, Pulls, Pushes, Carries, Twirls, NothingBetween, PartOf,
      hCases, hInner, hKinds, hTouch, hTwirl, hPart, hCarry, hContact⟩
    exact primaryLocalMoverTouchesByCases IsLocal MovesIn MovesPrimarily MoverIn
      MovesAsAnother Pulls Pushes Carries Twirls NothingBetween Touches PartOf
      hCases hInner hKinds hTouch hTwirl hPart hCarry hContact
  · intro hTouches
    refine ⟨Touches, fun _ _ => False, fun _ _ => False, fun _ _ => False,
      fun _ _ => False, fun _ _ => False, Touches, fun _ _ => False,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y x r hLocal hPrimary hMoves
      exact Or.inl (hTouches y x r hLocal hPrimary hMoves)
    · intro y x h
      exact h
    · intro y x h
      exact False.elim h
    · exact ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩
    · intro y x h
      exact False.elim h
    · rintro y x ⟨p, hp, _⟩
      exact False.elim hp
    · intro y x h
      exact False.elim h
    · intro y x h
      exact h

/-- The re-presentation probe holds for every carrier and relations. -/
theorem reinterpretationProbe {B R : Type} (IsLocal : R → Prop) (MovesIn : B → B → R → Prop)
    (MovesPrimarily NothingBetween : B → B → Prop) :
    ReinterpretationProbe IsLocal MovesIn MovesPrimarily NothingBetween := by
  constructor
  · rintro ⟨MoverIn, MovesAsAnother, Pulls, Pushes, Carries, Twirls, PartOf,
      hCases, hInner, hKinds, hPullPush, hTwirl, hPart, hCarry⟩
    exact noIntermediateBetweenPrimaryLocalMoverAndMoved IsLocal MovesIn MovesPrimarily
      MoverIn MovesAsAnother Pulls Pushes Carries Twirls NothingBetween PartOf
      hCases hInner hKinds hPullPush hTwirl hPart hCarry
  · intro hConclusion
    refine ⟨NothingBetween, fun _ _ => False, fun _ _ => False, fun _ _ => False,
      fun _ _ => False, fun _ _ => False, fun _ _ => False, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y x r hLocal hPrimary hMoves
      exact Or.inl (hConclusion y x r hLocal hPrimary hMoves)
    · intro y x h
      exact h
    · intro y x h
      exact False.elim h
    · exact ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩
    · intro y x h
      exact False.elim h
    · rintro y x ⟨p, hp, _⟩
      exact False.elim hp
    · intro y x h
      exact False.elim h

/-- The control certificate. -/
theorem controlCertificate : Control.Certificate := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y x h
    exact Or.inr (Or.inr (Or.inl h))
  · intro hAll
    exact (hAll false true ⟨rfl, rfl⟩).1
  · intro y x r _ _ hMoves
    exact Or.inr hMoves
  · intro y x h
    exact h
  · exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  · intro y x h
    exact False.elim h
  · rintro y x ⟨p, hp, _⟩
    exact False.elim hp
  · intro hCarry
    exact hCarry false true ⟨rfl, rfl⟩
  · intro hNo
    exact hNo false true () trivial ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

end TruthCore.Results.Aristotle.Physics.TypedLocalMoverContact
