import TruthCore.Greek.Aristotle.Physics.Typed.LocalMoverContact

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
  sorry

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
  sorry

/-- The contact-by-cases probe holds for every carrier and relations. -/
theorem contactByCasesProbe {B R : Type} (IsLocal : R → Prop) (MovesIn : B → B → R → Prop)
    (MovesPrimarily Touches : B → B → Prop) :
    ContactByCasesProbe IsLocal MovesIn MovesPrimarily Touches := by
  sorry

/-- The re-presentation probe holds for every carrier and relations. -/
theorem reinterpretationProbe {B R : Type} (IsLocal : R → Prop) (MovesIn : B → B → R → Prop)
    (MovesPrimarily NothingBetween : B → B → Prop) :
    ReinterpretationProbe IsLocal MovesIn MovesPrimarily NothingBetween := by
  sorry

/-- The control certificate. -/
theorem controlCertificate : Control.Certificate := by
  sorry

end TruthCore.Results.Aristotle.Physics.TypedLocalMoverContact
