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
    (MovesPrimarily MoverIn MovesAsAnother Pulls Pushes Carries Twirls NothingBetween :
      B → B → Prop)
    (hCases : LocomotionBySelfOrAnother IsLocal MovesIn MovesPrimarily MoverIn MovesAsAnother)
    (hInner : InnerMoverHasNothingBetween MoverIn NothingBetween)
    (hKinds : LocomotionByAnotherHasFourKinds MovesAsAnother Pulls Pushes Carries Twirls)
    (hPullPush : PullingAndPushingLeaveNothingBetween Pulls Pushes NothingBetween)
    (hTwirl : TwirlingIsPullingOrPushing Pulls Pushes Twirls)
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
    · rcases hTwirl y x hTwirled with hPull | hPush
      · exact hPullPush.1 y x hPull
      · exact hPullPush.2 y x hPush

/-- VII.1's contact premise from VII.2's conclusion and the open bridge that what has
nothing between it and another touches it or is continuous with it. -/
theorem primaryLocalMoverTouchesOfNoIntermediate {B R : Type}
    (IsLocal : R → Prop) (MovesIn : B → B → R → Prop)
    (MovesPrimarily NothingBetween Touches : B → B → Prop)
    (hNoIntermediate : NoIntermediateBetweenPrimaryLocalMoverAndMoved IsLocal MovesIn
      MovesPrimarily NothingBetween)
    (hContact : NothingBetweenIsContact NothingBetween Touches) :
    PrimaryLocalMoverTouchesReading IsLocal MovesIn MovesPrimarily Touches := by
  intro y x r hLocal hPrimary hMoves
  exact hContact y x (hNoIntermediate y x r hLocal hPrimary hMoves)

/-- The re-presentation probe holds for every carrier and relations. -/
theorem reinterpretationProbe {B R : Type} (IsLocal : R → Prop) (MovesIn : B → B → R → Prop)
    (MovesPrimarily NothingBetween : B → B → Prop) :
    ReinterpretationProbe IsLocal MovesIn MovesPrimarily NothingBetween := by
  constructor
  · rintro ⟨MoverIn, MovesAsAnother, Pulls, Pushes, Carries, Twirls,
      hCases, hInner, hKinds, hPullPush, hTwirl, hCarry⟩
    exact noIntermediateBetweenPrimaryLocalMoverAndMoved IsLocal MovesIn MovesPrimarily
      MoverIn MovesAsAnother Pulls Pushes Carries Twirls NothingBetween
      hCases hInner hKinds hPullPush hTwirl hCarry
  · intro hConclusion
    refine ⟨NothingBetween, fun _ _ => False, fun _ _ => False, fun _ _ => False,
      fun _ _ => False, fun _ _ => False, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y x r hLocal hPrimary hMoves
      exact Or.inl (hConclusion y x r hLocal hPrimary hMoves)
    · intro y x h
      exact h
    · intro y x h
      exact False.elim h
    · exact ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩
    · intro y x h
      exact False.elim h
    · intro y x h
      exact False.elim h

/-- The control certificate. -/
theorem controlCertificate : Control.Certificate := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro hCarry
    exact hCarry false true ⟨rfl, rfl⟩
  · intro hNo
    exact hNo false true () trivial ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

end TruthCore.Results.Aristotle.Physics.TypedLocalMoverContact
