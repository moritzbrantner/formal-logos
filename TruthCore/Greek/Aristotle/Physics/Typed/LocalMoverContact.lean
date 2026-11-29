module

public import TruthCore.Greek.Aristotle.Physics.Typed.Motion

/-!
# No intermediate between local mover and moved, *Physics* VII.2 (typed reading)

Typed reading of *Physics* VII.2, 243a3-244b2. The primary mover is "together"
with the moved, "I mean that nothing is between them" (λέγω δὲ τὸ ἅμα, ὅτι οὐδέν
ἐστιν αὐτῶν μεταξύ, 243a4-5). For local motion Aristotle argues by cases: what is
carried is moved by itself or by another (243a11-12); in self-motion the first mover
is in the moved (243a13-15); locomotion by another has four kinds (εἴδη), pulling,
pushing, carrying and twirling (243a15-18); carrying and twirling reduce to the others
(243b17-244a4); and pushing and pulling are impossible without touching (244a14-b1).

The older reading (`ExternalLocomotionHasFourModesReading` and
`ExternalLocomotionModesEntailNoIntermediateReading` in `BookVII.Chapter2`) takes
`Prop` atoms and states the four kinds as a *conjunction*: every locomotion by another
would be a pulling and a pushing and a carrying and a twirling at once. Its frozen
result keeps that reading. Here the four kinds are a disjunction and each kind gets
its own case premise.

Shared vocabulary from `TruthCore.Greek.Aristotle.Physics.Typed` (VII.1): `IsLocal`,
`MovesIn`, `MovesPrimarily`, `Touches`. Added primitives, all supplied:

* `MoverIn y x`: the mover `y` is in the moved `x`, as the first mover is in what
  moves itself (ἐνυπάρχει γὰρ αὐτοῖς τὸ πρῶτον κινοῦν, 243a14).
* `MovesAsAnother y x`: `y` moves `x` as another thing (ὑπʼ ἄλλου, 243a12).
* `Pulls`, `Pushes`, `Carries`, `Twirls y x`: `y` moves `x` by pulling (ἕλξις), pushing
  (ὦσις), carrying (ὄχησις) or twirling (δίνησις).
* `NothingBetween y x`: nothing is between `y` and `x` (οὐδέν ἐστι μεταξύ). Not
  identified with `Touches`; that nothing between them makes them touch or be
  continuous is the separate open bridge `NothingBetweenIsContact`.
-/

@[expose] public section

namespace TruthCore.Greek.Aristotle.Physics.Typed.LocalMoverContact

variable {B R : Type}

/-- Whatever primarily moves something in local motion is in it (self-motion) or moves
it as another (*Physics* VII.2, 243a11-12: ἅπαν δὴ τὸ φερόμενον ἢ ὑφʼ ἑαυτοῦ κινεῖται
ἢ ὑπʼ ἄλλου). -/
def LocomotionBySelfOrAnother (IsLocal : R → Prop) (MovesIn : B → B → R → Prop)
    (MovesPrimarily MoverIn MovesAsAnother : B → B → Prop) : Prop :=
  ∀ y x r, IsLocal r → MovesPrimarily y x → MovesIn y x r → MoverIn y x ∨ MovesAsAnother y x

/-- A mover in the moved has nothing between it and the moved (*Physics* VII.2,
243a13-15: ὥστʼ οὐδέν ἐστιν ἀναμεταξύ). -/
def InnerMoverHasNothingBetween (MoverIn NothingBetween : B → B → Prop) : Prop :=
  ∀ y x, MoverIn y x → NothingBetween y x

/-- Locomotion by another is a pulling, a pushing, a carrying or a twirling (*Physics*
VII.2, 243a15-18: τέτταρα γὰρ εἴδη τῆς ὑπʼ ἄλλου φορᾶς). A disjunction of kinds. -/
def LocomotionByAnotherHasFourKinds
    (MovesAsAnother Pulls Pushes Carries Twirls : B → B → Prop) : Prop :=
  ∀ y x, MovesAsAnother y x → Pulls y x ∨ Pushes y x ∨ Carries y x ∨ Twirls y x

/-- Pulling and pushing leave nothing between mover and moved (*Physics* VII.2,
244a14-244b1: moving from oneself to another or from another to oneself is impossible
without touching). One case premise for each of the two basic kinds. -/
def PullingAndPushingLeaveNothingBetween (Pulls Pushes NothingBetween : B → B → Prop) :
    Prop :=
  (∀ y x, Pulls y x → NothingBetween y x) ∧ (∀ y x, Pushes y x → NothingBetween y x)

/-- Pulling and pushing are impossible without touching (*Physics* VII.2, 244a14-244b1:
ἀδύνατον δὲ ἢ ἀφʼ αὑτοῦ πρὸς ἄλλο ἢ ἀπʼ ἄλλου πρὸς αὑτὸ κινεῖν μὴ ἁπτόμενον): whatever
pulls or pushes something touches it. The source's own premise, from which it infers
that nothing is between (`PullingAndPushingLeaveNothingBetween`). -/
def PullingAndPushingRequireTouching (Pulls Pushes Touches : B → B → Prop) : Prop :=
  (∀ y x, Pulls y x → Touches y x) ∧ (∀ y x, Pushes y x → Touches y x)

/-- PULL_OR_PUSH_1: `y` pulls or pushes the moved thing `x` itself (whole-directed).
A transparent wrapper, so that the sense has its own declaration. -/
def PullsOrPushesWhole (Pulls Pushes : B → B → Prop) (y x : B) : Prop :=
  Pulls y x ∨ Pushes y x

/-- PULL_OR_PUSH_2: `y` pulls or pushes some part of `x` (part-directed), with
`PartOf p x` (DEF-MOVER-PART) supplied. Not the same as PULL_OR_PUSH_1: that pulling
a part of a thing is pulling the thing is the separate open bridge
`PartPullOrPushIsWholePullOrPush`. -/
def PullsOrPushesSomePart (PartOf Pulls Pushes : B → B → Prop) (y x : B) : Prop :=
  ∃ p, PartOf p x ∧ (Pulls y p ∨ Pushes y p)

/-- Whatever twirls something pulls or pushes some part of it (PULL_OR_PUSH_2). Weakest
form of *Physics* VII.2, 244a2-4 (ἀνάγκη γὰρ τὸ δινοῦν τὸ μὲν ἕλκειν τὸ δʼ ὠθεῖν: the
twirler must pull one [part] and push the other), which says more: one part is pulled
and another pushed. Reading choice: "one … the other" are parts of the twirled thing. -/
def TwirlingPullsOrPushesSomePart (PartOf Pulls Pushes Twirls : B → B → Prop) : Prop :=
  ∀ y x, Twirls y x → PullsOrPushesSomePart PartOf Pulls Pushes y x

/-- Open sense bridge PULL_OR_PUSH_2 to PULL_OR_PUSH_1, analyst formulation, attribution
deferred: whatever pulls or pushes some part of a thing pulls or pushes the thing
itself. *Physics* V.1, 224a21-31, distinguishes a subject's changing because one of its
parts changes from its changing directly, which is the strongest reason to doubt the
bridge; it is not assumed in any type. -/
def PartPullOrPushIsWholePullOrPush (PartOf Pulls Pushes : B → B → Prop) : Prop :=
  ∀ y x, PullsOrPushesSomePart PartOf Pulls Pushes y x → PullsOrPushesWhole Pulls Pushes y x

/-- Carrying leaves nothing between carrier and carried. Analyst formulation: VII.2,
243b17-244a2, says that what is carried moves per accidens because it is in or on a
moved thing, and reduces the carrier's own motion to pulling, pushing or twirling; it
does not state this case premise in these words. -/
def CarryingLeavesNothingBetween (Carries NothingBetween : B → B → Prop) : Prop :=
  ∀ y x, Carries y x → NothingBetween y x

/-- Nothing is between what primarily moves something in local motion and what it
moves (*Physics* VII.2, 244a4-6 and 244b1-2: τοῦ κατὰ τόπον κινουμένου καὶ κινοῦντος
οὐδέν ἐστι μεταξύ). -/
def NoIntermediateBetweenPrimaryLocalMoverAndMoved (IsLocal : R → Prop)
    (MovesIn : B → B → R → Prop) (MovesPrimarily NothingBetween : B → B → Prop) : Prop :=
  ∀ y x r, IsLocal r → MovesPrimarily y x → MovesIn y x r → NothingBetween y x

/-- Open bridge, analyst formulation, attribution deferred: what has nothing between
it and another touches it or is continuous with it. Aristotle's denial of void
(*Physics* IV.8) is the orientation; *Physics* V.3, 226b21-23, defines touching by
extremities being together, not by the absence of an intermediate, so the bridge is
not definitional. -/
def NothingBetweenIsContact (NothingBetween Touches : B → B → Prop) : Prop :=
  ∀ y x, NothingBetween y x → Touches y x

/-- Re-presentation probe (#2190): some choice of the seven case primitives makes the
seven VII.2 premises hold exactly when the conclusion holds. The recovering choice puts
every primary local mover "in" what it moves (`MoverIn := NothingBetween`) and makes
no locomotion one by another. Whether that is an intended model is judged in the
records (it is not: a horse pulling a cart is not in the cart). -/
def ReinterpretationProbe (IsLocal : R → Prop) (MovesIn : B → B → R → Prop)
    (MovesPrimarily NothingBetween : B → B → Prop) : Prop :=
  (∃ MoverIn MovesAsAnother Pulls Pushes Carries Twirls PartOf : B → B → Prop,
      LocomotionBySelfOrAnother IsLocal MovesIn MovesPrimarily MoverIn MovesAsAnother ∧
      InnerMoverHasNothingBetween MoverIn NothingBetween ∧
      LocomotionByAnotherHasFourKinds MovesAsAnother Pulls Pushes Carries Twirls ∧
      PullingAndPushingLeaveNothingBetween Pulls Pushes NothingBetween ∧
      TwirlingPullsOrPushesSomePart PartOf Pulls Pushes Twirls ∧
      PartPullOrPushIsWholePullOrPush PartOf Pulls Pushes ∧
      CarryingLeavesNothingBetween Carries NothingBetween) ↔
    NoIntermediateBetweenPrimaryLocalMoverAndMoved IsLocal MovesIn MovesPrimarily NothingBetween

/-- Re-presentation probe (#2190) for the contact premise by cases: some choice of the
eight case primitives makes the eight premises hold exactly when the VII.1 contact
premise holds. The recovering choice puts every primary local mover "in" what it
moves; whether that is an intended model is judged in the records. -/
def ContactByCasesProbe (IsLocal : R → Prop) (MovesIn : B → B → R → Prop)
    (MovesPrimarily Touches : B → B → Prop) : Prop :=
  (∃ MoverIn MovesAsAnother Pulls Pushes Carries Twirls NothingBetween PartOf : B → B → Prop,
      LocomotionBySelfOrAnother IsLocal MovesIn MovesPrimarily MoverIn MovesAsAnother ∧
      InnerMoverHasNothingBetween MoverIn NothingBetween ∧
      LocomotionByAnotherHasFourKinds MovesAsAnother Pulls Pushes Carries Twirls ∧
      PullingAndPushingRequireTouching Pulls Pushes Touches ∧
      TwirlingPullsOrPushesSomePart PartOf Pulls Pushes Twirls ∧
      PartPullOrPushIsWholePullOrPush PartOf Pulls Pushes ∧
      CarryingLeavesNothingBetween Carries NothingBetween ∧
      NothingBetweenIsContact NothingBetween Touches) ↔
    TruthCore.Greek.Aristotle.Physics.Typed.PrimaryLocalMoverTouchesReading IsLocal MovesIn
      MovesPrimarily Touches

namespace Control

/-- One pair (`false` moves `true` locally, as another, by carrying). -/
def isLocal (_ : Unit) : Prop := True
def movesIn (y x : Bool) (_ : Unit) : Prop := y = false ∧ x = true
def movesPrimarily (y x : Bool) : Prop := y = false ∧ x = true
def no (_ _ : Bool) : Prop := False
def movesAsAnother (y x : Bool) : Prop := y = false ∧ x = true
def carries (y x : Bool) : Prop := y = false ∧ x = true
/-- The conjunctive reading of the old record: every locomotion by another is all four
kinds at once. -/
def ConjunctiveFourModes (MovesAsAnother Pulls Pushes Carries Twirls : Bool → Bool → Prop) :
    Prop :=
  ∀ y x, MovesAsAnother y x → Pulls y x ∧ Pushes y x ∧ Carries y x ∧ Twirls y x

end Control

/-- Two facts about one interpretation: a locomotion by another that is a carrying
and nothing else satisfies the disjunctive four-kinds premise and falsifies the
conjunctive reading of the old record; and when the carrying case premise is
omitted, every other premise holds there while the conclusion fails (something lies
between carrier and carried). -/
def Control.Certificate : Prop :=
  LocomotionByAnotherHasFourKinds Control.movesAsAnother Control.no Control.no
    Control.carries Control.no ∧
  ¬ Control.ConjunctiveFourModes Control.movesAsAnother Control.no Control.no
    Control.carries Control.no ∧
  LocomotionBySelfOrAnother Control.isLocal Control.movesIn Control.movesPrimarily
    Control.no Control.movesAsAnother ∧
  InnerMoverHasNothingBetween Control.no Control.no ∧
  PullingAndPushingLeaveNothingBetween Control.no Control.no Control.no ∧
  TwirlingPullsOrPushesSomePart Control.no Control.no Control.no Control.no ∧
  PartPullOrPushIsWholePullOrPush Control.no Control.no Control.no ∧
  ¬ CarryingLeavesNothingBetween Control.carries Control.no ∧
  ¬ NoIntermediateBetweenPrimaryLocalMoverAndMoved Control.isLocal Control.movesIn
    Control.movesPrimarily Control.no

end TruthCore.Greek.Aristotle.Physics.Typed.LocalMoverContact
