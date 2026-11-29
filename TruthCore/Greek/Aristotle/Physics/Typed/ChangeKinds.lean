module

/-!
# Change and motion in Aristotle, *Physics* V.1 (typed reading)

Typed reading of the elimination argument of *Physics* V.1, 225a34-225b3:

> ἐπεὶ δὲ πᾶσα κίνησις μεταβολή τις, μεταβολαὶ δὲ τρεῖς αἱ εἰρημέναι, τούτων δὲ
> αἱ κατὰ γένεσιν καὶ φθορὰν οὐ κινήσεις, … ἀνάγκη τὴν ἐξ ὑποκειμένου εἰς
> ὑποκείμενον μεταβολὴν κίνησιν εἶναι μόνην.

The older reading (`TruthCore.Greek.Aristotle.Physics.OnlySubjectToSubjectChangeIsMotionReading`
and its neighbours in `BookV.Chapter1`) takes `Prop` atoms, and its frozen result
feeds the atoms that say "this change is from subject to nonsubject" into the slots
that say "this is a motion". It thereby proves something about every *change*, and
it lacks the first premise of the sentence, "every motion is a change". This module
keeps the two words apart as two senses of one term (KINESIS, the disambiguation
"Aristotle's kinesis: change in general versus motion strictly"):

* KINESIS_1, `Metabole`: `c` is a change (μεταβολή) in V.1's sense: a change that is
  not merely accidental (224b26-29), from something to something (225a1-3). It
  includes generation and corruption. It is also the sense in which *Physics* III.1
  uses κίνησις and μεταβολή interchangeably.
* KINESIS_2, `Kinesis`: `c` is a motion (κίνησις) in the strict sense of V.1,
  225a34-225b3, which V.1-2 restrict to quality, quantity and place.

Both are transparent one-constructor wrappers of a supplied classifier, so that each
sense has its own declaration and every statement that uses a sense reaches it.
Neither is defined through the other: that every motion is a change is the explicit
premise `EveryMotionIsAChange` (225a34), listed as the argument's sense bridge.

Carriers and primitives (all supplied):

* `C`: changes, each individuated by its subject and its two termini (ἔκ τινος εἴς
  τι, 224b35-225a1). The case's `MotionModel` has beings and respects but no change
  individuals with a starting and a final terminus, so it is not reused here.
* `FromSubject c`, `ToSubject c`: the starting, resp. final, terminus of `c` is a
  subject (ὑποκείμενον) in V.1's sense, "what is indicated by an affirmation"
  (λέγω δὲ ὑποκείμενον τὸ καταφάσει δηλούμενον, 225a6-7): white, not not-white.

Relation to other senses (records only; no identification is made in Lean):
KINESIS_2 is not MOTION_1 (`MotionModel.MovedIn`, reduction from potency to act,
DEF-MOTION-AS-REDUCTION), and it is not MOTION_2 (`MotionMoverFork.PhysicalMotion`,
a broad reduction in a physical respect): MOTION_2 classifies by respect, KINESIS_2
by termini, and a particular generation such as not-white to white (225a14-15) is in
a quality respect but is not a KINESIS_2 motion. KINESIS_1 is not CHANGE_2
(McTaggart's general `Changes`, which includes mere changes of relation, V.2,
225b11-13), and a nonsubject-to-subject change is the termini pattern that the vat
lane's PRESENT_CHANGE_1 (`PresentAcquisitionIn`) reads on time-indexed possession.
-/

@[expose] public section

namespace TruthCore.Greek.Aristotle.Physics.Typed.ChangeKinds

variable {C : Type}

/-- KINESIS_1: `c` is a change (μεταβολή) in the sense of *Physics* V.1 (a
non-accidental change from something to something, 224b26-225a3). A transparent
wrapper of the supplied classifier `metabole`. -/
inductive Metabole (metabole : C → Prop) (c : C) : Prop
  | intro : metabole c → Metabole metabole c

/-- KINESIS_2: `c` is a motion (κίνησις) in the strict sense of *Physics* V.1,
225a34-225b3. A transparent wrapper of the supplied classifier `kinesis`. -/
inductive Kinesis (kinesis : C → Prop) (c : C) : Prop
  | intro : kinesis c → Kinesis kinesis c

/-- Vocabulary, not a reading: `c` is from a subject to a subject. -/
def SubjectToSubject (FromSubject ToSubject : C → Prop) (c : C) : Prop :=
  FromSubject c ∧ ToSubject c

/-- Vocabulary, not a reading: `c` is from a subject to a nonsubject (V.1, 225a17-20:
corruption). -/
def SubjectToNonSubject (FromSubject ToSubject : C → Prop) (c : C) : Prop :=
  FromSubject c ∧ ¬ ToSubject c

/-- Vocabulary, not a reading: `c` is from a nonsubject to a subject (V.1, 225a12-17:
generation, unqualified toward substance, particular toward an attribute). -/
def NonSubjectToSubject (FromSubject ToSubject : C → Prop) (c : C) : Prop :=
  ¬ FromSubject c ∧ ToSubject c

/-- Every motion is a change (*Physics* V.1, 225a34: πᾶσα κίνησις μεταβολή τις).
The sense bridge from KINESIS_2 to KINESIS_1. -/
def EveryMotionIsAChange (metabole kinesis : C → Prop) : Prop :=
  ∀ c, Kinesis kinesis c → Metabole metabole c

/-- Every change (KINESIS_1) is from subject to subject, from subject to nonsubject,
or from nonsubject to subject (*Physics* V.1, 225a7-12; the fourth combination,
nonsubject to nonsubject, is no change, 225a10-12). -/
def ChangesAreOfThreeKinds (metabole FromSubject ToSubject : C → Prop) : Prop :=
  ∀ c, Metabole metabole c →
    SubjectToSubject FromSubject ToSubject c ∨ SubjectToNonSubject FromSubject ToSubject c ∨
      NonSubjectToSubject FromSubject ToSubject c

/-- Corruption and generation, the changes from subject to nonsubject and from
nonsubject to subject, are not motions (KINESIS_2) (*Physics* V.1, 225a20-225b1).
Only the "not motions" half of the source sentence; that they are changes is not
used. -/
def GenerationAndCorruptionAreNotMotions (kinesis FromSubject ToSubject : C → Prop) : Prop :=
  ∀ c, (SubjectToNonSubject FromSubject ToSubject c ∨
      NonSubjectToSubject FromSubject ToSubject c) → ¬ Kinesis kinesis c

/-- Only change from subject to subject is motion: every motion (KINESIS_2) is from a
subject to a subject (*Physics* V.1, 225b1-3: ἀνάγκη τὴν ἐξ ὑποκειμένου εἰς
ὑποκείμενον μεταβολὴν κίνησιν εἶναι μόνην). The restriction ("only") is read; the
converse, that every subject-to-subject change is a motion, is not. -/
def OnlySubjectToSubjectIsMotion (kinesis FromSubject ToSubject : C → Prop) : Prop :=
  ∀ c, Kinesis kinesis c → SubjectToSubject FromSubject ToSubject c

/-- Re-presentation probe (#2190), for given changes, motion classifier and termini:
some choice of the change classifier makes the three premises hold exactly when the
conclusion holds. One recovering choice is `metabole := kinesis`, which is no intended
model (in V.1 generation and corruption are changes, 225a12-20). Another is V.1's own
taxonomy, `metabole := kinesis ∨ subject-to-nonsubject ∨ nonsubject-to-subject`
(`secondWitness` in the results module), which counts generation and corruption as
changes and not motions. Within V.1's theory the change classifier is thus recoverable
from the motion classifier and the termini, and the result is recorded as restating
its conclusion (#2190). -/
def ReinterpretationProbe (kinesis FromSubject ToSubject : C → Prop) : Prop :=
  (∃ metabole : C → Prop, EveryMotionIsAChange metabole kinesis ∧
      ChangesAreOfThreeKinds metabole FromSubject ToSubject ∧
      GenerationAndCorruptionAreNotMotions kinesis FromSubject ToSubject) ↔
    OnlySubjectToSubjectIsMotion kinesis FromSubject ToSubject

/-- Vocabulary for the re-presentation analysis, not a reading: V.1's own taxonomy as a
change classifier, `c` is a motion, or from subject to nonsubject, or from nonsubject
to subject. -/
def TaxonomyChange (kinesis FromSubject ToSubject : C → Prop) (c : C) : Prop :=
  kinesis c ∨ SubjectToNonSubject FromSubject ToSubject c ∨
    NonSubjectToSubject FromSubject ToSubject c

namespace Control

/-- One change, classified as a motion but not as a change, from a nonsubject to a
nonsubject. -/
def kinesis (_ : Unit) : Prop := True
def metabole (_ : Unit) : Prop := False
def fromSubject (_ : Unit) : Prop := False
def toSubject (_ : Unit) : Prop := False

end Control

/-- Omission control for the missing premise of the old transcription: without
"every motion is a change" the other two premises hold of a "motion" from a
nonsubject to a nonsubject (which V.1, 225a10-12, says is no change at all), and the
conclusion fails. A statement about this interpretation only. -/
def Control.Certificate : Prop :=
  ¬ EveryMotionIsAChange (C := Unit) Control.metabole Control.kinesis ∧
  ChangesAreOfThreeKinds (C := Unit) Control.metabole Control.fromSubject Control.toSubject ∧
  GenerationAndCorruptionAreNotMotions (C := Unit) Control.kinesis Control.fromSubject
    Control.toSubject ∧
  ¬ OnlySubjectToSubjectIsMotion (C := Unit) Control.kinesis Control.fromSubject
    Control.toSubject

end TruthCore.Greek.Aristotle.Physics.Typed.ChangeKinds
