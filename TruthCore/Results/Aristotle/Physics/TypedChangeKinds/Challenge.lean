import TruthCore.Greek.Aristotle.Physics.Typed.ChangeKinds

namespace TruthCore.Results.Aristotle.Physics.TypedChangeKinds

open TruthCore.Greek.Aristotle.Physics.Typed.ChangeKinds

/-- *Physics* V.1, 225a34-225b3, typed: every motion is a change (the sense bridge
KINESIS_2 to KINESIS_1), every change is of the three kinds, generation and
corruption are not motions; so every motion is from a subject to a subject. -/
theorem onlySubjectToSubjectIsMotion {C : Type}
    (metabole kinesis FromSubject ToSubject : C → Prop)
    (hBridge : EveryMotionIsAChange metabole kinesis)
    (hKinds : ChangesAreOfThreeKinds metabole FromSubject ToSubject)
    (hNotMotions : GenerationAndCorruptionAreNotMotions kinesis FromSubject ToSubject) :
    OnlySubjectToSubjectIsMotion kinesis FromSubject ToSubject := by
  sorry

/-- The re-presentation probe holds for every carrier and classifiers. -/
theorem reinterpretationProbe {C : Type} (kinesis FromSubject ToSubject : C → Prop) :
    ReinterpretationProbe kinesis FromSubject ToSubject := by
  sorry

/-- The omission control certificate. -/
theorem controlCertificate : Control.Certificate := by
  sorry

end TruthCore.Results.Aristotle.Physics.TypedChangeKinds
