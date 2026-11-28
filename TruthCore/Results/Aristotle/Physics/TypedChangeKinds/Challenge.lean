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

/-- The re-presentation lemma in explicit form (#2190): with the change classifier
existentially closed, the three premises hold exactly when the conclusion holds. -/
theorem premisesIffConclusion {C : Type} (kinesis FromSubject ToSubject : C → Prop) :
    (∃ metabole : C → Prop, EveryMotionIsAChange metabole kinesis ∧
        ChangesAreOfThreeKinds metabole FromSubject ToSubject ∧
        GenerationAndCorruptionAreNotMotions kinesis FromSubject ToSubject) ↔
      OnlySubjectToSubjectIsMotion kinesis FromSubject ToSubject := by
  sorry

/-- The second recovering witness (independent review of #1557): V.1's own taxonomy,
change := motion, or corruption, or generation, satisfies the three premises whenever
the conclusion holds, and counts generation and corruption as changes. -/
theorem secondWitness {C : Type} (kinesis FromSubject ToSubject : C → Prop)
    (hOnly : OnlySubjectToSubjectIsMotion kinesis FromSubject ToSubject) :
    EveryMotionIsAChange (TaxonomyChange kinesis FromSubject ToSubject) kinesis ∧
    ChangesAreOfThreeKinds (TaxonomyChange kinesis FromSubject ToSubject) FromSubject ToSubject ∧
    GenerationAndCorruptionAreNotMotions kinesis FromSubject ToSubject ∧
    (∀ c, (SubjectToNonSubject FromSubject ToSubject c ∨
        NonSubjectToSubject FromSubject ToSubject c) →
      Metabole (TaxonomyChange kinesis FromSubject ToSubject) c) := by
  sorry

/-- The omission control certificate. -/
theorem controlCertificate : Control.Certificate := by
  sorry

end TruthCore.Results.Aristotle.Physics.TypedChangeKinds
