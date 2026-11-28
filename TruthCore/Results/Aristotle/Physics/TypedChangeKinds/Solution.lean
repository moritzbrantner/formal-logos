module

public import TruthCore.Greek.Aristotle.Physics.Typed.ChangeKinds

@[expose] public section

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
  intro c hMotion
  rcases hKinds c (hBridge c hMotion) with hSubject | hCorruption | hGeneration
  · exact hSubject
  · exact False.elim (hNotMotions c (Or.inl hCorruption) hMotion)
  · exact False.elim (hNotMotions c (Or.inr hGeneration) hMotion)

/-- The re-presentation probe holds for every carrier and classifiers. -/
theorem reinterpretationProbe {C : Type} (kinesis FromSubject ToSubject : C → Prop) :
    ReinterpretationProbe kinesis FromSubject ToSubject := by
  constructor
  · rintro ⟨metabole, hBridge, hKinds, hNotMotions⟩
    exact onlySubjectToSubjectIsMotion metabole kinesis FromSubject ToSubject
      hBridge hKinds hNotMotions
  · intro hOnly
    refine ⟨kinesis, ?_, ?_, ?_⟩
    · intro c hMotion
      cases hMotion with
      | intro h => exact Metabole.intro h
    · intro c hChange
      cases hChange with
      | intro h => exact Or.inl (hOnly c (Kinesis.intro h))
    · intro c hKind hMotion
      have hSS := hOnly c hMotion
      rcases hKind with hCorruption | hGeneration
      · exact hCorruption.2 hSS.2
      · exact hGeneration.1 hSS.1

/-- The re-presentation lemma in explicit form (#2190): with the change classifier
existentially closed, the three premises hold exactly when the conclusion holds. -/
theorem premisesIffConclusion {C : Type} (kinesis FromSubject ToSubject : C → Prop) :
    (∃ metabole : C → Prop, EveryMotionIsAChange metabole kinesis ∧
        ChangesAreOfThreeKinds metabole FromSubject ToSubject ∧
        GenerationAndCorruptionAreNotMotions kinesis FromSubject ToSubject) ↔
      OnlySubjectToSubjectIsMotion kinesis FromSubject ToSubject :=
  reinterpretationProbe kinesis FromSubject ToSubject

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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hMotion
    cases hMotion with
    | intro h => exact Metabole.intro (Or.inl h)
  · intro c hChange
    cases hChange with
    | intro h =>
      rcases h with hMotion | hKind
      · exact Or.inl (hOnly c (Kinesis.intro hMotion))
      · exact Or.inr hKind
  · intro c hKind hMotion
    have hSS := hOnly c hMotion
    rcases hKind with hCorruption | hGeneration
    · exact hCorruption.2 hSS.2
    · exact hGeneration.1 hSS.1
  · intro c hKind
    exact Metabole.intro (Or.inr hKind)

/-- The omission control certificate. -/
theorem controlCertificate : Control.Certificate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hBridge
    cases hBridge () (Kinesis.intro trivial) with
    | intro h => exact h
  · intro c hChange
    cases hChange with
    | intro h => exact False.elim h
  · intro c hKind
    rcases hKind with hCorruption | hGeneration
    · exact False.elim hCorruption.1
    · exact False.elim hGeneration.2
  · intro hOnly
    exact (hOnly () (Kinesis.intro trivial)).1

end TruthCore.Results.Aristotle.Physics.TypedChangeKinds
