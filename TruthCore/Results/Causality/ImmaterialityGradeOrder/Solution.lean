module

public import TruthCore.Causality.ImmaterialityGradeOrder
public import TruthCore.Results.Causality.Round4Revisited.Solution

/-! Whether the grade order of immateriality is a free middle term of the case
result `5ae23956` (#2202). Analyst formulations, attribution deferred. -/

@[expose] public section

namespace TruthCore.Results.Causality.ImmaterialityGradeOrder

open TruthCore.Causality.ImmaterialityGradeOrder
open TruthCore.Causality.Round4Revisited
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Alternatives.ChineseRoom (AltogetherImmaterial)

variable {B : Type}

/-- Over any grade order with a grade below the top, the source reading and
something having intellect do not entail grade closure: intellect assigned to
the lower bearer of the comparability and to every altogether immaterial bearer,
and to nothing else, satisfies both while the upper bearer lacks it. -/
theorem gradeClosureExceedsSourceReadingOfGradeBelowTop
    (ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop)
    (AtLeastAsImmaterial : B → B → Prop)
    (hBelow : GradeBelowTop ComposedOfMatterAndForm ComponentOf AtLeastAsImmaterial) :
    GradeClosureExceedsSourceReading ComposedOfMatterAndForm ComponentOf
      AtLeastAsImmaterial := by
  obtain ⟨x, y, hx, hne, hxy⟩ := hBelow
  refine ⟨fun z => z = y ∨ AltogetherImmaterial ComposedOfMatterAndForm ComponentOf z,
    ⟨y, Or.inl rfl⟩, fun z hz hzc => Or.inr ⟨hz, hzc⟩, ?_⟩
  intro hFollows
  rcases hFollows x y (Or.inl rfl) hxy with h | h
  · exact hne h
  · exact hx h

/-- The converse countermodel, uniformly over every order with a grade below the
top. -/
theorem gradeBelowTopSeparatesClosure : GradeBelowTopSeparatesClosure :=
  fun _ => gradeClosureExceedsSourceReadingOfGradeBelowTop

/-- The source reading entails grade closure for every intellect assignment
exactly when the order is degenerate below the top. -/
theorem sourceReadingEntailsClosureIff (ComposedOfMatterAndForm : B → Prop)
    (ComponentOf : B → B → Prop) (AtLeastAsImmaterial : B → B → Prop) :
    (∀ HasIntellect : B → Prop, SomeBeingHasIntellect HasIntellect →
        ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf →
        IntellectFollowsGradeOfImmateriality HasIntellect AtLeastAsImmaterial) ↔
      DegenerateBelowTop ComposedOfMatterAndForm ComponentOf AtLeastAsImmaterial := by
  constructor
  · intro h x y hxy
    exact h (fun z => z = y ∨ AltogetherImmaterial ComposedOfMatterAndForm ComponentOf z)
      ⟨y, Or.inl rfl⟩ (fun z hz hzc => Or.inr ⟨hz, hzc⟩) x y (Or.inl rfl) hxy
  · intro hD HasIntellect _ hRead x y hy hxy
    rcases hD x y hxy with rfl | ⟨hx, hxc⟩
    · exact hy
    · exact hRead x hx hxc

/-- The conjunct-9 witness has no grade below the top. -/
theorem topOnlyOrderNotGradeBelowTop (ComposedOfMatterAndForm : B → Prop)
    (ComponentOf : B → B → Prop) :
    ¬ GradeBelowTop ComposedOfMatterAndForm ComponentOf
      (TopOnlyOrder ComposedOfMatterAndForm ComponentOf) := by
  rintro ⟨x, y, hx, hne, hxy | hxy⟩
  · exact hx hxy
  · exact hne hxy

/-- With the order existentially closed, order laws, a strict top grade and a
grade below the top do not separate the bundle from the source reading: the
order ranked by intellect is a witness. -/
theorem orderLawsKeepRepresentation (HasIntellect ComposedOfMatterAndForm : B → Prop)
    (ComponentOf : B → B → Prop)
    (hPair : ∃ x y, HasIntellect x ∧
      ¬ AltogetherImmaterial ComposedOfMatterAndForm ComponentOf x ∧
      ¬ AltogetherImmaterial ComposedOfMatterAndForm ComponentOf y ∧ x ≠ y) :
    (∃ AtLeastAsImmaterial : B → B → Prop,
        (∀ x, AtLeastAsImmaterial x x) ∧
        (∀ x y z, AtLeastAsImmaterial x y → AtLeastAsImmaterial y z → AtLeastAsImmaterial x z) ∧
        TopStrict ComposedOfMatterAndForm ComponentOf AtLeastAsImmaterial ∧
        GradeBelowTop ComposedOfMatterAndForm ComponentOf AtLeastAsImmaterial ∧
        IntellectFollowsGradeOfImmateriality HasIntellect AtLeastAsImmaterial ∧
        AltogetherImmaterialIsMaximallyImmaterial ComposedOfMatterAndForm ComponentOf
          AtLeastAsImmaterial) ↔
      ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf := by
  obtain ⟨a, b, ha, haTop, hbTop, hab⟩ := hPair
  constructor
  · rintro ⟨AL, -, -, -, -, hFollows, hMax⟩
    exact TruthCore.Results.Causality.Round4Revisited.immaterialIntellectualFromGrades
      ComposedOfMatterAndForm HasIntellect ComponentOf AL
      hFollows ⟨a, ha⟩ hMax
  · intro hRead
    refine ⟨IntellectRankOrder ComposedOfMatterAndForm HasIntellect ComponentOf,
      fun x => Or.inr (Or.inl rfl), ?_, ?_, ⟨a, b, haTop, hab, Or.inr (Or.inr ⟨ha, hbTop⟩)⟩,
      ?_, ?_⟩
    · rintro x y z (hx | rfl | ⟨hx, hy⟩) hyz
      · exact Or.inl hx
      · exact hyz
      · rcases hyz with hyTop | rfl | ⟨-, hz⟩
        · exact absurd hyTop hy
        · exact Or.inr (Or.inr ⟨hx, hy⟩)
        · exact Or.inr (Or.inr ⟨hx, hz⟩)
    · rintro x y hy (hx | rfl | ⟨-, hny⟩)
      · exact hx
      · exact hy
      · exact absurd hy hny
    · rintro x y hy (hx | rfl | ⟨hx, -⟩)
      · exact hRead x hx.1 hx.2
      · exact hy
      · exact hx
    · intro x hx hxc _
      exact Or.inl ⟨hx, hxc⟩

/-- The controls of #2202; see `GradeOrderControls`. -/
theorem gradeOrderControls : GradeOrderControls := by
  refine ⟨fun _ => sourceReadingEntailsClosureIff, fun _ => topOnlyOrderNotGradeBelowTop,
    fun _ => orderLawsKeepRepresentation, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact Nat.le_refl _
  · intro x y z hxy hyz
    exact Nat.le_trans hyz hxy
  · intro x y
    exact Nat.le_total _ _
  · refine ⟨Rung.human, Rung.plant, ?_, ?_, ?_⟩
    · intro h
      exact h.1 (fun hh => nomatch hh)
    · intro hh
      nomatch hh
    · show Rung.height .plant ≤ Rung.height .human
      decide
  · intro x y hy hxy
    exact Nat.le_trans hy hxy
  · intro x hx _ y
    cases x
    case god =>
      show Rung.height y ≤ Rung.height .god
      cases y <;> decide
    all_goals exact absurd (fun hh => nomatch hh) hx
  · exact ⟨Rung.human, show Rung.height .human ≥ 2 by decide⟩
  · intro x hx _
    cases x
    case human => show 2 ≤ Rung.height .human; decide
    case god => show 2 ≤ Rung.height .god; decide
    all_goals exact absurd (fun hh => nomatch hh) hx
  · exact ⟨Rung.god, fun hh => hh rfl, fun _ hh => hh⟩

end TruthCore.Results.Causality.ImmaterialityGradeOrder
