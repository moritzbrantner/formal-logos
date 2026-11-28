module

public import TruthCore.Alternatives.ChineseRoom

/-!
# The grade order of immateriality as a middle term (#2202)

Analyst formulations, attribution deferred. The case result `5ae23956`
(`immaterialIntellectualFromGrades`) derives `180f5ad2`
(`ImmaterialIsIntellectualReading`) from grade closure `0bdb0436`
(`IntellectFollowsGradeOfImmateriality`), the top-grade premise `44000fce` and
`5854ef2b` (something has intellect). DEF `f68341ad` gives the grade order
`AtLeastAsImmaterial` no order laws, and conjunct 9 of the Chinese-room controls
shows that, with the order existentially closed, grade closure plus the
top-grade premise holds exactly when the source reading holds.

The middle term of that argument is "at least as immaterial as some intellectual
being". The conjunct-9 witness (`x` altogether immaterial, or `x = y`) makes it
exactly "altogether immaterial or intellectual", the extremes of the syllogism,
which is the general Barbara witness of `docs/corpus-model.md` ("Results that
restate their conclusion", the syllogism clause). This module records what
separates that witness from the order's recorded meaning:

* `GradeBelowTop` (OPEN): some bearer that is not altogether immaterial is at
  least as immaterial as a bearer distinct from it. A non-degeneracy condition
  on the order, not an order law. q.14 a.1 co. ranks sense above plants and
  intellect above sense by separation from matter, all below God's highest
  immateriality; the passage from kinds and powers to bearers is the analyst's.
  It is the weakest condition that excludes every order of the conjunct-9
  witness's shape (`DegenerateBelowTop`).
* `GradeClosureExceedsSourceReading`: over the given order, some assignment of
  the intellect power satisfies the source reading and `5854ef2b` while grade
  closure fails, so the source reading does not entail grade closure there.

`AltogetherImmaterial` is reused from `TruthCore.Alternatives.ChineseRoom`
(same formula as the antecedent of `ImmaterialIsIntellectualReading`). Nothing
here asserts that anything has intellect or how the actual order runs.
-/

@[expose] public section

namespace TruthCore.Causality.ImmaterialityGradeOrder

open TruthCore.Causality.Round4Revisited
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Alternatives.ChineseRoom (AltogetherImmaterial)

variable {B : Type}

/-- OPEN analyst premise on the intended structure of the grade order
(DEF `f68341ad`): some bearer that is not altogether immaterial is at least as
immaterial as a bearer distinct from it, so the order has a comparability below
the top grade (q.14 a.1: sense above plants, intellect above sense). -/
def GradeBelowTop (ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop)
    (AtLeastAsImmaterial : B → B → Prop) : Prop :=
  ∃ x y, ¬ AltogetherImmaterial ComposedOfMatterAndForm ComponentOf x ∧ x ≠ y ∧
    AtLeastAsImmaterial x y

/-- Over the given grade order, grade closure says more than the source reading:
some assignment of the intellect power (HAS_INTELLECT_1) makes something
intellectual and every altogether immaterial bearer intellectual while intellect
is not closed upward along the order. -/
def GradeClosureExceedsSourceReading (ComposedOfMatterAndForm : B → Prop)
    (ComponentOf : B → B → Prop) (AtLeastAsImmaterial : B → B → Prop) : Prop :=
  ∃ HasIntellect : B → Prop, SomeBeingHasIntellect HasIntellect ∧
    ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf ∧
    ¬ IntellectFollowsGradeOfImmateriality HasIntellect AtLeastAsImmaterial

/-- Over every grade order with a grade below the top, grade closure says more
than the source reading (`GradeClosureExceedsSourceReading`). Quantified over
the carrier, the matter predicates and the order. -/
def GradeBelowTopSeparatesClosure : Prop :=
  ∀ (B : Type) (ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop)
    (AtLeastAsImmaterial : B → B → Prop),
    GradeBelowTop ComposedOfMatterAndForm ComponentOf AtLeastAsImmaterial →
      GradeClosureExceedsSourceReading ComposedOfMatterAndForm ComponentOf AtLeastAsImmaterial

/-- The order is degenerate below the top: every comparability is reflexive or
starts from an altogether immaterial bearer. The conjunct-9 witness has this
shape. -/
def DegenerateBelowTop (ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop)
    (AtLeastAsImmaterial : B → B → Prop) : Prop :=
  ∀ x y, AtLeastAsImmaterial x y →
    x = y ∨ AltogetherImmaterial ComposedOfMatterAndForm ComponentOf x

/-- The conjunct-9 witness of the Chinese-room controls: an altogether immaterial
bearer is at least as immaterial as everything, every other bearer only as
itself. -/
def TopOnlyOrder (ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop) :
    B → B → Prop :=
  fun x y => AltogetherImmaterial ComposedOfMatterAndForm ComponentOf x ∨ x = y

/-- The top grade is strict: nothing that is not altogether immaterial is at least
as immaterial as an altogether immaterial bearer. -/
def TopStrict (ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop)
    (AtLeastAsImmaterial : B → B → Prop) : Prop :=
  ∀ x y, AltogetherImmaterial ComposedOfMatterAndForm ComponentOf y →
    AtLeastAsImmaterial x y → AltogetherImmaterial ComposedOfMatterAndForm ComponentOf x

/-- An order ranked by intellect below the top: an altogether immaterial bearer is
at least as immaterial as everything, an intellectual bearer as itself and as
every bearer that is not altogether immaterial, every other bearer only as
itself. It satisfies the order laws, `TopStrict` and `GradeBelowTop`
(controls conjunct 3), and it is defined from `HasIntellect`, which DEF
`f68341ad` says the grade is not. -/
def IntellectRankOrder (ComposedOfMatterAndForm HasIntellect : B → Prop)
    (ComponentOf : B → B → Prop) : B → B → Prop :=
  fun x y => AltogetherImmaterial ComposedOfMatterAndForm ComponentOf x ∨ x = y ∨
    (HasIntellect x ∧ ¬ AltogetherImmaterial ComposedOfMatterAndForm ComponentOf y)

/-- Four rungs of q.14 a.1's scale for the nonvacuity model: a plant, an animal,
a human and God. -/
inductive Rung where
  | plant
  | animal
  | human
  | god

/-- The height of a rung on the scale. -/
def Rung.height : Rung → Nat
  | .plant => 0
  | .animal => 1
  | .human => 2
  | .god => 3

/-- In the model, the plant, the animal and the human are matter-form composites. -/
def Rung.Composite (r : Rung) : Prop := r ≠ .god

/-- In the model, nothing is a component of anything (the souls are not modelled). -/
def Rung.ComponentOf (_ _ : Rung) : Prop := False

/-- In the model, the human and God have intellect. -/
def Rung.HasIntellect (r : Rung) : Prop := 2 ≤ r.height

/-- In the model, the grade order is the height order. -/
def Rung.AtLeastAsImmaterial (x y : Rung) : Prop := y.height ≤ x.height

/-- Premise-free controls for #2202.

1. Characterization: over a fixed grade order, the source reading entails grade
   closure for every intellect assignment with something intellectual exactly
   when the order is degenerate below the top.
2. The conjunct-9 witness violates `GradeBelowTop`.
3. Existential closure is not broken by order laws: whenever some intellectual
   bearer that is not altogether immaterial has a distinct companion that is not
   altogether immaterial either, some reflexive, transitive order with a strict
   top grade and a grade below the top satisfies grade closure and the top-grade
   premise exactly when the source reading holds (witness `IntellectRankOrder`,
   ranked by intellect).
4. Nonvacuity: on the four-rung scale (plant, animal, human composites; God
   altogether immaterial; height order), the order is reflexive, transitive and
   total with a grade below the top, and grade closure, the top-grade premise,
   something having intellect and the source reading all hold. -/
def GradeOrderControls : Prop :=
  (∀ (B : Type) (ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop)
      (AtLeastAsImmaterial : B → B → Prop),
    (∀ HasIntellect : B → Prop, SomeBeingHasIntellect HasIntellect →
        ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf →
        IntellectFollowsGradeOfImmateriality HasIntellect AtLeastAsImmaterial) ↔
      DegenerateBelowTop ComposedOfMatterAndForm ComponentOf AtLeastAsImmaterial) ∧
  (∀ (B : Type) (ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop),
    ¬ GradeBelowTop ComposedOfMatterAndForm ComponentOf
      (TopOnlyOrder ComposedOfMatterAndForm ComponentOf)) ∧
  (∀ (B : Type) (HasIntellect ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop),
    (∃ x y, HasIntellect x ∧ ¬ AltogetherImmaterial ComposedOfMatterAndForm ComponentOf x ∧
      ¬ AltogetherImmaterial ComposedOfMatterAndForm ComponentOf y ∧ x ≠ y) →
    ((∃ AtLeastAsImmaterial : B → B → Prop,
        (∀ x, AtLeastAsImmaterial x x) ∧
        (∀ x y z, AtLeastAsImmaterial x y → AtLeastAsImmaterial y z → AtLeastAsImmaterial x z) ∧
        TopStrict ComposedOfMatterAndForm ComponentOf AtLeastAsImmaterial ∧
        GradeBelowTop ComposedOfMatterAndForm ComponentOf AtLeastAsImmaterial ∧
        IntellectFollowsGradeOfImmateriality HasIntellect AtLeastAsImmaterial ∧
        AltogetherImmaterialIsMaximallyImmaterial ComposedOfMatterAndForm ComponentOf
          AtLeastAsImmaterial) ↔
      ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)) ∧
  ((∀ x, Rung.AtLeastAsImmaterial x x) ∧
   (∀ x y z, Rung.AtLeastAsImmaterial x y → Rung.AtLeastAsImmaterial y z →
      Rung.AtLeastAsImmaterial x z) ∧
   (∀ x y, Rung.AtLeastAsImmaterial x y ∨ Rung.AtLeastAsImmaterial y x) ∧
   GradeBelowTop Rung.Composite Rung.ComponentOf Rung.AtLeastAsImmaterial ∧
   IntellectFollowsGradeOfImmateriality Rung.HasIntellect Rung.AtLeastAsImmaterial ∧
   AltogetherImmaterialIsMaximallyImmaterial Rung.Composite Rung.ComponentOf
     Rung.AtLeastAsImmaterial ∧
   SomeBeingHasIntellect Rung.HasIntellect ∧
   ImmaterialIsIntellectualReading Rung.Composite Rung.HasIntellect Rung.ComponentOf ∧
   ∃ z, AltogetherImmaterial Rung.Composite Rung.ComponentOf z)

end TruthCore.Causality.ImmaterialityGradeOrder
