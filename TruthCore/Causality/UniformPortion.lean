module

public import TruthCore.Results.Causality.ComponentDependence.Solution
public import TruthCore.Results.Ontology.NaturalismContrasts.Exclusion.Solution
public import TruthCore.Ontology.NaturalismConsequences
public import TruthCore.Causality.ActPriorityThetaEight
public import Mathlib.Topology.Order.Real

/-! A one-dimensional material test of component dependence (#143).
Analyst assumptions, not physical laws. The coordinates bound a half-open
interval of occupied material in a chosen direction. A single chart does
not assume that the full spacetime order is one dimensional. -/

@[expose] public section

namespace TruthCore.Causality.UniformPortion
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.ComponentFirstness
open TruthCore.Causality.ComponentDependence
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Mereology.UniversalFusionBoundary
open TruthCore.Ontology.Spatiotemporal (Frame PartOfSpacetime Located)
open TruthCore.Ontology.Naturalism
open TruthCore.Ontology.NaturalismContrasts
open TruthCore.Ontology.NaturalismConsequences

abbrev Span := ℝ × ℝ

/-- Inclusion of the endpoints, with positive length for the inner interval. -/
def Within (p x : Span) : Prop := x.1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ x.2

variable {B R : Type}

/-- Every placement of this length within the same host is represented
by a component there. This is about actual portions, not possible cuts. -/
def Uniform (part : B → B → Prop) (atSpan : B → Span) (p x : B) : Prop :=
  Within (atSpan p) (atSpan x) ∧ atSpan p ≠ atSpan x ∧
  ∀ y, Within y (atSpan x) → y.2 - y.1 = (atSpan p).2 - (atSpan p).1 →
    ∃ q, part q x ∧ atSpan q = y

/-- Positive overlap of material portions in one host supplies an actual
common piece. Merely touching endpoints imposes no such requirement.
The selected components are interpreted as portions of the same material. -/
def CommonMaterial (part : B → B → Prop) (atSpan : B → Span) : Prop :=
  ∀ p q x, part p x → part q x →
    (∃ i, Within i (atSpan p) ∧ Within i (atSpan q)) →
    ∃ z, (z = p ∨ part z p) ∧ (z = q ∨ part z q) ∧
      Within (atSpan z) (atSpan p) ∧ Within (atSpan z) (atSpan q)

/-- A distinct component suffices for composition of its bearer.
This is the all-host direction of the selected-whole test c4e3fb4f.
There is no world guard here. -/
def PartMakesComposite (part : B → B → Prop) (composite : B → Prop) : Prop :=
  ∀ z p, part z p → z ≠ p → composite p

/-- The extra alternative can account for an extended portion even in
the absence of a reason to ascribe passive potency or participation.
Nonmaterial components still require a defense of the original split. -/
def Coverage (part : B → B → Prop) (atSpan : B → Span) (pot : B → R → Prop)
    (received : B → Prop) : Prop :=
  ∀ p x, part p x → ((∃ r, pot p r) ∨ received p) ∨ Uniform part atSpan p x

/-- Fix the parthood instance of N1 when recording the rival of
component dependence under the remaining witness and exclusion premises. -/
def PartNaturalism {W : Type} (o : TruthCore.German.Kant.CosmologicalInference.Ontic W B)
    (F : Frame B) (w : W) : Prop :=
  ExistenceNaturalism o (PartOfSpacetime F) w

namespace Control
open scoped Classical

/-- The three original bodies occupy two adjacent unit intervals and their union. -/
noncomputable def site (x : Body) : Span :=
  (if false ∈ x.val then 0 else 1, if true ∈ x.val then 2 else 1)

/-- Interpret the contested inclusion separately from occupation. -/
noncomputable def space : Frame Body where
  Region := Span
  locatedAt x r := site x = r
  related x y := x ≤ y ∨ y ≤ x
  partOf := (· ≤ ·)
  whole := whole

/-- A continuum of actual intervals with a separate nonmaterial supplier
represented by a degenerate pair. Only positive intervals enter composition. -/
abbrev Item := { x : Span // Within x (0,2) ∨ x = (0,0) }
def sub (p x : Item) : Prop := Within p.val x.val ∧ p ≠ x
def made (x : Item) : Prop := ∃ p, sub p x
noncomputable def outside : Item := ⟨(0,0), Or.inr rfl⟩
noncomputable def supply : GradesFrame Unit Item Unit Bool :=
  CartesianAdequacy.gradesOf (fun _ _ => True) (fun _ y x => y = outside ∧ x ≠ outside)
    (fun c x _ => c = outside ∧ x ≠ outside) false

noncomputable def scene : Profile Unit Item where
  ontic := ⟨⟨fun _ _ => True⟩, fun _ _ => True, fun _ c x => c = outside ∧ x ≠ outside⟩
  concrete := fun _ => True
  grounds := fun _ c x => c = outside ∧ x ≠ outside

/-- Location at the selected region is assigned even to the simple
supplier. Occupation and being a constituent remain distinct inputs. -/
noncomputable def world (u : Item) : Frame Item where
  Region := Span
  locatedAt x r := r = (if x = outside then u.val else x.val)
  related x y := x = y
  partOf x y := x = y ∨ sub x y
  whole := u

/-- An actual central portion crosses the left half, while the
supplier belongs to no composition. This also separates two senses of N1. -/
def ContinuousCase : Prop :=
  let no : Item → Bool → Prop := fun _ _ => False
  let none : Item → Prop := fun _ => False
  CommonMaterial sub Subtype.val ∧ PartMakesComposite sub made ∧
  Coverage sub Subtype.val no none ∧
  ¬ ComponentIsPotentialOrParticipated sub no none ∧
  CompositeHasAUnitingCauseReading made supply.CausesIn supply.esse ∧
  DependentComponents supply sub ∧
  ActualRoot scene () outside ∧ ExistingInActAt scene.ontic supply.InAct supply.esse () ∧
  EsseCauseIsActualConcreteGround scene () supply.CausesIn supply.esse ∧
  ExistingSimpleRemote scene.ontic sub made () ∧
  ∃ u a c : Item, u.val = (0,2) ∧ a.val = (0,1) ∧ c.val = (1/2,3/2) ∧
    sub a u ∧ sub c u ∧
    ExistingProperPartsAreComponents scene.ontic (world u) sub () ∧
    ExistingComponentsMakeWholeComposite scene.ontic (world u) sub made () ∧
    TwoExist scene.ontic () ∧
    ExistenceNaturalismFails scene.ontic (PartOfSpacetime (world u)) () ∧
    ExistenceNaturalism scene.ontic (Located (world u)) ()

/-- Keep the model of df97b5c9. The source and its neighbour are
extended, their sum covers a gapless interval, but no body occupies
the central unit. Part naturalism coexists here with the remaining
existence inputs and a cause of the spacetime whole. -/
def AtomicCase : Prop :=
  let part : Body → Body → Prop := (· < ·)
  let m := ComponentDependence.Control.withParts
  ComponentDependence.Control.Repair ∧
  site (atom false) = (0,1) ∧ site (atom true) = (1,2) ∧ site whole = (0,2) ∧
  Set.Ico (0 : ℝ) 1 ∪ Set.Ico 1 2 = Set.Ico 0 2 ∧
  (∀ p : Body, site p ≠ (1/2,3/2)) ∧
  CommonMaterial part site ∧ PartMakesComposite part Composite ∧
  ¬ Uniform part site (atom false) whole ∧
  ExistenceNaturalism m.ontic (PartOfSpacetime space) () ∧
  ExistenceNaturalism m.ontic (Located space) () ∧
  ExistingProperPartsAreComponents m.ontic space part () ∧
  ExistingComponentsMakeWholeComposite m.ontic space part Composite () ∧
  TwoExist m.ontic () ∧
  UniverseHasExistingCause m.ontic space () ∧
  NothingIsEfficientCauseOfItselfReading (fun x y (_ : Unit) => m.ontic.Causes () x y) ∧
  ContainedInSpacetime space (PartOfSpacetime space) ∧
  ¬ CausingWholeCausesParts m.ontic space ()

end Control
end TruthCore.Causality.UniformPortion
