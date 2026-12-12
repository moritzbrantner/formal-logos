import TruthCore.Results.Causality.UniformPortion.Solution
import TruthCore.Logic.RetorsionApplications
import TruthCore.Results.Explanation.RepresentedOccurrence.Solution
import TruthCore.Results.Logic.EpistemicReasonBearer.Solution

/-! Planning exercises for docs/notes/research-review-calibration.md.
Run with lake env lean scripts/testdata/AssignmentCheck.lean after building
the imports. These check proposals against existing inputs in isolation.
No physical application or full interpretation of the parent is claimed. -/

namespace AssignmentCheck
open TruthCore.Causality.UniformPortion TruthCore.Causality.ComponentDependence
open TruthCore.Latin.Aquinas.SummaTheologiae

inductive Piece where
  | whole | left | middle | right | a | b

open Piece

noncomputable def span : Piece → Span
  | whole => (0, 2)
  | left => (0, 1)
  | middle => (1/2, 3/2)
  | right => (1, 2)
  | a => (1/2, 1)
  | b => (1, 3/2)

def part (p : Piece) : Piece → Prop
  | whole => p ≠ whole
  | left => p = a
  | middle => p = a ∨ p = b
  | right => p = b
  | _ => False

-- a and b are the two minimal common pieces. Every pair of parts
-- with positive overlap shares at least one of them.
private theorem common : CommonMaterial part span := by
  rintro p q x hp hq ⟨i, hi, hj⟩
  have pn : p ≠ whole := by
    rintro rfl
    cases x <;> simp [part] at hp
  have qn : q ≠ whole := by
    rintro rfl
    cases x <;> simp [part] at hq
  cases p <;> cases q <;> try contradiction
  all_goals
    solve
    | refine ⟨a, ?_, ?_, ?_, ?_⟩ <;> norm_num [part, Within, span]
    | refine ⟨b, ?_, ?_, ?_, ?_⟩ <;> norm_num [part, Within, span]
    | simp only [Within, span] at hi hj
      linarith

def grades : TruthCore.Causality.Grades.GradesFrame Unit Piece Unit Unit :=
  TruthCore.Causality.CartesianAdequacy.gradesOf (fun _ _ => True)
    (fun _ c x => c = a ∧ x ≠ a) (fun c x _ => c = a ∧ x ≠ a) ()

def composite (x : Piece) := ∃ y, part y x ∧ y ≠ x

-- The claim that one reported crossing presupposes all translations
-- already fails for the left half, even with no change of scale.
example : ¬ Uniform part span left whole := by
  intro u
  obtain ⟨q, _, eq⟩ := u.2.2 (1/4, 5/4) (by norm_num [Within, span]) (by norm_num [span])
  cases q <;> norm_num [span] at eq

example :
    part left whole ∧ part middle whole ∧ part right whole ∧
    CommonMaterial part span ∧ PartMakesComposite part composite ∧
    CompositeHasAUnitingCauseReading composite grades.CausesIn grades.esse ∧
    ¬ DependentComponents grades part := by
  refine ⟨by simp [part], by simp [part], by simp [part], common,
    fun z _ h ne => ⟨z, h, ne⟩, ?_, ?_⟩
  · rintro x ⟨z, hz, _⟩
    have ne : x ≠ a := by
      rintro rfl
      exact hz
    exact ⟨a, Ne.symm ne, rfl, ne⟩
  · intro dep
    obtain ⟨c, ne, e, _⟩ := dep a left rfl trivial
    exact ne e

end AssignmentCheck

open TruthCore.Logic.EpistemicReasonBearer TruthCore.Logic.EpistemicReasons
open TruthCore.Logic.GlobalThesisBoundaries TruthCore.Logic.EpistemicUnderminers
open TruthCore.Results.Logic.EpistemicReasonBearer
open TruthCore.Logic.RetorsionApplications (survivingBasisWitnessesReason)
open TruthCore.Causality.ExistenceActuality TruthCore.Logic.CogitoConcrete
open TruthCore.Ontology.ConcreteAbstract TruthCore.German.Kant.CosmologicalInference

-- Try deletion first. The attribution rule can hold vacuously.
example :
    let f := reliabilityControl true true true
    let ext := { f with supports := fun _ _ _ => False }
    SomeJustifiedBelief ext.accepts ext.warranted ∧
      SurvivingBasisGivesReason ext (fun _ _ => False) ∧
      ¬ ThereAreEpistemicReasons (fun (_ : ext.Agent) (_ : ext.Content) => False) := by
  intro f ext
  obtain ⟨_, _, h⟩ := warrantControls
  exact ⟨h.1, h.2.1, fun ⟨_, _, r⟩ => r⟩

-- A replacement reaches the population input under the specified classification.
example {W B R : Type} (f : ReliabilityFrame) (Reason : f.Agent → f.Content → Prop)
    (a : f.Agent) (b : f.Basis) (p : f.Content)
    (hs : f.supports a b p) (hu : ¬ f.undercuts a b)
    (counts : SurvivingBasisGivesReason f Reason)
    (rep : f.Agent → B) (m : Ontic W B) (act : B → R → Prop) (esse : R) (w : W)
    (present : ReasonBearerPresentAt Reason rep m w) (classify : ExistingInActAt m act esse w) :
    InhabitedConcreteAt m (HasEsseInRe act esse) w :=
  populationFromReasons Reason rep m act esse w
    (survivingBasisWitnessesReason f Reason a b p hs hu counts) present classify

-- Supplying presence outright removes the work done by reasons.
example {W B R : Type} (m : TruthCore.Explanation.ExistencePSR.Model W B)
    (act : B → R → Prop) (esse : R) (w : W)
    (x : B) (h : m.ontic.ExistsAt w x) (classify : ExistingInActAt m.ontic act esse w) :
    InhabitedConcreteAt m.ontic (HasEsseInRe act esse) w :=
  TruthCore.Results.Explanation.RepresentedOccurrence.concretePopulation
    m w act esse ⟨x, h⟩ classify
