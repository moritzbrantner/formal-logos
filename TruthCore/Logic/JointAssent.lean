module

public import TruthCore.Logic.AncestryTransfer
public import TruthCore.Explanation.InquiryPresence

/-! Analyst comparison for #143. Attribution deferred. The alternatives vary
causal reach and the extension of GOD_4 on one fork. No assessment of their
relative credibility follows from this assignment of weights. -/

@[expose] public section
namespace TruthCore.Logic.JointAssent

open MeasureTheory Set
open TruthCore.Case.Catholicism (GodExists)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Explanation.InquiryPresence (Permitted)
open EpistemicReasonDefinitionFork EpistemicAuthority InvestigatorAssent
open EpistemicAccuracy (error)

/-- Exact losses for the eleven inputs and the conclusion. The residual
counts failures of other inputs only where the two disputed rules hold.
The final correction credits the conclusion outside the conjunction. -/
def Criterion : Prop :=
  ∀ (Ω W B V T R : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (m : Ω → Profile W B) (w : Ω → W) (G : Ω → GradesFrame V B T R)
    (part : Ω → B → B → Prop) (name : Ω → B → Prop)
    (μ : Measure Ω) [IsProbabilityMeasure μ],
    let A := inputs m w G part name
    let J := ⋂ i, A i
    let C := {s | GodExists (name s)}
    let pair := (1 - μ.real (A 3)) + (1 - μ.real (A 10))
    let loss := pair + μ.real ((A 3 ∩ A 10) \ J)
    let missed := loss - μ.real (C \ J)
    A 3 ∪ A 10 = univ ∧ J ⊆ C ∧
    1 - μ.real (A 3 ∩ A 10) = pair ∧ 1 - μ.real J = loss ∧ 1 - μ.real C = missed ∧
    ∀ (k : ℝ) (f : Frame) (a : f.Agent) (r : f.Consideration)
      (aims : f.Preference → Prop) (code : Set Ω → f.Content) (here : Ω),
      0 < k → k ≤ 1/2 → Standard μ k f a r aims code here →
      OrdinaryDefinition f → GoalRelativeForce f aims →
      (Verdict μ k f a r code here A C ↔ loss < k) ∧
      (ForBelief f a r code J ↔ loss < k) ∧
      (ForBelief f a r code C ↔ missed < k) ∧
      (ForBelief f a r code Cᶜ ↔ 1 - missed < k) ∧
      ((k < error (μ.real C) 1 ∧ k < error (μ.real C) 0) ↔
        k < missed ∧ k < 1 - missed)

open TruthCore.Causality.DirectRootSupply.Control (frame named emptyName part)
open TruthCore.Causality.RetainedGround.Model (Role fork)
open AncestryTransfer (Row subject weights)
open scoped AncestryTransfer

/-- Some false is the immediate assignment. None now retains mediation,
including all the grounds, but withholds the name from every bearer. -/
def grades (s : Row) := frame (s.getD true) false

/-- A second test restores the name to the source in the immediate case
alone. It changes no causal role. -/
def names (restore : Bool) : Row → Role → Prop
  | none => emptyName
  | some b => if b || restore then named else emptyName

def events (restore : Bool) :=
  inputs (fun _ => fork) (fun _ => none) grades (fun _ => part) (names restore)

def question (restore : Bool) : Set Row := {s | GodExists (names restore s)}

/-- Stipulated weights 9/10, 1/20, 1/20. Reuse the three-point measure
without interpreting its parameters as evidence about ancestry. -/
noncomputable def sample : Measure Row := weights (19/20) (18/19)

def Trials : Prop :=
  let A := events false
  let C := question false
  let J := ⋂ i, A i
  let k : ℝ := 3/40
  let f := subject sample k
  IsProbabilityMeasure sample ∧ (∀ s, 0 < sample.real {s}) ∧
  A 3 = {some false}ᶜ ∧ A 10 = {none}ᶜ ∧
  (∀ i, i ≠ 3 → i ≠ 10 → A i = univ) ∧ J = C ∧ C = {some true} ∧
  sample.real (A 3) = 19/20 ∧ sample.real (A 10) = 19/20 ∧ sample.real C = 9/10 ∧
  Standard sample k f () () accuracyAim id (some false) ∧
  OrdinaryDefinition f ∧ GoalRelativeForce f accuracyAim ∧
  (∀ i, ForBelief f () () id (A i) ∧ Wins (sample.real (A i)) k) ∧
  (k < error (sample.real C) 1 ∧ k < error (sample.real C) 0) ∧
  ¬ ForBelief f () () id J ∧ ¬ ForBelief f () () id C ∧ ¬ ForBelief f () () id Cᶜ ∧
  ¬ Verdict sample k f () () id (some false) A C ∧
  (∀ i, (∀ t : ℝ, 0 < t → t ≤ 1/2 → Wins (sample.real (A i)) t) ↔ i ≠ 3 ∧ i ≠ 10) ∧
  (∀ E ∈ ({A 3, A 10, C} : Set (Set Row)), ∀ b, Permitted univ (fun s => s ∈ E) b) ∧
  (events true = A ∧ question true = A 10 ∧ ForBelief f () () id (question true) ∧
    ¬ Verdict sample k f () () id (some false) (events true) (question true)) ∧
  Verdict sample (1/8) (subject sample (1/8)) () () id (some false) A C ∧
  some false ∉ C ∧
  ∀ (ν : Measure Row) [IsProbabilityMeasure ν],
    ν.real {some true} = 18 * ν.real {none} →
    ν.real (A 10) = 1 - ν.real (A 3) / 19 ∧
    (Wins (ν.real C) k ↔ 703/720 < ν.real (A 3)) ∧
    ∀ t : ℝ, t ≤ 1/19 → ¬ Wins (ν.real C) t

end TruthCore.Logic.JointAssent
