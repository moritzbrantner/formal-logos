module

public import TruthCore.Logic.InvestigatorAssent
public import TruthCore.Explanation.AncestryEvidence
public import TruthCore.Explanation.ExistenceDesignation
public import TruthCore.Logic.CogitoEsse

/-!
# An ancestry report with two accounts of causal reach

Analyst controls for #143. Attribution deferred. An alternative specifies a
whole interpretation. Worlds inside each interpretation are a separate index.
-/
@[expose] public section

namespace TruthCore.Logic.AncestryTransfer

open MeasureTheory Set
open TruthCore.Case.Catholicism (GodExists)
open TruthCore.Causality.RetainedGround.Model (Role fork)
open TruthCore.Causality.RetainedGround.Model.Role
open TruthCore.Causality.DirectRootSupply.Control (frame part)
open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)
open TruthCore.Explanation.AncestryEvidence (likelihood OneBrute AccuracyGain)
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)
open TruthCore.Explanation.ExistenceDesignation (tagged tag transfer)
open TruthCore.Explanation.PSRStrength (Coherent Contingent)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Logic.ContrastiveWorldview
open TruthCore.Logic.EpistemicAccuracy (error)
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.EpistemicAuthority
open TruthCore.Logic.InvestigatorAssent
open TruthCore.Logic.ThresholdBelief (skew)

/-- none leaves one contingent intermediary brute. Both some cases
grant ancestry. The Boolean selects the original causal scope. -/
abbrev Row := Option Bool

scoped instance : MeasurableSpace Row := ⊤
scoped instance : MeasurableSingletonClass Row := ⟨fun _ => trivial⟩

def target := middle false

def ground : Row → Option Bool → Role → Role → Prop
  | none => fun w y x => fork.grounds w y x ∧ x ≠ target
  | some _ => fork.grounds

def grades : Row → TruthCore.Causality.Grades.GradesFrame Unit Role Unit Bool
  | none =>
    { frame false false with
      CausesIn := fun y x r => (frame false false).CausesIn y x r ∧ x ≠ target
      PriorSimply := fun y x => (frame false false).PriorSimply y x ∧ x ≠ target }
  | some b => frame b false

def name (s : Row) := Control.names (s.getD false)

def model (s : Row) :=
  CogitoEsse.profile fork.ontic (ground s) (grades s).InAct (grades s).esse

/-- Here, by assignment, the existence of each actual ground is a reason
for the existence of the supported individual. Use the same assignment
on the old designations and the explicit tags. -/
def why (s : Row) := transfer id (ground s)
def facts (s : Row) := tagged (model s) fork.ontic.ExistsAt (why s)

def H : Set Row := {s | ContingentExistenceHasAncestor (model s)
  (facts s).holds tag (why s) none}
def C : Set Row := {s | GodExists (name s)}
def A := inputs model (fun _ => none) grades (fun _ => part) name
def panel (_ : Unit) : Set Role := {target}

noncomputable def report (c : Comparison) (s : Row) : ℚ :=
  likelihood panel (fun _ => 1) (fun _ => c.likelihoodW) (fun _ => c.likelihoodV)
    (facts s) none (model s).concrete

/-- q is the weight of ancestry. Given ancestry, t is the weight of
the mediated interpretation. Conditioning on the success report leaves
t fixed because the two likelihoods are equal. -/
noncomputable def weights (q t : ℝ) : Measure Row :=
  ENNReal.ofReal (q * t) • Measure.dirac (some true) +
  ENNReal.ofReal (q * (1-t)) • Measure.dirac (some false) +
  ENNReal.ofReal (1-q) • Measure.dirac none

/-- The same loss rule as Control.investigator, now across three
interpretations. Take the immediate interpretation to be actual. -/
noncomputable def subject (μ : Measure Row) (k : ℝ) : Frame where
  Agent := Unit
  Consideration := Unit
  Content := Set Row
  Attitude := Set Row
  Preference := Preference
  about := id
  believe := id
  beliefAbout := fun _ => rfl
  Reason := fun _ E => Wins (μ.real E) k
  CountsAsReason := fun _ _ E => Wins (μ.real E) k
  assessable := fun _ => True
  applies := fun _ _ _ => True
  favors := fun _ _ E => Wins (μ.real E) k
  Holds := fun E => some false ∈ E
  produces := fun _ _ _ => False
  rewards := fun _ _ _ => False
  force := fun _ _ E d => Wins (μ.real E) k ∧ accuracyAim d
  actualPreference := fun _ => .accuracy

def trial : Comparison :=
  ⟨1/2, 1, 1/19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

def pair (b : Bool) : Row := if b then some true else none

/-- The two-way calculation uses the original skew investigator. -/
def PairTest : Prop :=
  let f := Control.investigator (1/10)
  let D := pair ⁻¹' H
  let E := pair ⁻¹' C
  report trial (pair true) = trial.likelihoodW ∧ report trial (pair false) = trial.likelihoodV ∧
  AccuracyGain trial ∧ skew.real D = (posteriorW trial : ℝ) ∧
  ForBelief f () () id {b | InhabitedConcreteAt fork.ontic (model (pair b)).concrete none} ∧
  ForBelief f () () id {b | Coherent (facts (pair b))} ∧
  ForBelief f () () id D ∧
  ForBelief f () () id {b | NecessaryConcreteAt (model (pair b)) none} ∧
  Verdict skew (1/10) f () () id false (fun i => pair ⁻¹' A i) E ∧
  0 < skew.real {false} ∧ false ∉ D ∧ false ∉ E

/-- The success report is the only new evidence. All updated point masses
satisfy Bayes' formula using the actual panel likelihood at that point. -/
def ThreeWay : Prop :=
  H = {none}ᶜ ∧ C = {some true} ∧
  (∀ s, Contingent (facts s) none (tag target)) ∧
  OneBrute (facts none) none (model none).concrete target ∧
  (∀ b i, some b ∈ A i ↔ i ≠ 3 ∨ b = true) ∧
  ∀ (c : Comparison) (t k : ℝ), c.likelihoodV ≤ c.likelihoodW →
    0 < t → t < 1 → 0 < k → k ≤ 1/2 →
    let q : ℝ := posteriorW c
    let π := weights c.prior t
    let μ := weights q t
    let f := subject μ k
    IsProbabilityMeasure π ∧ IsProbabilityMeasure μ ∧
    (∀ s, 0 < μ.real {s} ∧
      μ.real {s} = π.real {s} * (report c s : ℝ) / (normalizer c : ℝ)) ∧
    π.real H = c.prior ∧ μ.real H = q ∧ π.real C = c.prior * t ∧ μ.real C = q * t ∧
    (μ.real C > π.real C ↔ c.likelihoodV < c.likelihoodW) ∧
    Standard μ k f () () accuracyAim id (some false) ∧
    OrdinaryDefinition f ∧ GoalRelativeForce f accuracyAim ∧
    (1 - k < q →
      ForBelief f () () id H ∧ ForBelief f () () id {s | NecessaryConcreteAt (model s) none}) ∧
    (Verdict μ k f () () id (some false) A C ↔ 1 - k < q * t) ∧
    (ForBelief f () () id C ↔ 1 - k < q * t) ∧
    (ForBelief f () () id Cᶜ ↔ q * t < k) ∧
    ((k < error (μ.real C) 1 ∧ k < error (μ.real C) 0) ↔ k < q * t ∧ q * t < 1 - k)

/-- Allow the conclusion to hold even in interpretations denying ancestry.
The two shares t and u refer to the same event on the two sides. Their
stability across the update is an explicit assumption. -/
def AcrossProfiles : Prop :=
  ∀ (Ω W B F : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (m : Ω → TruthCore.Causality.BruteFoundationBoundary.Profile W B)
    (holds : Ω → W → F → Prop) (exist : Ω → B → F) (explains : Ω → W → F → F → Prop)
    (w : Ω → W) (applies : Ω → B → Prop)
    (π μ : Measure Ω) [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    (c : Comparison) (t u k : ℝ) (f : Frame) (a : f.Agent) (r : f.Consideration)
    (code : Set Ω → f.Content) (here : Ω) (aims : f.Preference → Prop),
    let D := {s | ContingentExistenceHasAncestor (m s) (holds s) (exist s) (explains s) (w s)}
    let E := {s | GodExists (applies s)}
    let p : ℝ := c.prior
    let q : ℝ := posteriorW c
    c.likelihoodV < c.likelihoodW →
    π.real D = p → μ.real D = q →
    π.real (E ∩ D) = p * t → π.real (E \ D) = (1-p) * u →
    μ.real (E ∩ D) = q * t → μ.real (E \ D) = (1-q) * u →
    μ.real E - π.real E = (q-p)*(t-u) ∧
    (π.real E < μ.real E ↔ u < t) ∧
    (π.real E = μ.real E ↔ u = t) ∧
    (μ.real E < π.real E ↔ t < u) ∧
    (0 < k → k ≤ 1/2 → Standard μ k f a r aims code here →
      OrdinaryDefinition f → GoalRelativeForce f aims →
      (ForBelief f a r code E ↔ 1-k < q*t + (1-q)*u) ∧
      (ForBelief f a r code Eᶜ ↔ q*t + (1-q)*u < k))

/-- Keep the same successful report and the same cost for withholding.
Only redistribute prior weight within the accounts granting ancestry. -/
def TrialAnswers : Prop :=
  let run := fun t : ℝ => weights (posteriorW trial) t
  let f := fun t => subject (run t) (1/10)
  let common := fun t p => (run t).real H = 19/20 ∧ (run t).real C = p ∧
    (weights trial.prior t).real C < (run t).real C ∧ ForBelief (f t) () () id H
  common (99/100) (1881/2000) ∧ common (1/2) (19/40) ∧ common (1/10) (19/200) ∧
  Verdict (run (99/100)) (1/10) (f (99/100)) () () id (some false) A C ∧
  (1/10 < error ((run (1/2)).real C) 1 ∧ 1/10 < error ((run (1/2)).real C) 0) ∧
  ForBelief (f (1/10)) () () id Cᶜ

end TruthCore.Logic.AncestryTransfer
