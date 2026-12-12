module

public import TruthCore.Causality.DirectRootSupply
public import TruthCore.Logic.EpistemicAuthority
public import TruthCore.Logic.EpistemicAccuracy
public import TruthCore.Logic.ThresholdBelief
public import Mathlib.Data.Fin.VecNotation

/-! Analyst comparison for #143. Attribution deferred. Each epistemic alternative
specifies the *whole* interpretation, including its internal modal worlds. The
measure describes the investigator's evidence. Its adequacy is open. -/

@[expose] public section
namespace TruthCore.Logic.InvestigatorAssent

open MeasureTheory Set
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.DirectRootSupply (EsseCauseHasPath)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open EpistemicAccuracy EpistemicReasonDefinitionFork EpistemicAuthority ThresholdBelief

/-- The eleven premises of 4fa57ac9 in order. The naming conditional and the
universal causal rule are separate events. -/
def inputs {Ω W B V T R : Type} (m : Ω → Profile W B) (w : Ω → W)
    (G : Ω → GradesFrame V B T R) (part : Ω → B → B → Prop) (name : Ω → B → Prop) :
    Fin 11 → Set Ω :=
  ![{s | NecessaryActualRootAt (m s) (w s)},
    {_s | ExcludedMiddle},
    {s | SimplyPriorIsActualConcreteGround (m s) (w s) (G s).PriorSimply},
    {s | MaximumInBeingCausesAllBeingsReading
      (G s).InAct (G s).MoreIn (G s).CausesIn (G s).esse},
    {s | ExistingInActAt (m s).ontic (G s).InAct (G s).esse (w s)},
    {s | EsseCauseHasPath (m s) (w s) (G s)},
    {s | GradesToMaximumAtBeing (G s).InAct (G s).MoreIn (G s).esse},
    {s | ActualityOnlyInsofarAsBeingReading (G s).InAct (G s).esse},
    {s | UniversalCauseTransfersPerfections (G s).InAct (G s).CausesIn (G s).esse},
    {s | NoComponentIsFirstBeingReading (part s) (G s).PriorSimply},
    {s | GodNamesTheFullyDescribedPrinciple (G s).InAct (G s).MoreIn
      (G s).CausesIn (G s).esse (part s) (name s)}]

/-- Categorical answers lose one on error and zero on success, the endpoint
values of binary squared error. Withholding costs k either way. -/
def Wins (q k : ℝ) : Prop := error q 1 < error q 0 ∧ error q 1 < k

/-- Count a shared failure once. Inside S, charge each premise's residual
failure separately. Taking S = univ recovers ordinary marginal errors. -/
def Budget {Ω I : Type} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω)
    (k : ℝ) (S : Set Ω) (A : I → Set Ω) : Prop :=
  IsProbabilityMeasure μ ∧ 0 < k ∧ k ≤ 1/2 ∧
  (1 - μ.real S) + ∑ i, (1 - μ.real (A i ∪ Sᶜ)) < k

/-- Open calibration of a *single* consideration r for a truth-directed
investigator. The supplied content map represents events at the designated
alternative. The rule for favoring applies equally to E and its complement. -/
def Standard {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (k : ℝ)
    (f : Frame) (a : f.Agent) (r : f.Consideration) (aims : f.Preference → Prop)
    (code : Set Ω → f.Content) (actual : Ω) : Prop :=
  aims (f.actualPreference a) ∧ ∀ E, (f.Holds (code E) ↔ actual ∈ E) ∧
    f.assessable (code E) ∧ f.applies a r (f.believe (code E)) ∧
    (f.favors a r (f.believe (code E)) ↔ Wins (μ.real E) k)

/-- Actual-preference force for believing this content, excluding contrary
force from the very same consideration. No overriding duty or factivity. -/
def ForBelief {Ω : Type} (f : Frame) (a : f.Agent) (r : f.Consideration)
    (code : Set Ω → f.Content) (E : Set Ω) : Prop :=
  OrdinaryInstance f a r (f.believe (code E)) ∧
  f.force a r (f.believe (code E)) (f.actualPreference a) ∧
  ¬ f.force a r (f.believe (code Eᶜ)) (f.actualPreference a)

def Verdict {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω) (k : ℝ)
    (f : Frame) (a : f.Agent) (r : f.Consideration) (code : Set Ω → f.Content)
    (actual : Ω) (A : I → Set Ω) (C : Set Ω) : Prop :=
  (∀ i, ForBelief f a r code (A i)) ∧ ForBelief f a r code (⋂ i, A i) ∧
  ForBelief f a r code C ∧ Wins (μ.real C) k ∧ (f.Holds (code C) ↔ actual ∈ C) ∧
  (μ.real C < 1 → error (μ.real C) (μ.real C) < error (μ.real C) 1)

namespace Control
open TruthCore.Causality.DirectRootSupply.Control (frame named emptyName part)
open TruthCore.Causality.RetainedGround.Model (Role fork)

/-- In the first reading the source causes through intermediaries. In the
second only immediate causes count. Switch their weights by interchanging
the interpretations of the two sample points. -/
def names (b : Bool) : Role → Prop := if b then named else emptyName
def question : Set Bool := {b | GodExists (names b)}
def events : Fin 11 → Set Bool :=
  inputs (fun _ => fork) (fun _ => none) (fun b => frame b false) (fun _ => part) names

/-- A stipulated model of the proposed norm. The actual point can be false
even when the evidence favors assent. -/
noncomputable def investigator (k : ℝ) : Frame where
  Agent := Unit
  Consideration := Unit
  Content := Set Bool
  Attitude := Set Bool
  Preference := Preference
  about := id
  believe := id
  beliefAbout := fun _ => rfl
  Reason := fun _ E => Wins (skew.real E) k
  CountsAsReason := fun _ _ E => Wins (skew.real E) k
  assessable := fun _ => True
  applies := fun _ _ _ => True
  favors := fun _ _ E => Wins (skew.real E) k
  Holds := fun E => false ∈ E
  produces := fun _ _ _ => False
  rewards := fun _ _ _ => False
  force := fun _ _ E d => Wins (skew.real E) k ∧ accuracyAim d
  actualPreference := fun _ => .accuracy

def Tests : Prop :=
  question = {true} ∧ (∀ i, events i = if i = 3 then question else univ) ∧
  Budget skew (1/10) univ events ∧
  OrdinaryDefinition (investigator (1/10)) ∧
  GoalRelativeForce (investigator (1/10)) accuracyAim ∧
  Standard skew (1/10) (investigator (1/10)) () () accuracyAim id false ∧
  Verdict skew (1/10) (investigator (1/10)) () () id false events question ∧
  false ∉ question ∧ 0 < skew.real {false} ∧
  ForBelief (investigator (1/10)) () () id ({b | GodExists (names (!b))}ᶜ) ∧
  (∀ k : ℝ, 0 < k → k < 1/20 →
    k < error (skew.real question) 1 ∧ k < error (skew.real question) 0) ∧
  (∀ k : ℝ, 0 < k → k ≤ 1/2 → ∃ N : ℕ, 2 ≤ N ∧
    (∀ i : Fin N, Wins ((uniform N).real {i}ᶜ) k) ∧
    (⋂ i : Fin N, ({i}ᶜ : Set (Fin N))) = ∅)

end Control
end TruthCore.Logic.InvestigatorAssent
