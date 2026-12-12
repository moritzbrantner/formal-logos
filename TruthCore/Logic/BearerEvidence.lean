module

public import Mathlib.Logic.Function.DependsOn
public import TruthCore.Logic.InvestigatorAssent
public import TruthCore.Causality.CalibratedCoverage
public import TruthCore.Alternatives.ActPotencyRegress

/-!
Analyst test for premise 7067553d in the argument 4fa57ac9. Attribution
deferred. A mask retains selected inputs to a realization. It does not
remove an individual from a world or erase descriptions of that individual.
The adequacy of the input assignments and the reports is open.
-/

@[expose] public section

namespace TruthCore.Logic.BearerEvidence
open MeasureTheory Set
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Case.Catholicism (GodExists)
open EpistemicAuthority EpistemicReasonDefinitionFork InvestigatorAssent

/-- Each report concerns one putative particular, e.g. this vibration.
Its truth must be invariant when masks agree on every existing individual.
This allows the report about x to depend entirely on the activity of y. -/
def Local {W B : Type} (m : Profile W B) (w : W)
    (report : B → (B → Bool) → Prop) : Prop :=
  ∀ x, DependsOn (report x) {y | m.ontic.ExistsAt w y}

/-- With every input retained the event is realized. With only x's input
withheld the same event fails. Its description stays fixed. -/
def Detected {B : Type} (report : B → (B → Bool) → Prop) (x : B) : Prop :=
  report x (fun _ => true) ∧ ∃ mask : B → Bool,
    mask x = false ∧ (∀ y, y ≠ x → mask y = true) ∧ ¬ report x mask

/-- One successful test per bearer of any non-esse actuality suffices.
The tested event need not be that very respect. The meaning of InAct is
held fixed across the frame. -/
def Coverage {V B T R : Type} (G : GradesFrame V B T R)
    (report : B → (B → Bool) → Prop) : Prop :=
  ∀ x r, G.InAct x r → r ≠ G.esse → Detected report x

/-- S is a shared condition on whole interpretations. First assess a single
individual, then assess premise 7 when the comparisons cover all relevant
bearers. The final bound charges only the other residual errors inside S. -/
def Assessment : Prop :=
  ∀ (Ω W B V T R : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (m : Ω → Profile W B) (w : Ω → W) (G : Ω → GradesFrame V B T R)
    (part : Ω → B → B → Prop) (name : Ω → B → Prop)
    (report : Ω → B → (B → Bool) → Prop)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℝ) (S : Set Ω)
    (f : Frame) (a : f.Agent) (r : f.Consideration) (aims : f.Preference → Prop)
    (code : Set Ω → f.Content) (actual : Ω),
    let A := inputs m w G part name
    k ≤ 1/2 → 1 - μ.real S < k →
    Standard μ k f a r aims code actual → OrdinaryDefinition f → GoalRelativeForce f aims →
    S ⊆ A 1 → S ⊆ A 4 → (∀ s ∈ S, Local (m s) (w s) (report s)) →
    (∀ x, (∀ s ∈ S, Detected (report s) x) →
      ForBelief f a r code {s | (G s).InAct x (G s).esse}) ∧
    ((∀ s ∈ S, Coverage (G s) (report s)) →
      Wins (μ.real (A 7)) k ∧ ForBelief f a r code (A 7) ∧
      (Budget μ k S (fun i => if i = 7 then univ else A i) →
        Verdict μ k f a r code actual A {s | GodExists (name s)}))

namespace Control
open TruthCore.Causality.CalibratedCoverage.Controls
open TruthCore.Alternatives.ActPotencyRegress (ActualityWithoutBeingReading)
open TruthCore.Logic.EpistemicAccuracy (error)
open TruthCore.Logic.ThresholdBelief (skew)

/-- The existing effect carries a representation of the absent candidate.
The report about that candidate concerns the representation. -/
def report (x : Bearer) (mask : Bearer → Bool) : Prop :=
  mask (if x = .characterized then .effect else x) = true

def base : Profile Unit Bearer :=
  ⟨ontic, fun _ => True, fun _ c x => c = .source ∧ x = .effect⟩

/-- false retains the candidate's characterization in InAct. true keeps
the report but removes that attribution from the grades table. -/
def grades (realOnly : Bool) : GradesFrame Unit Bearer Unit Respect :=
  if realOnly then
    {model true false with InAct := fun x r => act true x r ∧ x ≠ .characterized}
  else model true false

def name (b : Bool) (x : Bearer) : Prop := b = true ∧ x = .source

def events := inputs (fun _ => base) (fun _ => ()) grades (fun _ _ _ => False) name

def Tests : Prop :=
  Local base () report ∧ Detected report .effect ∧
  report .characterized (fun _ => true) ∧ ¬ Detected report .characterized ∧
  Coverage (grades true) report ∧ ¬ Coverage (grades false) report ∧
  ActualityWithoutBeingReading (grades false).InAct (grades false).esse ∧
  (∀ i : Fin 11, events i = if i = 7 then {true} else univ) ∧
  {b | GodExists (name b)} = ({true} : Set Bool) ∧
  Verdict skew (1/10) (InvestigatorAssent.Control.investigator (1/10)) () () id false
    events {b | GodExists (name b)} ∧
  ForBelief (InvestigatorAssent.Control.investigator (1/10)) () () id
    ({b | (!b) ∈ events 7}ᶜ) ∧
  (∀ k : ℝ, 0 < k → k < 1/20 →
    k < error (skew.real (events 7)) 1 ∧ k < error (skew.real (events 7)) 0)

end Control
end TruthCore.Logic.BearerEvidence
