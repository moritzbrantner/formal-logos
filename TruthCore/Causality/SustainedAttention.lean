module

public import TruthCore.Results.Causality.AppraisalInclination.Solution
public import TruthCore.Logic.ParetoDominance

/-! Analyst test of the preference premise at possession, attribution deferred.
See docs/notes/sustained-attention.md. -/

@[expose] public section
namespace TruthCore.Causality.SustainedAttention

open AppraisalInclination
open TruthCore.Logic.ParetoDominance

/-- At one bearer and form, A lists ways of exercising intellect, S the
attitudes expressed, K the facts held fixed (including the truth attained,
possession and effects). I lists assessments of the other reasons for the
exercise, X their criteria. Scores order performance on each criterion.
These assignments are primitive. No alternative need be available. -/
structure Exercise (A S K I X : Type) where
  actual : A
  available : Set A
  outcome : A → K
  attitude : A → S
  admitted : Set I
  other : I → A → X → Nat

variable {A S K I X R B F : Type}

/-- Available ways of keeping the outcome of the actual exercise. -/
def peers (e : Exercise A S K I X) : Set A :=
  {a | a ∈ e.available ∧ e.outcome a = e.outcome e.actual}

/-- Under some admitted assessment the actual exercise is available and
undominated on other reasons together with the proposed standard. -/
def Fits {P : Type} [Preorder P] (e : Exercise A S K I X) (standard : A → P) : Prop :=
  e.actual ∈ e.available ∧ ∃ i ∈ e.admitted, ∀ a ∈ peers e,
    ¬ StrictlyDominates (e.other i a, standard a) (e.other i e.actual, standard e.actual)

/-- Under each admitted assessment some available way of keeping the
outcome improves on the actual exercise on the other reasons alone. -/
def Loss (e : Exercise A S K I X) : Prop :=
  ∀ i ∈ e.admitted, ∃ a ∈ peers e, StrictlyDominates (e.other i a) (e.other i e.actual)

/-- Open. At the selected form the bearer's own preference supplies the
standard in the test. This allows ties and incomparable options. -/
def ResponseFits (God : B → Prop) (primary : B → F) (D : B → F → Comparison S R)
    (E : B → F → Exercise A S K I X) : Prop :=
  ∀ g, God g → Fits (E g (primary g)) ((D g (primary g)).pull ∘ (E g (primary g)).attitude)

def OtherLoss (God : B → Prop) (primary : B → F) (E : B → F → Exercise A S K I X) : Prop :=
  ∀ g, God g → Loss (E g (primary g))

def Limits : Prop :=
  ∀ {A S K I X R : Type} (e : Exercise A S K I X) (d : Comparison S R),
    e.actual ∈ e.available →
    (Fits e ((indifferent d).pull ∘ e.attitude) ↔ ¬ Loss e) ∧
    (∀ {P : Type} [Preorder P] (r : A → P),
      Function.FactorsThrough r e.outcome → Fits e r → ¬ Loss e) ∧
    (e.admitted.Nonempty → (∀ a ∈ peers e, a = e.actual) → ¬ Loss e) ∧
    (CertifiedDominated e.admitted e.other (peers e) e.actual → Loss e)

namespace Example
open AppraisalInclination.Control (assessment)

/-- The actual operation expresses one partial response. Either alternative
expresses the other. The assessments disagree about which alternative
provides an additional benefit. -/
def trial : Exercise (Fin 3) (Bool × Bool) Bool Bool (Fin 1) where
  actual := 0
  available := Set.univ
  outcome := fun _ => true
  attitude := fun a => if a = 0 then (true, false) else (false, true)
  admitted := Set.univ
  other := rotProf

def idle := indifferent assessment

def Tests : Prop :=
  Matched assessment ∧ Respects assessment ∧ Matched idle ∧ Respects idle ∧
  ¬ Rest idle ∧ Loss trial ∧
  ¬ CertifiedDominated trial.admitted trial.other (peers trial) trial.actual ∧
  Fits trial (assessment.pull ∘ trial.attitude) ∧
  ¬ Fits trial (idle.pull ∘ trial.attitude) ∧
  Fits trial (idle.meets ∘ trial.attitude) ∧
  ¬ Function.FactorsThrough (idle.meets ∘ trial.attitude) trial.outcome ∧
  Fits { trial with available := {0} } (idle.pull ∘ trial.attitude)

end Example
end TruthCore.Causality.SustainedAttention
