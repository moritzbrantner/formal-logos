module

public import TruthCore.Causality.IntellectualAppetite
public import TruthCore.Causality.IntentionalExemplarExtension
public import TruthCore.Causality.SpineRivalsAttributes
public import TruthCore.Results.Causality.PossessionSensitiveAppetite.Solution

/-! Analyst comparison, attribution deferred. Hold the good and its possession
fixed. The intellect can distinguish how well responses answer to the good.
The bearer's attraction to those responses is an independent assignment.
See docs/notes/appraisal-inclination.md. -/

@[expose] public section
namespace TruthCore.Causality.AppraisalInclination

open PossessionSensitiveAppetite
open IntellectualAppetite
open TruthCore.Case.Catholicism (GodHasIntellect GodHasWill)

variable {S R B F : Type}

/-- One comparison for a bearer and an intelligible form. S lists attitudes
for comparison, including indifference and full affirmation. R lists respects
in which the possessed good merits affirmation. 'meets' gives the respects
the bearer judges each attitude answers to. 'pull' is the bearer's own
appetitive ranking in this comparison. Both are primitive. No ranking
across forms, occurrence of an attitude or freedom to choose is assumed. -/
structure Comparison (S R : Type) where
  profile : Profile
  neutral : S
  full : S
  meets : S → Set R
  pull : S → Nat

/-- At possession, ignoring and retaining have their respective ranks.
The neutral attitude meets the least and full affirmation the most by
inclusion. They can tie. Availability concerns only the affirmative response. -/
def Matched (d : Comparison S R) : Prop :=
  d.profile.representedGood true ∧ d.profile.available true .retain ∧
  d.profile.rank true .ignore = d.pull d.neutral ∧
  d.profile.rank true .retain = d.pull d.full ∧
  ∀ s, d.meets d.neutral ⊆ d.meets s ∧ d.meets s ⊆ d.meets d.full

/-- More adequate by inclusion never attracts less. A tie is allowed. -/
def Respects (d : Comparison S R) : Prop :=
  ∀ s t, d.meets s ⊆ d.meets t → d.pull s ≤ d.pull t

/-- Some difference in the bearer's attraction, anywhere in this comparison. -/
def Distinguishes (d : Comparison S R) : Prop := ∃ s t, d.pull s < d.pull t

/-- Local version of the existing profile test, at possession only. -/
def Rest (d : Comparison S R) : Prop :=
  d.profile.representedGood true ∧ d.profile.available true .retain ∧
  d.profile.rank true .ignore < d.profile.rank true .retain

/-- Open. The designated form of each intellectual GOD_4 bearer presents
a good under which the matched comparison applies. -/
def PrincipalAppraisal (God Intellect : B → Prop) (HasForm Appraises : B → F → Prop)
    (Intelligible : F → Prop) (primary : B → F) (D : B → F → Comparison S R) : Prop :=
  ∀ g, God g → Intellect g → HasForm g (primary g) ∧ Intelligible (primary g) ∧
    Appraises g (primary g) ∧ Matched (D g (primary g))

def NoReversal (God : B → Prop) (primary : B → F) (D : B → F → Comparison S R) : Prop :=
  ∀ g, God g → Respects (D g (primary g))

def OwnDifference (God : B → Prop) (primary : B → F) (D : B → F → Comparison S R) : Prop :=
  ∀ g, God g → Distinguishes (D g (primary g))

/-- Keep the entire judgment table, endpoints, representation and ability. -/
def indifferent (d : Comparison S R) : Comparison S R :=
  { d with profile := { d.profile with rank := cognitiveOnly.rank }, pull := fun _ => 0 }

def Boundary : Prop :=
  ∀ {S R : Type} (d : Comparison S R), Matched d →
    (Respects d → (Rest d ↔ Distinguishes d)) ∧
    (Function.FactorsThrough (d.profile.rank true) (next true) → ¬ Rest d) ∧
    (Matched (indifferent d) ∧ Respects (indifferent d) ∧
      (indifferent d).meets = d.meets ∧ ¬ Rest (indifferent d))

namespace Control
open WholePowerPerfection.WisdomSelfUnderstanding (IntrinsicSelfKnowledge)
open IntentionalExemplarExtension.Control
  (about correct sourceTakesUp goodOwn noWill)
open SpineRivalsAttributes (IntellectWithoutWillReading)

/-- Two respects. The order of adequacy makes the two partial responses
incomparable. Only one respect affects the rank. -/
def assessment : Comparison (Bool × Bool) Bool where
  profile := responsive
  neutral := (false, false)
  full := (true, true)
  meets := fun s i => if i then s.1 = true else s.2 = true
  pull := fun s => if s.1 then 1 else 0

def row (v : Bool) (_ : Bool) (f : Bool) :=
  if v && f then assessment else indifferent assessment

def orientation (v : Bool) (g f : Bool) := Rest (row v g f)

def Common (v : Bool) (Will : Bool → Prop) : Prop :=
  GodHasIntellect goodOwn goodOwn ∧
  GodIntellectApprehendsGood goodOwn goodOwn sourceTakesUp sourceTakesUp (fun _ => True) ∧
  PrincipalAppraisal goodOwn goodOwn sourceTakesUp sourceTakesUp (fun _ => True) id (row v) ∧
  NoReversal goodOwn id (row v) ∧
  AppraisedInclinationIsWill goodOwn sourceTakesUp (orientation v) (fun _ => True) Will

def Tests : Prop :=
  IntrinsicSelfKnowledge about correct sourceTakesUp sourceTakesUp true ∧
  (∀ g f, (row false g f).meets = (row true g f).meets ∧
    (row false g f).profile.representedGood = (row true g f).profile.representedGood ∧
    (row false g f).profile.available = (row true g f).profile.available) ∧
  (∃ i, i ∈ assessment.meets assessment.full ∧ i ∉ assessment.meets assessment.neutral) ∧
  Common false noWill ∧ ¬ OwnDifference goodOwn id (row false) ∧
  IntellectWithoutWillReading goodOwn noWill ∧ ¬ GodHasWill goodOwn noWill ∧
  Common true goodOwn ∧ OwnDifference goodOwn id (row true) ∧ GodHasWill goodOwn goodOwn ∧
  ¬ AppraisedFormInclines goodOwn sourceTakesUp sourceTakesUp (orientation true) (fun _ => True)

end Control
end TruthCore.Causality.AppraisalInclination
