module

public import TruthCore.Causality.WholeDescription
public import TruthCore.Causality.SpineRivalsAttributes
public import TruthCore.Logic.InvestigatorAssent

/-! Analyst comparison for #143. Attribution deferred. The proposed sufficient
condition uses the existing name-free description. The comparison below
varies the intellect and will assignments on one fixed causal interpretation.
It never identifies the signature predicate with that description by definition. -/
@[expose] public section

namespace TruthCore.Logic.NamingAssent
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.RootDescription
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism

/-- Open recognition rule for GOD_4. Described includes a unique actual root
and maximality at esse. It does not stipulate a unique maximum. -/
def Recognize {W B P R : Type} (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B P R)
    (GoodIn InPotency : B → R → Prop) (MoreIn : R → B → B → Prop)
    (PriorSimply ComponentOf : B → B → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill IsGod : B → Prop) : Prop :=
  ∀ x, Described m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
    Composite MatterForm Infinite Eternal HasIntellect HasWill x → IsGod x

namespace Control
open MeasureTheory Set
open TruthCore.Causality.RootPositiveIntellectWillControl
  (model profile prior component composite matterForm)
open TruthCore.Causality.NecessaryClassicalGodRootControl (infinite potency eternal)
open TruthCore.Causality.CartesianAdequacy (gradesOf)
open TruthCore.Causality.SpineRivalsAttributes (IntellectOnlyInMaterialCompositesReading)
open TruthCore.Causality.TermSenseForks (NominalGod)
open TruthCore.Logic.EpistemicAccuracy (error)
open TruthCore.Logic.EpistemicAuthority
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.InvestigatorAssent

def grades := {gradesOf profile.InAct (transferMore true) profile.CausesIn profile.esse with
  PriorSimply := prior}

def rich (I D : TransferRole → Prop) :=
  UniqueDescription model false profile transferAct potency (transferMore true) prior component
    composite matterForm infinite eternal I D

/-- A sufficient test and two necessary tests. They are assumptions on an
otherwise free proposed extension. In particular no existence clause. -/
def admissible (I D N : TransferRole → Prop) :=
  Recognize model false profile transferAct potency (transferMore true) prior component
    composite matterForm infinite eternal I D N ∧
  GodIsMaximalInBeing N profile.InAct (transferMore true) profile.esse ∧
  GodHasIntellect N I

/-- Material producer with intellect on both accounts. Only the source
changes. These are assignments of HasIntellect, not theories of its exercise. -/
def mind (b : Bool) (x : TransferRole) : Prop :=
  x = .producer ∨ (b = true ∧ x = .source)

def events (N : Bool → TransferRole → Prop) :=
  inputs (fun _ => model) (fun _ => false) (fun _ => grades) (fun _ => component) N

/-- The noncognitive account satisfies a positive restriction on intellect.
The other one need not extend intellect to the immaterial recipient. -/
def Test : Prop :=
  NominalGod profile.InAct (transferMore true) profile.CausesIn profile.esse component .source ∧
  (∀ b, mind b .producer ∧ profile.CausesIn .source .producer profile.esse ∧
    ¬ ImmaterialIsIntellectualReading matterForm (mind b) component) ∧
  IntellectOnlyInMaterialCompositesReading matterForm (mind false) component ∧
  (∀ I D, WillFollowsIntellectReading I D →
    (rich I D ↔ I .source) ∧ (∃ N, admissible I D N) ∧
    ∀ N, admissible I D N → ∀ x, N x ↔ x = .source ∧ I .source) ∧
  (∃ N : Bool → TransferRole → Prop, ∀ b, admissible (mind b) (mind b) (N b)) ∧
  ∀ N : Bool → TransferRole → Prop, (∀ b, admissible (mind b) (mind b) (N b)) →
    (∀ i, events N i = if i = 10 then {true} else univ) ∧
    {b | GodExists (N b)} = {true}

/-- Use any full-support probability measure, with no favored price for
withholding. Denial and assent have the same evidential standard. -/
def Answers : Prop :=
  ∀ (N : Bool → TransferRole → Prop), (∀ b, admissible (mind b) (mind b) (N b)) →
  ∀ (μ : Measure Bool) [IsProbabilityMeasure μ], (∀ b, 0 < μ.real {b}) →
  let C := {b | GodExists (N b)}
  (∀ i, (∀ k : ℝ, 0 < k → k ≤ 1/2 → Wins (μ.real (events N i)) k) ↔ i ≠ 10) ∧
  (∀ k : ℝ, 0 < k → k < min (μ.real {true}) (μ.real {false}) →
     k < error (μ.real C) 1 ∧ k < error (μ.real C) 0) ∧
  ∀ (k : ℝ) (f : Frame) (a : f.Agent) (r : f.Consideration) (aims : f.Preference → Prop)
    (code : Set Bool → f.Content) (actual : Bool), 0 < k → k ≤ 1/2 →
    Standard μ k f a r aims code actual → OrdinaryDefinition f → GoalRelativeForce f aims →
    (Verdict μ k f a r code actual (events N) C ↔ 1 - k < μ.real {true}) ∧
    (ForBelief f a r code Cᶜ ↔ μ.real {true} < k)

end Control
end TruthCore.Logic.NamingAssent
