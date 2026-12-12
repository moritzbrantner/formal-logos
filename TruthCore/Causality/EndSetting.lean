module

public import TruthCore.Causality.GiverAccess

/-! Analyst comparison for #143. Attribution deferred. For recipient x,
a trial S assigns one objective to each member and the alternative to
each nonmember. The primitive verdict 'choose x d S' says the first
objective governs with executor d. Trials probe which instruction sets
the standard, independently of success in meeting it. They need not be
actual acts or accessible worlds. No new relation of causation. -/

@[expose] public section
namespace TruthCore.Causality.EndSetting
open EsseCauseEfficiency (EfficiencyProfile)
open GiverAccess (givers)
open TruthCore.Latin.Aquinas.SummaTheologiae (PureAct)

variable {B P R D C : Type}

/-- Candidates whose instructions agree with this governing objective. -/
def matchesEnd (S : Set B) (verdict : Prop) : Set B := {b | b ∈ S ↔ verdict}

/-- OPEN. Each efficient total giver to an actual participant sets the
objective across the admitted trials, whichever executor is used. -/
def Direction (q : EfficiencyProfile B P R) (Participated : B → Prop)
    (Total : B → B → R → Prop) (trial : B → Set B → Prop)
    (choose : B → B → Set B → Prop) : Prop :=
  ∀ x, q.InAct x q.esse → Participated x → ∀ g ∈ givers q Total x,
    ∀ d S, trial x S → (g ∈ S ↔ choose x d S)

/-- OPEN. Two admitted assignments distinguish this giver from every
different candidate. No requirement on pairs of other candidates. -/
def Conflicts (q : EfficiencyProfile B P R) (Participated : B → Prop)
    (Total : B → B → R → Prop) (trial : B → Set B → Prop) : Prop :=
  ∀ x, q.InAct x q.esse → Participated x → ∀ g ∈ givers q Total x,
    ∃ S T, trial x S ∧ trial x T ∧
      ∀ b, (b ∈ S ↔ g ∈ S) → (b ∈ T ↔ g ∈ T) → b = g

/-- OPEN. For some executor each such subject grasps each true
restriction to candidates matching the governing objective. Grounded
apprehension of the intersection is a separate matter. -/
def Uptake (q : EfficiencyProfile B P R) (Participated : B → Prop)
    (Total : B → B → R → Prop) (Has : B → D → Prop) (wisdom : D)
    (InPotency : B → R → Prop) (trial : B → Set B → Prop)
    (choose : B → B → Set B → Prop) (only : B → Set B → C)
    (App Ground : B → C → Prop) : Prop :=
  ∀ g x, PureAct InPotency g → Has g wisdom → q.InAct x q.esse →
    Participated x → g ∈ givers q Total x → ∃ d, ∀ S, trial x S →
      givers q Total x ⊆ matchesEnd S (choose x d S) →
      App g (only x (matchesEnd S (choose x d S))) ∧
      Ground g (only x (matchesEnd S (choose x d S)))

namespace Control
open GiverAccess.Control
open TruthCore.Logic.CorrectionCriterion (AdmitsCriterion)

/-- Source or delegate supplies the governing instruction. -/
def policy (s _x _d : Role) (S : Set Role) := s ∈ S

def two (S : Set Role) := S = left ∨ S = right
def directs (s : Role) (A : Range) :=
  Direction q participates total (fun _ => A) (policy s)
def conflicts (A : Range) := Conflicts q participates total (fun _ => A)
def uptake (s : Role) (A H : Range) :=
  Uptake q participates total (has H) () potency (fun _ => A) (policy s) claim (app H) (basis H)

/-- Complete trial record for every executor, including the objective
and the effect under an arbitrary fixed execution rule. -/
def record (A : Range) (run : Role → Prop → Prop) (s d : Role)
    (S : {S : Set Role // A S}) : Prop × Prop :=
  let verdict := policy s .producer d S.val
  (verdict, run d verdict)

/-- All restrictions actually entertained with their cognitive basis,
viewed from an unspecified subject in the joint model. -/
def descriptions (a : Role) (c : Content) := app joint a c ∧ basis joint a c

def Tests : Prop :=
  (directs .source coarse ∧ uptake .source coarse coarse ∧ ¬ conflicts coarse ∧
    common coarse ∧ joins coarse ∧ ¬ access coarse ∧ ¬ knows coarse) ∧
  (conflicts two ∧ uptake .supporter two coarse ∧ ¬ directs .supporter two ∧
    directs .source two ∧ ¬ uptake .source two coarse) ∧
  (uptake .source two separate ∧ access separate ∧ ¬ joins separate ∧ ¬ knows separate) ∧
  (uptake .source two joint ∧ access joint ∧ joins joint ∧ knows joint) ∧
  (∀ run, record coarse run .source = record coarse run .supporter ∧
    ¬ AdmitsCriterion (record coarse run) (· = .source) ∧
    AdmitsCriterion (record two run) (· = .source)) ∧
  (¬ AdmitsCriterion descriptions (· = .source) ∧
    AdmitsCriterion (fun a => (descriptions a, both a)) (· = .source))

end Control
end TruthCore.Causality.EndSetting
