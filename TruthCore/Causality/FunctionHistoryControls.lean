module

public import TruthCore.Causality.FunctionHistory

/-!
Concrete reserve/retention calibration and scope controls. These are mechanisms
and local fact interpretations, not new structural A4 worldmodels. The
essential-function control grants an intrinsic base without treating it as a
selected function with its history omitted. The infinite control has distinct
tokens and strict acyclic priority; its natural-number indices run toward the
past, not toward later chronological dates.
-/

@[expose] public section
namespace TruthCore.Causality.FunctionHistory

namespace MechanismControl
open TruthCore.Metaethics.OrganizationalMaintenance (Input)

/-- Both variants initially occur. The true variant has native capacity for
two generations, then is damaged. The false variant has none. Every retention
trial has the same unaided challenge; no mental or semantic selector occurs. -/
def history : History where
  initial := fun _ => true
  heritable := fun _ _ => true
  input := fun n v => { capacity := if v && decide (n < 2) then 2 else 0 }

def withoutBenefit : History :=
  { history with input := fun _ _ => { capacity := 0 } }

def withoutInheritance : History :=
  { history with heritable := fun _ _ => false }

/-- Current performance, prior selection and initial competent activity differ
in one actual computed history. The selected generation-2 token malfunctions
before disappearing at generation 3. Incidental emission cannot change the
fixed reserve test. No truth-evaluable cognition is inferred from this role. -/
def Certificate : Prop :=
  challengeReserve {} = 4 ∧
  challengeReserve { capacity := 0, help := 2 } = 0 ∧
  (∀ i : Input, challengeReserve { i with emission := false } =
    challengeReserve { i with emission := true }) ∧
  present history 0 true = true ∧ present history 0 false = true ∧
  benefit history 0 true = true ∧ benefit history 0 false = false ∧
  RetentionLink history (0, true) (1, true) ∧
  ¬ Selected history (0, true) ∧ Selected history (1, true) ∧
  Selected history (2, true) ∧ benefit history 2 true = false ∧
  present history 3 true = false ∧ present history 1 false = false ∧
  retentionProbe history 0 true true = true ∧
  retentionProbe history 0 true false = false ∧
  present withoutBenefit 1 true = false ∧ present withoutInheritance 1 true = false ∧
  (consumer history).SelectedFor (2, true) () () ∧
  ¬ (consumer history).SuccessCondition () () (history.input 2 true) ∧
  AcquisitionConsequence history ∧
  HistoryAdapter.Certificate history

end MechanismControl

namespace CoverageControl
open TruthCore.Explanation.PSRStrength (Arena)

/-- Facts 0,1,2: prior productive capacity (or essential function), successful
output, later acquired function. Changing the eligible class changes WHICH
coverage premise fails, not the fact relation. The narrow class includes only
the acquired function; the broad class also admits the intrinsic base. -/
def finite : Arena Unit Unit (Fin 3) where
  ontic := {
    frame := ⟨fun _ _ => True⟩
    ExistsAt := fun _ _ => True
    Causes := fun _ _ _ => False }
  holds := fun _ _ => True
  exist := fun _ => 0
  explains := fun _ p q => p < q
  conjunct := fun _ _ => False

def narrow (f : Fin 3) : Prop := f = 2
def broad (f : Fin 3) : Prop := f = 0 ∨ f = 2
def finiteOutput (f : Fin 3) : Prop := f = 1

/-- Strict reverse natural order supplies an infinite sequence of distinct
earlier tokens. Even facts are functions, odd facts successful outputs.
Every function has a historical ground and every relevant output has an
earlier function; the composed ancestry is not accessible. -/
def infinite : Arena Unit Unit Nat where
  ontic := finite.ontic
  holds := fun _ _ => True
  exist := fun _ => 0
  explains := fun _ p q => q < p
  conjunct := fun _ _ => False

def infiniteFunction (n : Nat) : Prop := n % 2 = 0
def infiniteOutput (n : Nat) : Prop := n % 2 = 1

def Certificate : Prop :=
  HistoricalCoverage finite () narrow finiteOutput ∧
  AccessibleFunction finite () narrow finiteOutput ∧
  ¬ GroundingActivityCovered finite () narrow finiteOutput ∧
  GroundingActivityCovered finite () broad finiteOutput ∧
  AccessibleFunction finite () broad finiteOutput ∧
  ¬ HistoricalCoverage finite () broad finiteOutput ∧
  HistoricalCoverage infinite () infiniteFunction infiniteOutput ∧
  GroundingActivityCovered infinite () infiniteFunction infiniteOutput ∧
  (∃ f, infiniteFunction f) ∧
  (∀ p q, infinite.explains () p q → ¬ infinite.explains () q p) ∧
  (∀ p q r, infinite.explains () p q → infinite.explains () q r →
    infinite.explains () p r) ∧
  ¬ AccessibleFunction infinite () infiniteFunction infiniteOutput

end CoverageControl

end TruthCore.Causality.FunctionHistory
