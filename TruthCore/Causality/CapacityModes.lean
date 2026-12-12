module

public import TruthCore.Causality.RootPerfectionExclusion
public import TruthCore.Causality.SourceGrades

/-! Analyst comparison for the positive root. A profile lists respects
possessed formally. Admissibility compares profiles at fixed productive
powers of the source. It is an input, with no closure rule built in.
Extension compares alternatives, without a change through time. -/

@[expose] public section
namespace TruthCore.Causality.CapacityModes
open BruteFoundationBoundary (Profile)
open NecessaryRootFork (ActualRoot ActualConcrete)
open RootPerfectionExclusion (ActualProfile NoUnexplainedAbsenceAtRoots)
open SourceIntellectControls (HasCompatibleExtension)
open TermSenseForks (ActFrame)
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae

variable {W B R : Type}

/-- Explicit reading of the route's mode-open dictionary. -/
def Inclusive (act : B → R → Prop) (F : ActFrame B R) : Prop :=
  ∀ x r, act x r ↔ F.InActFormallyOrVirtually x r

/-- Each designated respect has a formal instance here. Formal
possession suffices for the corresponding capacity. -/
def Examples (m : Profile W B) (w : W) (F : ActFrame B R) (i v : R)
    (HasIntellect HasWill : B → Prop) : Prop :=
  (∃ x, ActualConcrete m w x ∧ F.InActFormally x i) ∧
  (∃ x, ActualConcrete m w x ∧ F.InActFormally x v) ∧
  (∀ x, F.InActFormally x i → HasIntellect x) ∧
  (∀ x, F.InActFormally x v → HasWill x)

/-- Compare only profiles whose members occur somewhere in the dictionary.
The bound does not require that any one bearer has them together. -/
def Bounded (act : B → R → Prop) (A : Set R → Prop) (q : Set R) : Prop :=
  A q ∧ ∀ r ∈ q, ∃ x, act x r

/-- At fixed productive powers a proper admissible enlargement of a
root's formal profile must bring a previously uncovered respect. -/
def GainVisible (m : Profile W B) (w : W) (act : B → R → Prop)
    (F : ActFrame B R) (A : Set R → Prop) : Prop :=
  ∀ n, ActualRoot m w n → ∀ q, A q → ActualProfile F.InActFormally n ⊆ q →
    (∀ r ∈ q, act n r) → q ⊆ ActualProfile F.InActFormally n

/-- Joint feasibility with what the root already has, tested separately
for each selected productive power. -/
def CanInclude (m : Profile W B) (w : W) (act : B → R → Prop)
    (F : ActFrame B R) (A : Set R → Prop) (i v : R) : Prop :=
  ∀ n, ActualRoot m w n → ∀ r, r = i ∨ r = v → F.InActVirtually n r →
    HasCompatibleExtension (Bounded act A) (ActualProfile F.InActFormally n) r

def Comparison : Prop :=
  ∀ {W B R : Type} (m : Profile W B) (w : W) (act : B → R → Prop)
    (F : ActFrame B R) (A : Set R → Prop),
    (∀ n, ActualRoot m w n → IsPerfect act n) →
    (GainVisible m w act F A ↔
      NoUnexplainedAbsenceAtRoots m w (Bounded act A) F.InActFormally)

namespace Control
open SourceGrades.Control (world)

inductive Kind where
  | esse | source | understanding | choice
  deriving DecidableEq
open Kind

def given (r : Kind) := r ≠ source
def act (x : Nat) (r : Kind) := x = 0 ∨ given r
def cause (c x : Nat) (r : Kind) := c = 0 ∧ x ≠ 0 ∧ given r
def capacity (k : Prop) (x : Nat) := x ≠ 0 ∨ k

def formal (i v : Prop) (x : Nat) (r : Kind) : Prop :=
  match r with
    | esse => True
    | source => x = 0
    | understanding => capacity i x
    | choice => capacity v x

/-- Stipulate a higher mode for the unique supplier marked by source
when it produces the respect without having it in the same form.
The cause relation alone entails no such interpretation. -/
def modes (i v : Prop) : ActFrame Nat Kind where
  InActFormally := formal i v
  InActVirtually x r := formal i v x source ∧ (∃ y, cause x y r) ∧ ¬ formal i v x r
  InPotency := fun _ _ => False
  MovedIn := fun _ _ => False
  MovesIn := fun _ _ _ => False

def visible (i v : Prop) (A : Set Kind → Prop) :=
  GainVisible world () act (modes i v) A
def includeBoth (i v : Prop) (A : Set Kind → Prop) :=
  CanInclude world () act (modes i v) A understanding choice
def freely (_ : Set Kind) : Prop := True
def restricted (q : Set Kind) : Prop :=
  source ∈ q → understanding ∉ q ∧ choice ∉ q

def Tests : Prop :=
  ActualRoot world () 0 ∧ IsPerfect act 0 ∧
  UniversalCauseTransfersPerfections act cause esse ∧
  PerfectionsOfEffectPreexistInCauseReading act cause esse ∧
  (∀ i v : Prop, Inclusive act (modes i v) ∧
    Examples world () (modes i v) understanding choice (capacity i) (capacity v) ∧
    includeBoth i v freely ∧ (visible i v freely ↔ i ∧ v)) ∧
  visible False False restricted ∧ ¬ includeBoth False False restricted
end Control
end TruthCore.Causality.CapacityModes
