module

public import TruthCore.Causality.InnerIndividuation

/-! Analyst comparison for #143. Attribution deferred. Hold the root
fixed only where it is already present as a root. No occurrence here
puts it at another world. Capacity, tests of it, and occurrence at
each index are separate inputs. -/
@[expose] public section
namespace TruthCore.Causality.StableExercise

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Causality.CapacityInterface (Capacity)
open TruthCore.Causality.IntentionalUnity
open TruthCore.Causality.InnerIndividuation

variable {W B T R O E A P C D : Type}

/-- OPEN. The pair entries describe powers under suitable conditions. -/
def Inventory (m : Profile W B) (w : W) (able : Capacity W B (C × C))
    (nature : B → P) (full : P → D ⊕ (C × C) → Prop) : Prop :=
  ∀ v, v = w ∨ m.ontic.frame.access w v → ∀ x, ActualRoot m v x → ∀ c d,
    full (nature x) (.inr (c,d)) ↔ able.possesses v x (c,d)

/-- OPEN. The worlds under comparison provide exact tests for the
specified powers. Each such pair occurs in some operation of this same
root somewhere among them. Every such occurrence indicates a power
available throughout that range where this bearer is a root. -/
def Trials (m : Profile W B) (w : W) (K : CausalityFrame W B T R)
    (occurs : W → O → Prop) (bearer : O → B) (exercise : O → E)
    (concerns : O → C → Prop) (able : Capacity W B (C × C)) : Prop :=
  ∀ v, v = w ∨ m.ontic.frame.access w v → ∀ x, ActualRoot m v x → ∀ c d,
    able.possesses v x (c,d) ↔ ∃ u, (u = w ∨ m.ontic.frame.access w u) ∧
      ActualRoot m u x ∧ ∃ e o, OperationAt (aligned m K) u occurs bearer exercise x e o ∧
        ObjectOf concerns o c ∧ ObjectOf concerns o d

/-- OPEN. Each occupied exercise index stays occupied wherever that
bearer is a root among the compared worlds. No identity of operations
or condition on their objects enters this requirement. -/
def Recurs (m : Profile W B) (w : W) (K : CausalityFrame W B T R)
    (occurs : W → O → Prop) (bearer : O → B) (exercise : O → E) : Prop :=
  ∀ u, u = w ∨ m.ontic.frame.access w u → ∀ v, v = w ∨ m.ontic.frame.access w v →
    ∀ x, ActualRoot m u x → ActualRoot m v x → ∀ e,
      (∃ o, OperationAt (aligned m K) u occurs bearer exercise x e o) →
      ∃ o, OperationAt (aligned m K) v occurs bearer exercise x e o

/-- OPEN. A single object within reach is actually encountered.
The operation and its exercise index can vary. -/
def SinglesActive (m : Profile W B) (w : W) (K : CausalityFrame W B T R)
    (occurs : W → O → Prop) (bearer : O → B) (exercise : O → E)
    (concerns : O → C → Prop) (able : Capacity W B (C × C)) : Prop :=
  ∀ v, v = w ∨ m.ontic.frame.access w v → ∀ x, ActualRoot m v x → ∀ c,
    able.possesses v x (c,c) →
      ∃ e o, OperationAt (aligned m K) v occurs bearer exercise x e o ∧ ObjectOf concerns o c

namespace Control
open TruthCore.Causality.RetainedGround.Model (table)
open TruthCore.Causality.InnerIndividuation.Control (frame real)
open TruthCore.Causality.PowerIndividuation.Control (fixed seen)

/-- The only bearer present is false, with no grounds at either world.
The frame supplies a designated moment. Alignment replaces its ontology. -/
def model : Profile Bool Bool := table (fun _ x => x = false) (fun _ _ => False)

abbrev Object := Bool × Bool
abbrev Operation := Bool × Bool
def owner (_ : Operation) := false
def whole (_ : Operation) := ()
def coord (axis : Bool) (c : Object) := if axis then c.2 else c.1
def covers (o : Operation) (c : Object) := coord o.1 c = o.2

/-- Select rows at false, columns at true. In the positive comparison
all rows and columns are active together at each world. -/
def active (all : Prop) (v : Bool) (o : Operation) := o.1 = v ∨ all

/-- A common row or column is within reach. This is specified before
choosing the operations active at each world. -/
def able : Capacity Bool Bool (Object × Object) :=
  ⟨fun _ x cd => x = false ∧ (cd.1.1 = cd.2.1 ∨ cd.1.2 = cd.2.2)⟩

def entries (x : Bool) : Option Bool ⊕ (Object × Object) → Prop :=
  Sum.elim (seen fixed x) (able.possesses false x)

def Tests : Prop :=
  (∀ v, ActualRoot model v false) ∧ (∀ d, seen fixed false (some d)) ∧
  Inventory model false able id entries ∧ SimpleRoots model false real ∧
  OperationProfileComplete owner id whole ∧
  (∀ all, IntrinsicAtRoots model false frame (active all) owner id real whole ∧
    Trials model false frame (active all) owner id covers able ∧
    SinglesActive model false frame (active all) owner id covers able) ∧
  (∀ v c, ∃! o, active False v o ∧ covers o c) ∧
  (∀ v k, ∃! o, active False v o ∧ o.2 = k) ∧
  Recurs model false frame (active False) owner Prod.snd ∧
  (∀ (E : Type) (ix : Operation → E), OperationProfileComplete owner ix whole →
    ¬ Recurs model false frame (active False) owner ix ∧
    ¬ SharedExercise model false frame (active False) owner ix covers) ∧
  (∀ (P D : Type) (nature : Bool → P) (full : P → D ⊕ (Object × Object) → Prop),
    ¬ RecordsPairs model false frame (active False) owner id covers nature full) ∧
  Recurs model false frame (active True) owner id ∧
  RecordsPairs model false frame (active True) owner id covers id entries ∧
  ¬ SharedExercise model false frame (active True) owner id covers

end Control
end TruthCore.Causality.StableExercise
