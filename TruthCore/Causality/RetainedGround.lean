module

public import TruthCore.Causality.ActualCommonRoot
public import TruthCore.Causality.ActualRootUniqueness
public import TruthCore.Causality.ConcreteExistentialSupply
public import TruthCore.Causality.GradesFrame
public import TruthCore.Causality.Round2ExistenceAct
public import TruthCore.Causality.ExistenceActuality
public import TruthCore.Causality.SubtractionArgument
public import TruthCore.Causality.ClosedGroundingRoots

/-! Analyst comparison of possible populations in the same grounding profile.
Use literal identity across worlds. Retaining a ground means the individual
exists there. It need not exercise the same role there. -/

@[expose] public section
namespace TruthCore.Causality.RetainedGround
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.ActualCommonRoot (ActualCommonRootAt)
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Causality.ConcreteExistentialSupply (graph)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.Round2ExistenceAct (ActOfEsseSufficesForExistenceAt)
open TruthCore.Causality.SubtractionArgument (ConcretePresence NoNewcomer)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual (DeDicto)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)

variable {W B T R : Type}

/-- Each accessible population includes someone concrete from here.
Different populations may retain different individuals. -/
def Shared (m : Profile W B) (w : W) : Prop :=
  DeDicto m.ontic.frame (fun x v => ActualConcrete m w x ∧ m.ontic.ExistsAt v x) w

/-- At each accessible world some retained individual admits descent
in the actual graph. The selected individual can depend on the world. -/
def SharedStart (m : Profile W B) (w : W) : Prop :=
  ∀ v, m.ontic.frame.access w v →
    ∃ x : {x // ActualConcrete m w x}, m.ontic.ExistsAt v x.val ∧ Acc (graph m w).edge x

/-- Conditional on an actual recipient and at least one actual concrete
ground, a world retaining the recipient retains some such ground.
The ground may vary and new individuals are allowed. -/
def Retention (m : Profile W B) (w : W) : Prop :=
  ∀ x, ActualConcrete m w x → (∃ y, ActualConcreteGround m w y x) →
    ∀ v, m.ontic.frame.access w v → m.ontic.ExistsAt v x →
      ∃ y, ActualConcreteGround m w y x ∧ m.ontic.ExistsAt v y

/-- One fixed dictionary covers existence at every successor. Only the
world-independent fields of G enter this open premise. -/
def Across (m : Profile W B) (w : W) (G : GradesFrame W B T R) : Prop :=
  ∀ v, m.ontic.frame.access w v → ExistingInActAt m.ontic G.InAct G.esse v

/-- Two conditional comparisons. A direct common root suffices for
the converse, and the extra actuality assumptions exclude newcomers. -/
def Comparisons : Prop :=
  (∀ (W B : Type) (m : Profile W B) (w : W), ActualCommonRootAt m w →
    (NecessaryActualRootAt m w ↔ SharedStart m w ∧ Retention m w)) ∧
  (∀ (W B T R : Type) (m : Profile W B) (w : W) (G : GradesFrame W B T R),
    Across m w G → ActOfEsseSufficesForExistenceAt m.ontic G.InAct G.esse w →
      ∀ v, m.ontic.frame.access w v → NoNewcomer m w v) ∧
  (∀ (W B T R : Type) (m : Profile W B) (w : W) (G : GradesFrame W B T R),
    ExistingInActAt m.ontic G.InAct G.esse w →
    (∀ v, m.ontic.frame.access w v → ActOfEsseSufficesForExistenceAt m.ontic G.InAct G.esse v) →
      ∀ x, m.ontic.ExistsAt w x → NecessaryAt m.ontic w x)

namespace Model
open TruthCore.Causality.ClosedGroundingRoots.Control (limitGrounder)

/-- All candidates count as concrete in the models. Actual edges are
restricted to endpoints present together. The ontic cause field is empty. -/
def table (E : W → B → Prop) (edge : B → B → Prop) : Profile W B where
  ontic := {frame := ⟨fun _ _ => True⟩, ExistsAt := E, Causes := fun _ _ _ => False}
  concrete := fun _ => True
  grounds := fun v y x => E v y ∧ E v x ∧ edge y x

def pair (linked : Bool) : Profile (Option Bool) Bool :=
  table (fun w x => w = none ∨ w = some x) (fun y x => linked = true ∧ y = true ∧ x = false)

def swap : Profile Bool Bool := table (· = ·) (fun _ _ => False)

/-- Keep the existing limit grounder at false but omit the limit at true. -/
def chain : Profile Bool (Option Nat) :=
  table (fun v x => v = false ∨ x ≠ none) (limitGrounder.grounds ())

inductive Role
  | source | middle (side : Bool) | recipient
  deriving DecidableEq

open Role
def present (v : Option Bool) : Role → Prop
  | middle b => v = none ∨ v = some b
  | _ => True

def link : Role → Role → Prop
  | source, middle _ => True
  | middle _, recipient => True
  | _, _ => False

def fork : Profile (Option Bool) Role := table present link

/-- A necessary recipient has two alternative intermediaries, neither
necessary. Their common actual ground is the necessary root. -/
def Alternation : Prop :=
  ActualGroundingWF fork none ∧ UniqueActualRootAt fork none ∧
    Shared fork none ∧ Retention fork none ∧ NecessaryActualRootAt fork none ∧
    NecessaryAt fork.ontic none recipient ∧
    (∀ y, ActualConcreteGround fork none y recipient → ¬ NecessaryAt fork.ontic none y) ∧
    (∀ v, ∃ y, ActualConcreteGround fork v y recipient)

def Omissions : Prop :=
  (ActualGroundingWF swap false ∧ UniqueActualRootAt swap false ∧ Retention swap false ∧
    DeDicto swap.ontic.frame (ConcretePresence swap) false ∧ ¬ Shared swap false ∧
    ¬ NecessaryActualRootAt swap false) ∧
  (ActualGroundingWF (pair false) none ∧ Shared (pair false) none ∧
    Retention (pair false) none ∧ ¬ UniqueActualRootAt (pair false) none ∧
    ¬ NecessaryActualRootAt (pair false) none) ∧
  (ActualGroundingWF (pair true) none ∧ Shared (pair true) none ∧
    UniqueActualRootAt (pair true) none ∧ ¬ Retention (pair true) none ∧
    ¬ NecessaryActualRootAt (pair true) none) ∧
  (Shared chain false ∧ ActualCommonRootAt chain false ∧ UniqueActualRootAt chain false ∧
    Retention chain false ∧ ¬ SharedStart chain false ∧ ¬ ActualGroundingWF chain false ∧
    ¬ NecessaryActualRootAt chain false)
end Model
end TruthCore.Causality.RetainedGround
