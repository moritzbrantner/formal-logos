module

public import TruthCore.Causality.PopulationPaths

/-! Analyst comparison of direct concrete existential grounds at alternatives
to one base. A ground need not be a temporal or material origin. Attribution
deferred. No pairwise accessibility or inclusion of populations is assumed. -/

@[expose] public section
namespace TruthCore.Causality.SharedOrigins
open BruteFoundationBoundary (Profile)
open NecessaryRootFork (ActualConcrete ActualRoot)
open CogitoNecessaryConcrete (ActualConcreteGround)
open ConcreteExistentialSupply (graph)
open NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open RootCoexistence (Local)
open RetainedGround (Retention)
open SubtractionArgument (NoNewcomer ConcretePresence)

variable {W B : Type}

/-- Start with a concrete recipient grounded at both worlds, admitting
descent among the concrete individuals at the first. -/
def Start (m : Profile W B) (u v : W) : Prop :=
  ∃ x : {x // ActualConcrete m u x}, m.ontic.ExistsAt v x.val ∧
    (∃ y, ActualConcreteGround m u y x.val) ∧ (∃ y, ActualConcreteGround m v y x.val) ∧
    Acc (graph m u).edge x

/-- At every shared concrete individual with a ground on either side,
some ground from the first side passes the test at the second. -/
def Keep (m : Profile W B) (test : W → B → B → Prop) (u v : W) : Prop :=
  ∀ x, ActualConcrete m u x → m.ontic.ExistsAt v x →
    ((∃ y, ActualConcreteGround m u y x) ∨ ∃ y, ActualConcreteGround m v y x) →
      ∃ y, ActualConcreteGround m u y x ∧ test v y x

/-- Paths may traverse an ordered step in either direction. -/
def Paths (m : Profile W B) (w : W) (test : W → B → B → Prop) : Prop :=
  SourceForest.WeaklyConnected (Node := {u // m.ontic.frame.access w u})
    ⟨fun u v => Start m u.val v.val ∧ Keep m test u.val v.val⟩

/-- A retained supplier must still ground this very recipient. -/
def Active (m : Profile W B) (w : W) : Prop :=
  Paths m w (ActualConcreteGround m)

/-- It suffices that the supplier still exists. Keep still tests whether
a recipient grounded on the second side has a ground on the first. -/
def Available (m : Profile W B) (w : W) : Prop :=
  Paths m w (fun v y _ => m.ontic.ExistsAt v y)

namespace Control
open RetainedGround.Model (table Role)
open TruthCore.Causality.RetainedGround.Model.Role

/-- A recipient has two suppliers. The world independently selects a
variant of each. The same source grounds all suppliers present. -/
inductive Item | root | supplier (slot variant : Bool) | target
  deriving DecidableEq

open Item
def present (w : Bool × Bool) : Item → Prop
  | supplier i b => b = if i then w.1 else w.2
  | _ => True

def link : Item → Item → Prop
  | root, supplier .. | supplier .., target => True
  | _, _ => False

def grid := table present link

/-- Same roster throughout. Only the active intermediary changes. -/
def switch : Profile Bool Role :=
  { table (fun _ _ => True) RetainedGround.Model.link with
    grounds := fun v y x => RetainedGround.Model.link y x ∧
      (x = recipient → y = middle v) }

/-- In the exchange example add a further recipient of the shared
individual. The ultimate suppliers are still exchanged. -/
def tower : Profile Bool (Option (Option Bool)) :=
  table (fun v x => x = none ∨ ∃ y, x = some y ∧
      PopulationPaths.Control.exchange.ontic.ExistsAt v y)
    (fun y x => (y = some none ∧ x = none) ∨ (∃ b, y = some (some b) ∧ x = some none))

def Tests : Prop :=
  (let w := (false, false)
   Local grid w ∧ Active grid w ∧
   (∀ u v, NoNewcomer grid v u → u = v) ∧
   ¬ PopulationPaths.Linked grid.ontic.frame (ConcretePresence grid) w ∧
   (∀ v, ActualRoot grid v root ∧ ∃ y, ActualConcreteGround grid v y target) ∧
   (∀ y, ActualConcreteGround grid w y target → ¬ grid.ontic.ExistsAt (true, true) y) ∧
   ¬ Retention grid w ∧ NecessaryActualRootAt grid w) ∧
  (Local switch false ∧ Available switch false ∧ ¬ Active switch false ∧
   (∀ v, ActualConcreteGround switch v (middle v) recipient) ∧
   NecessaryActualRootAt switch false) ∧
  (Local tower false ∧ Start tower false true ∧
   (∀ v, ActualRoot tower v (some (some v)) ∧
     ActualConcreteGround tower v (some (some v)) (some none) ∧
     ActualConcreteGround tower v (some none) none) ∧
   ¬ Available tower false ∧ ¬ NecessaryActualRootAt tower false)

end Control
end TruthCore.Causality.SharedOrigins
