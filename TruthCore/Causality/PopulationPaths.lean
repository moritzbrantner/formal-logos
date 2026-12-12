module

public import TruthCore.Causality.RootPanel
public import TruthCore.Causality.SourceForest

/-! Analyst comparison of populations at alternatives to one world.
Only the inclusion graph is traversed. Its edges assert neither accessibility
between the alternatives nor any causal connection. Attribution deferred. -/

@[expose] public section
namespace TruthCore.Causality.PopulationPaths
open TruthCore.Modal (Frame)
open TruthCore.Isabelle.AFP.NotesOnGoedel.GoedelVariantHOML1 (ExistsAt)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual (AbsenceAmalgamation)
open BruteFoundationBoundary (Profile)
open NecessaryRootFork (ActualRoot)
open NecessarilyUnderived (ActualReflexive)
open NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open SubtractionArgument (ConcretePresence NoNewcomer SubtractableAt)
open RootCoexistence (Local Stable Together)
open RootReplacement (Reflected)

variable {W B : Type}

/-- Any two successors can be joined by a finite sequence of successors
whose consecutive populations are comparable by inclusion. -/
def Linked (F : Frame W) (p : ExistsAt W B) (w : W) : Prop :=
  SourceForest.WeaklyConnected (Node := {u // F.access w u})
    ⟨fun u v => ∀ x, p x u.val → p x v.val⟩

/-- If all concrete individuals present at one accessible world also
exist at another, the former's roots remain roots at the latter.
Equal populations count in both directions. -/
def Upward (m : Profile W B) (w : W) : Prop :=
  ∀ u v, m.ontic.frame.access w u → m.ontic.frame.access w v →
    NoNewcomer m v u → ∀ x, ActualRoot m u x → ActualRoot m v x

namespace Control
open RetainedGround.Model (table pair)
open RootCoexistence.Model (emptyHere)
open CogitoNecessaryConcrete (ActualConcreteGround)

/-- One root and either one or both dependents. -/
def growth : Profile (Option Bool) (Option Bool) :=
  table (fun v x => x = none ∨ v = none ∨ x = v) (fun y x => y = none ∧ x ≠ none)

/-- Two incomparable populations with just one common individual. -/
def split (edge : Option Bool → Option Bool → Prop) : Profile Bool (Option Bool) :=
  table (fun v x => x = none ∨ x = some v) edge

def exchange := split (fun y x => y ≠ none ∧ x = none)
def fixed := split (fun y x => y = none ∧ x ≠ none)
def change := split (fun y x => (y = none ∧ x = some false) ∨ (y = some true ∧ x = none))

def Tests : Prop :=
  (let w := some false
   ActualReflexive growth.ontic w ∧ Local growth w ∧ Upward growth w ∧
   Linked growth.ontic.frame (ConcretePresence growth) w ∧
   ¬ AbsenceAmalgamation growth.ontic.frame (ConcretePresence growth) w ∧
   ¬ SubtractableAt growth w ∧ (∀ v, ActualRoot growth v none) ∧
   (∀ i, ActualConcreteGround growth (some i) none (some i)) ∧
   NecessaryActualRootAt growth w) ∧
  (Local exchange false ∧ Stable exchange false ∧ Upward exchange false ∧
   (∀ v, ActualRoot exchange v (some v) ∧ ActualConcreteGround exchange v (some v) none) ∧
   ¬ Linked exchange.ontic.frame (ConcretePresence exchange) false ∧
   ¬ Together exchange false ∧ ¬ NecessaryActualRootAt exchange false) ∧
  (Local fixed false ∧ Stable fixed false ∧ (∀ v, ActualRoot fixed v none) ∧
   ¬ Linked fixed.ontic.frame (ConcretePresence fixed) false ∧
   Together fixed false ∧ NecessaryActualRootAt fixed false) ∧
  (Local change false ∧ Upward change false ∧ ¬ Stable change false) ∧
  (let m := pair true
   let w := some true
   Local m w ∧ Linked m.ontic.frame (ConcretePresence m) w ∧
   Reflected m w ∧ ¬ Upward m w ∧ ¬ NecessaryActualRootAt m w) ∧
  (let m := pair false
   Linked m.ontic.frame (ConcretePresence m) none ∧ Upward m none ∧
   ¬ Local m none ∧ ¬ NecessaryActualRootAt m none) ∧
  (Local emptyHere false ∧ Linked emptyHere.ontic.frame (ConcretePresence emptyHere) false ∧
   Upward emptyHere false ∧ ¬ ActualReflexive emptyHere.ontic false ∧
   ¬ NecessaryActualRootAt emptyHere false)

end Control
end TruthCore.Causality.PopulationPaths
