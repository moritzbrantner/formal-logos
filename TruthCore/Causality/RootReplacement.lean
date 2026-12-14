module

public import TruthCore.Causality.RootCoexistence
public import TruthCore.Logic.ExcludedMiddle
public import Mathlib.Topology.Compactness.Compact

/-! Analyst comparison of partial and complete subtraction at the base.
Individuals are identical across worlds. The topology describes which
sets of worlds are open. It carries no causal or modal laws. -/

@[expose] public section
namespace TruthCore.Causality.RootReplacement
open BruteFoundationBoundary (Profile)
open NecessaryRootFork (ActualConcrete ActualRoot)
open ActualRootUniqueness (UniqueActualRootAt)
open NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open SubtractionArgument (NoNewcomer SubtractableAt)

variable {W B : Type}

/-- Among accessible populations made entirely of actual concrete
individuals, each has some local root. -/
def Supplied (m : Profile W B) (w : W) : Prop :=
  ∀ v, m.ontic.frame.access w v → NoNewcomer m w v → ∃ y, ActualRoot m v y

/-- In such a population a local root was already a root at the base.
No persistence of particular grounds is required. -/
def Reflected (m : Profile W B) (w : W) : Prop :=
  ∀ v, m.ontic.frame.access w v → NoNewcomer m w v →
    ∀ y, ActualRoot m v y → ActualRoot m w y

def missing (m : Profile W B) (w : W) (x : B) : Set W :=
  {v | m.ontic.frame.access w v ∧ ¬ m.ontic.ExistsAt v x}

def outsiders (m : Profile W B) (w : W) : Set B :=
  {y | m.concrete y ∧ ¬ m.ontic.ExistsAt w y}

/-- For each possible absence and each finite list of concrete
outsiders, the absence can be realized without any of that list. -/
def Avoid (m : Profile W B) (w : W) : Prop :=
  ∀ x, ActualConcrete m w x → (missing m w x).Nonempty →
    ∀ s : Set B, s ⊆ outsiders m w → s.Finite →
      ∃ v ∈ missing m w x, ∀ y ∈ s, ¬ m.ontic.ExistsAt v y

def CompactLoss (m : Profile W B) (w : W) (T : TopologicalSpace W) : Prop :=
  ∀ x, ActualConcrete m w x → @IsCompact W T (missing m w x)

def OpenArrival (m : Profile W B) (w : W) (T : TopologicalSpace W) : Prop :=
  ∀ y ∈ outsiders m w, @IsOpen W T {v | m.ontic.ExistsAt v y}

/-- A price of losing the actual root even before assuming avoidance.
A single finite set covers all the accessible worlds losing it. -/
def Cover : Prop :=
  ∀ {W B : Type} (m : Profile W B) (w : W) (T : TopologicalSpace W),
    UniqueActualRootAt m w → Supplied m w → Reflected m w →
    CompactLoss m w T → OpenArrival m w T →
    ∀ x, ActualRoot m w x → (missing m w x).Nonempty →
      ∃ s : Set B, s ⊆ outsiders m w ∧ s.Finite ∧
        ∀ v ∈ missing m w x, ∃ y ∈ s, m.ontic.ExistsAt v y

namespace Control
open RetainedGround.Model (table swap pair)
open RootCoexistence (Local Stable)
open RootCoexistence.Model (demotion)

/-- An infinite supply of mutually exclusive candidates. -/
def exchange : Profile Nat Nat := table (· = ·) (fun _ _ => False)

/-- The root is fixed. At most one extra individual exists at a time,
and all extras can be absent together. -/
def spare : Profile (Option Bool) (Option Bool) :=
  table (fun v x => x = none ∨ x = v) (fun y x => y = none ∧ x ≠ none)

def Tests : Prop :=
  (Supplied (pair false) (some false) ∧ ¬ Local (pair false) (some false)) ∧
  (Local exchange 0 ∧ Stable exchange 0 ∧ UniqueActualRootAt exchange 0 ∧
    Supplied exchange 0 ∧ Reflected exchange 0 ∧ Avoid exchange 0 ∧
    ¬ SubtractableAt exchange 0 ∧ ¬ NecessaryActualRootAt exchange 0 ∧
    OpenArrival exchange 0 ⊥ ∧ ¬ CompactLoss exchange 0 ⊥ ∧
    CompactLoss exchange 0 ⊤ ∧ ¬ OpenArrival exchange 0 ⊤) ∧
  (UniqueActualRootAt demotion true ∧ Supplied demotion true ∧
    SubtractableAt demotion true ∧ ¬ Reflected demotion true ∧
    ¬ NecessaryActualRootAt demotion true) ∧
  (UniqueActualRootAt swap false ∧ Supplied swap false ∧ Reflected swap false ∧
    CompactLoss swap false ⊥ ∧ OpenArrival swap false ⊥ ∧
    ¬ Avoid swap false ∧ ¬ NecessaryActualRootAt swap false) ∧
  (UniqueActualRootAt spare (some false) ∧ Supplied spare (some false) ∧
    Reflected spare (some false) ∧ CompactLoss spare (some false) ⊥ ∧
    OpenArrival spare (some false) ⊥ ∧ Avoid spare (some false) ∧
    (missing spare (some false) (some false)).Nonempty ∧
    some true ∈ outsiders spare (some false) ∧
    spare.ontic.ExistsAt (some true) (some true) ∧
    NecessaryActualRootAt spare (some false))

end Control
end TruthCore.Causality.RootReplacement
