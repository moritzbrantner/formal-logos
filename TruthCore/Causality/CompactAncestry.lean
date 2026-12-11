module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Order.Zorn
public import TruthCore.Causality.SelectedAncestry
public import TruthCore.Causality.ConcreteRootAccess
public import TruthCore.Causality.GroundedOccupantRegress

/-! Analyst conditions on the existing actual concrete ancestry at one world.
T specifies which distinctions between candidates are open. No topology on
the candidates follows from the grounding profile or from physical location. -/

@[expose] public section

namespace TruthCore.Causality.CompactAncestry
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Causality.SelectedAncestry (Cone)
open TruthCore.Causality.ConcreteRootAccess (UniversalRootAccess)
open TruthCore.Causality.ClosedGroundingRoots.Control
open TruthCore.Causality.GroundedOccupantRegress

variable {W B : Type}

/-- Each open cover of the actual concrete beings has a finite subcover. -/
def CompactPopulation (m : Profile W B) (w : W) (T : TopologicalSpace B) : Prop :=
  @IsCompact B T {x | ActualConcrete m w x}

/-- For each actual concrete recipient, every candidate outside its complete
finite ancestry has an open neighbourhood disjoint from that ancestry. -/
def ClosedCones (m : Profile W B) (w : W) (T : TopologicalSpace B) : Prop :=
  ∀ x, ActualConcrete m w x → @IsClosed B T {y | Cone m w x y}

/-- Add a common supplier to the successor chain. The topology is the usual
one-point compactification of the discrete natural numbers. -/
def LimitTest : Prop :=
  let T : TopologicalSpace (Option Nat) := inferInstanceAs (TopologicalSpace (OnePoint Nat))
  CompactPopulation limitGrounder () T ∧ ClosedCones limitGrounder () T ∧
  ActualConcreteGroundingAcyclicAt limitGrounder () ∧
  UniversalRootAccess limitGrounder () ∧ LimitGrounderControl

/-- On the unchanged all-located successor chain, isolate each topological
premise. No choice of topology makes the two true together. -/
def SuccessorTest : Prop :=
  SuccessorControl ∧ ¬ UniversalRootAccess successorProfile () ∧
  ClosedCones successorProfile () ⊥ ∧ CompactPopulation successorProfile () ⊤ ∧
  ∀ T, ¬ (CompactPopulation successorProfile () T ∧ ClosedCones successorProfile () T)

end TruthCore.Causality.CompactAncestry
