module

public import TruthCore.Modal.PopulationRequirements
public import TruthCore.Causality.RetainedGround
public import TruthCore.Causality.NecessarilyUnderived

/-! Analyst test of the population rules on actual concrete grounds.
Attribution deferred. Only presence is tested away from the base world. -/

@[expose] public section
namespace TruthCore.Causality.RootRequirements
open TruthCore.Modal.PopulationRequirements
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual (AbsenceAmalgamation)
open BruteFoundationBoundary (Profile)
open NecessaryRootFork (ActualConcrete ActualRoot)
open CogitoNecessaryConcrete (ActualConcreteGround)
open RetainedGround (Shared Retention)
open SubtractionArgument (ConcretePresence)
open NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open ActualRootUniqueness (UniqueActualRootAt)
open NecessarilyUnderived (ActualReflexive)

def actual {W B : Type} (m : Profile W B) (w : W) : Rules B where
  required := {{x | ActualConcrete m w x}}
  triggered x := {A | ActualConcrete m w x ∧ A.Nonempty ∧
    A = {y | ActualConcreteGround m w y x}}

def Calibration : Prop :=
  ∀ (W B : Type) (m : Profile W B) (w : W),
    (Sound (actual m w) m.ontic.frame (ConcretePresence m) w ↔
      Shared m w ∧ Retention m w) ∧
    (NecessaryActualRootAt m w →
      Survival (actual m w) m.ontic.frame (ConcretePresence m) w) ∧
    (∀ n, ActualRoot m w n →
      (DirectedRequirements (actual m w) →
        (∀ x, ActualConcrete m w x → Forces (actual m w) x n) ∧
        UniqueActualRootAt m w ∧
        (∀ x, ActualConcrete m w x → x ≠ n → ∃! y, ActualConcreteGround m w y x) ∧
        (Shared m w → Retention m w → NecessaryActualRootAt m w)) ∧
      (ActualReflexive m.ontic w → Shared m w →
        Thinning (actual m w) m.ontic.frame (ConcretePresence m) w →
        (AbsenceAmalgamation m.ontic.frame (ConcretePresence m) w ↔
          NecessaryActualRootAt m w) ∧
        (NecessaryActualRootAt m w → UniqueActualRootAt m w)))

open RetainedGround.Model (fork Alternation)

def AlternationTest : Prop :=
  Alternation ∧
    Sound (actual fork none) fork.ontic.frame (ConcretePresence fork) none ∧
    Survival (actual fork none) fork.ontic.frame (ConcretePresence fork) none ∧
    ¬ DirectedRequirements (actual fork none) ∧
    ¬ Thinning (actual fork none) fork.ontic.frame (ConcretePresence fork) none ∧
    ¬ AbsenceAmalgamation fork.ontic.frame (ConcretePresence fork) none

end TruthCore.Causality.RootRequirements
