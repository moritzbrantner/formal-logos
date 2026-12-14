module

public import TruthCore.Causality.DirectRootSupply
public import TruthCore.Explanation.AbstractValueFoundation

/-! Analyst restriction on direct reasons. Attribution deferred.
This places no condition on the existence fact of a ground entering the
reasons for a necessary individual. See docs/notes/root-alternation.md. -/

@[expose] public section
namespace TruthCore.Explanation.RecipientReturn

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Explanation.AbstractValueFoundation

/-- OPEN. Among pairs present here but absent together somewhere
accessible, the existence of a distinct recipient of esse from an actual
concrete cause does not both explain the cause's existence directly and
entail it throughout the accessible worlds. No root restriction. -/
def NoReverseReason {W B V T R F : Type} (m : Profile W B) (w : W) (g : GradesFrame V B T R)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) : Prop :=
  ¬ ∃ x y, ActualConcrete m w x ∧ m.ontic.ExistsAt w y ∧
    exist y ≠ exist x ∧ y ≠ x ∧ g.CausesIn x y g.esse ∧
    explains w (exist y) (exist x) ∧
    NecessitatesAt (arenaOn m holds exist explains) w (exist y) (exist x) ∧
    ∃ v, m.ontic.frame.access w v ∧ ¬ m.ontic.ExistsAt v x ∧ ¬ m.ontic.ExistsAt v y

end TruthCore.Explanation.RecipientReturn
