module

public import TruthCore.Causality.Round3CogitoBase
public import TruthCore.Causality.TermSenseForks3

@[expose] public section

namespace TruthCore.Results.Causality.AdoptedMovedPotency

open TruthCore.Causality.Round3CogitoBase
open TruthCore.Causality.TermSenseForks

/-- The adopted universal from the motion analysis alone: if being moved in a
respect is the actualization, qua potential, of an unactualized capacity for
it, then whatever is moved is in adopted potency (capable and not in act).
No analysis of an independent potency predicate is used: adopted potency is
defined as capacity without act. -/
theorem movedOnlyAsInAdoptedPotencyFromCapacity {Being Respect : Type}
    (MovedIn InAct CanBe ActualizedQuaPotential : Being → Respect → Prop)
    (hMotion : BeingMovedIsActualizationOfUnactualizedCapacity
      MovedIn InAct CanBe ActualizedQuaPotential) :
    MovedOnlyAsInAdoptedPotency MovedIn InAct CanBe := by
  intro x r hMoved
  exact ((hMotion x r).mp hMoved).1

/-- Control: without the motion analysis the adopted universal can fail. One
tuple, moved but without the capacity. -/
theorem movedOnlyAsInAdoptedPotencyControl :
    ¬ @MovedOnlyAsInAdoptedPotency Unit Unit
      (fun _ _ => True) (fun _ _ => False) (fun _ _ => False) := by
  intro h
  exact (h () () trivial).1

end TruthCore.Results.Causality.AdoptedMovedPotency
