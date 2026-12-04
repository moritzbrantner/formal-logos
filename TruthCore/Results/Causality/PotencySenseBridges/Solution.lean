module

public import TruthCore.Causality.PotencySenseBridges
public import TruthCore.Greek.Aristotle.MetaphysicsIX
public import TruthCore.Alternatives.MegarianMovedPotencyBoundary

@[expose] public section

namespace TruthCore.Results.Causality.PotencySenseBridges

open TruthCore.Causality.PotencySenseBridges
open TruthCore.Greek.Aristotle.Metaphysics (PotencyIsUnactualizedCapacityReading)
open TruthCore.Alternatives.MegarianMovedPotencyBoundary (AnalysisOnMoved)

/-- From the Θ.6 analysis alone: independent potency is adopted potency, in
both directions. -/
theorem independentIsAdoptedFromAnalysis {Being Respect : Type}
    (InAct InPotency CanBe : Being → Respect → Prop)
    (hAnalysis : PotencyIsUnactualizedCapacityReading InAct InPotency CanBe) :
    IndependentPotencyIsAdopted InAct InPotency CanBe := by
  intro x r
  exact hAnalysis x r

/-- From the moved-tuple analysis alone: on moved things, independent potency
implies adopted potency. -/
theorem movedIndependentIsAdoptedFromAnalysisOnMoved {Being Respect : Type}
    (MovedIn InAct InPotency CanBe : Being → Respect → Prop)
    (hAnalysis : AnalysisOnMoved MovedIn InAct InPotency CanBe) :
    MovedIndependentPotencyIsAdopted MovedIn InAct InPotency CanBe := by
  intro x r hMoved hPotency
  exact hAnalysis x r hMoved hPotency

/-- Control: without the analysis the coincidence can fail. One being, one
respect, in act and in independent potency at once. -/
theorem independentIsAdoptedControl :
    ¬ @IndependentPotencyIsAdopted Unit Unit
      (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) := by
  intro h
  exact ((h () ()).mp trivial).2 trivial

/-- Control: without the moved-tuple analysis the moved implication can fail.
The same model, with the one tuple moved. -/
theorem movedIndependentIsAdoptedControl :
    ¬ @MovedIndependentPotencyIsAdopted Unit Unit
      (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) := by
  intro h
  exact (h () () trivial trivial).2 trivial

end TruthCore.Results.Causality.PotencySenseBridges
