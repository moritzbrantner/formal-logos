module

public import TruthCore.Causality.InteractiveErrorLocus
public import TruthCore.Results.Logic.CorrectionCriterion.Solution

@[expose] public section

namespace TruthCore.Results.Causality.InteractiveErrorLocus

open TruthCore.Causality.InteractiveErrorLocus

/-- Outcome data exactly classify the prospective anticipation, not the earlier
perception; an interruption signal helps only on uninterrupted episodes. The
negative clauses reuse the exact-criterion characterization on two named
equal-data episodes with contrary perceptual correctness. -/
theorem errorLocusControls : ErrorLocusControls := by
  have factor := TruthCore.Results.Logic.CorrectionCriterion.characterization.1
  refine ⟨⟨fun b => b = true, fun _ => Iff.rfl⟩, ?_, ?_, ⟨fun b => b = true, ?_⟩⟩
  · intro h
    have invariant := (factor _ _ outcome PerceptionCorrect).mp h
    have bad : false = true :=
      (invariant ⟨true, true⟩ ⟨false, false⟩ rfl).mp rfl
    cases bad
  · intro h
    have invariant := (factor _ _ outcomeAndInterruption PerceptionCorrect).mp h
    have bad : false = true :=
      (invariant ⟨true, true⟩ ⟨false, true⟩ rfl).mp rfl
    cases bad
  · rintro ⟨⟨p, i⟩, hi⟩
    change i = false at hi
    subst hi
    cases p <;> exact Iff.rfl

end TruthCore.Results.Causality.InteractiveErrorLocus
