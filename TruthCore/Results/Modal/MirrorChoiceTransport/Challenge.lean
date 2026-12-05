import TruthCore.Modal.MirrorChoiceTransport

namespace TruthCore.Results.Modal.MirrorChoiceTransport

open TruthCore.Modal.STIT (BranchingFrame)
open TruthCore.Modal.MirrorCollapse (CPTConjugation)
open TruthCore.Modal.MirrorPowers (CPTDescriptionCovarianceAt)
open TruthCore.Modal.MirrorChoiceTransport

/-- Transporting a guaranteeing choice gives CPT covariance for the same
holder and description under the two power interpretations. -/
theorem covarianceOfLocalChoices {M H W B D : Type} {C : BranchingFrame M H B} {n : M}
    (world : C.Through n → W) (available : TruthCore.Modal.Frame (C.Through n))
    (g : B) (h : C.Through n) (PowerFor : W → B → (W → Prop) → Prop)
    (desc : W → D) (τ : CPTConjugation W) (σ : C.Through n → C.Through n)
    (hActual : ActualPowerHasGuaranteeingChoice world available g h PowerFor desc)
    (hCovered : ActualClassHasCoveredTarget world available g h desc σ)
    (hMoves : CPTDescriptionTracksTransport world h desc τ σ)
    (hProductive : CPTGuaranteeingChoiceIsPower world available g h PowerFor desc τ) :
    CPTDescriptionCovarianceAt PowerFor desc τ (world h) g := by
  sorry

/-- Matched local choice cells test coverage separately from existence of a
target continuation and from forward covariance. -/
theorem transportBoundary : Control.TransportBoundary := by
  sorry

end TruthCore.Results.Modal.MirrorChoiceTransport
