import TruthCore.Causality.ApprehensionOrigin

namespace TruthCore.Results.Causality.ApprehensionOrigin

open TruthCore.Causality.ApprehensionOrigin
open TruthCore.Alternatives.ChineseRoom (Frame)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.SelectedAncestry (ConeWellFounded)
open TruthCore.Logic (ExcludedMiddle)

/-- Actual apprehension and well-founded actual grounding locate an
apprehending ancestor with no apprehending predecessor. Its root/grounded
classification does not decide whether a noncognitive realization explains
the apprehension or whether intellect is a pure perfection. -/
theorem apprehensionOrigin {W B α C K E : Type}
    (m : Profile W B) (w : W) (F : Frame B α C K E) (selected : B)
    (hActual : SelectedActualApprehender m w F selected)
    (hFounded : ConeWellFounded m w selected)
    (hEM : ExcludedMiddle) : ApprehensionOriginFork m w F selected := by
  sorry

end TruthCore.Results.Causality.ApprehensionOrigin
