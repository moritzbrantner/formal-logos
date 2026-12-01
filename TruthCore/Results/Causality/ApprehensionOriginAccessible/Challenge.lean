import TruthCore.Causality.ApprehensionOrigin
import TruthCore.Results.Causality.ThinkingRootFork.Solution
import TruthCore.Logic.RootDescent

/-! The weakest sufficient foundation premise for the apprehension origin fork
(#1017). Minimal descent needs accessibility only of apprehending ground
predecessors; nonapprehending grounds below the selected bearer may regress or
cycle. Selected-cone well-foundedness implies that accessibility, and a finite
control shows the implication is strict. No premise is established. -/

namespace TruthCore.Results.Causality.ApprehensionOriginAccessible

open TruthCore.Causality.ApprehensionOrigin
open TruthCore.Alternatives.ChineseRoom (Frame)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.SelectedAncestry (Cone ConeWellFounded coneWellFounded_iff_acc)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.RootDescent (acc_exists_minimal)
open TruthCore.Results.Causality.ThinkingRootFork
  (actualOfPositiveGroundPath ancestorOfPositiveGroundPath)

/-- Actual apprehension and accessibility of apprehending ground predecessors
locate an apprehending ancestor with no apprehending predecessor, classified as
a selected-relation root or a grounded terminal apprehender. Nonapprehending
grounds are not required to be well-founded. -/
theorem apprehensionOriginOfAccessible {W B α C K E : Type}
    (m : Profile W B) (w : W) (F : Frame B α C K E) (selected : B)
    (hActual : SelectedActualApprehender m w F selected)
    (hAcc : ApprehendingPredecessorAccessible m w F selected)
    (hEM : ExcludedMiddle) : ApprehensionOriginFork m w F selected := by
  sorry

/-- Selected-cone well-foundedness implies apprehending-predecessor
accessibility at the selected bearer, for every understanding frame. Every
apprehending predecessor lies in the cone, where the cone premise gives
accessibility under actual concrete grounding and hence under its transitive
closure. No actuality of the selected bearer is needed. -/
theorem apprehendingAccessibleOfConeWellFounded {W B α C K E : Type}
    (m : Profile W B) (w : W) (F : Frame B α C K E) (selected : B)
    (hFounded : ConeWellFounded m w selected) :
    ApprehendingPredecessorAccessible m w F selected := by
  sorry

/-- The finite control satisfies the selected actual-apprehender premise and
apprehending-predecessor accessibility while its selected cone is not
well-founded, so the weakening is strict. -/
theorem strictness : Control.Strictness := by
  sorry

end TruthCore.Results.Causality.ApprehensionOriginAccessible
