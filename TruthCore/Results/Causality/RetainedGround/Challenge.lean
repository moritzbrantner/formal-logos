import TruthCore.Causality.RetainedGround

namespace TruthCore.Results.Causality.RetainedGround
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualGroundingWF)
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.Round2ExistenceAct (ActOfEsseSufficesForExistenceAt)
open TruthCore.Causality.SubtractionArgument (ConcretePresence)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual (DeDicto)
open TruthCore.Causality.RetainedGround

theorem shared {W B T R : Type} (m : Profile W B) (w : W) (G : GradesFrame W B T R)
    (hPop : DeDicto m.ontic.frame (ConcretePresence m) w)
    (hAct : Across m w G)
    (hHere : ActOfEsseSufficesForExistenceAt m.ontic G.InAct G.esse w) :
    Shared m w := by
  sorry

theorem start {W B : Type} (m : Profile W B) (w : W)
    (hShared : Shared m w) (hWF : ActualGroundingWF m w) : SharedStart m w := by
  sorry

theorem overlap {W B : Type} (m : Profile W B) (w : W)
    (hStart : SharedStart m w) : Shared m w := by
  sorry

theorem necessary {W B : Type} (m : Profile W B) (w : W)
    (hUnique : UniqueActualRootAt m w) (hStart : SharedStart m w)
    (hKeep : Retention m w) : NecessaryActualRootAt m w := by
  sorry

theorem comparisons : Comparisons := by
  sorry

theorem alternation : Model.Alternation := by
  sorry

theorem omissions : Model.Omissions := by
  sorry

end TruthCore.Results.Causality.RetainedGround
