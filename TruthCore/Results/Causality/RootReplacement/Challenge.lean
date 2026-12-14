import TruthCore.Causality.RootReplacement
import TruthCore.Results.Causality.RootCoexistence.Solution

namespace TruthCore.Results.Causality.RootReplacement
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.RootReplacement
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot)
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.SubtractionArgument (NoNewcomer SubtractableAt)
open TruthCore.Causality.RootCoexistence (Local Stable)
open TruthCore.Logic (ExcludedMiddle)

theorem necessary {W B : Type} (m : Profile W B) (w : W)
    (hEM : ExcludedMiddle) (hUnique : UniqueActualRootAt m w)
    (hSupply : Supplied m w) (hBack : Reflected m w) (hSub : SubtractableAt m w) :
    NecessaryActualRootAt m w := by
  sorry

theorem subtract {W B : Type} (m : Profile W B) (w : W) (T : TopologicalSpace W)
    (hAvoid : Avoid m w) (hCompact : CompactLoss m w T) (hOpen : OpenArrival m w T) :
    SubtractableAt m w := by
  sorry

theorem finite {W B : Type} (m : Profile W B) (w : W) (hSub : SubtractableAt m w) :
    Avoid m w := by
  sorry

theorem supply {W B : Type} (m : Profile W B) (w : W) (hLocal : Local m w) :
    Supplied m w := by
  sorry

theorem cover : Cover := by
  sorry

theorem tests : Control.Tests := by
  sorry

end TruthCore.Results.Causality.RootReplacement
