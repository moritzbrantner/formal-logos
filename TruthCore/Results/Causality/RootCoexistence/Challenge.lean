import TruthCore.Causality.RootCoexistence

namespace TruthCore.Results.Causality.RootCoexistence
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.RootCoexistence

theorem necessary {W B : Type} (m : Profile W B) (w : W)
    (hHere : ActualRootExistsAt m w) (hLocal : Local m w)
    (hStable : Stable m w) (hTogether : Together m w) :
    NecessaryActualRootAt m w := by
  sorry

theorem comparison : Comparison := by
  sorry

theorem tests : Model.Tests := by
  sorry

end TruthCore.Results.Causality.RootCoexistence
