import TruthCore.Causality.SharedOrigins
import TruthCore.Results.Causality.PopulationPaths.Solution

namespace TruthCore.Results.Causality.SharedOrigins
open TruthCore.Causality.SharedOrigins
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.ConcreteExistentialSupply (graph)
open TruthCore.Causality.NecessarilyUnderived (ActualReflexive)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.RootCoexistence (Local Stable Together)

theorem available {W B : Type} (m : Profile W B) (w : W)
    (ha : Active m w) : Available m w := by
  sorry

theorem necessary {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w) (hl : Local m w) (ha : Available m w) :
    NecessaryActualRootAt m w := by
  sorry

theorem tests : Control.Tests := by
  sorry

end TruthCore.Results.Causality.SharedOrigins
