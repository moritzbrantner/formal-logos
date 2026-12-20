import TruthCore.Results.Causality.DirectRootSupply.Solution
import TruthCore.Results.Causality.ActualCommonRoot.Solution
import TruthCore.Results.Causality.ActualAncestralSource.Solution
import TruthCore.Results.Causality.RootSupplyInterface.Solution

namespace TruthCore.Results.Explanation.RootAlternation.Coverage

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Causality.NecessaryConcreteRouteBridge (EsseCauseIsActualConcreteGround)
open TruthCore.Causality.ConcreteRootAccess (UniversalRootAccess RootAccess)
open TruthCore.Causality.ActualAncestralSource (CommonActualGroundingAncestry)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.DirectRootSupply (paths EsseCauseHasPath)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Results.Causality

theorem reach {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (root : ActualRootExistsAt m w) (em : ExcludedMiddle)
    (genus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (existing : ExistingInActAt m.ontic G.InAct G.esse w)
    (esse : EsseCauseHasPath m w G)
    (grades : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse) :
    CommonActualGroundingAncestry m w := by
  sorry

end TruthCore.Results.Explanation.RootAlternation.Coverage
