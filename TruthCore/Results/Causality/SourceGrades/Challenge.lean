import TruthCore.Causality.SourceGrades
import TruthCore.Results.Causality.MaximumCausation.Solution

namespace TruthCore.Results.Causality.SourceGrades
open TruthCore.Causality.SourceGrades
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (EsseCauseIsActualConcreteGround)
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.SourceForest (WeaklyConnected)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Causality.DeiFiliusAttributeField (IsCreatorOfAll ExcessInBeingIsExcessInAct)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism

open TruthCore.Causality.ActualCommonRoot (ActualCommonRootAt)

theorem common {W B P R : Type} (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B P R)
    (hRoot : ActualRootExistsAt m w)
    (hExisting : ExistingInActAt m.ontic p.InAct p.esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (hCompose : ActualEsseCauseComposes p)
    (hConnect : WeaklyConnected (graph p))
    (hFork : LocalForksJoin (graph p)) :
    ActualCommonRootAt m w := by
  sorry

theorem maximal {W B P R : Type} (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B P R) (MoreIn : R → B → B → Prop)
    (hRoot : ActualRootExistsAt m w)
    (hExisting : ExistingInActAt m.ontic p.InAct p.esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (hCompose : ActualEsseCauseComposes p)
    (hConnect : WeaklyConnected (graph p))
    (hFork : LocalForksJoin (graph p))
    (hBeing : ActualityOnlyInsofarAsBeingReading p.InAct p.esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading p.InAct p.CausesIn p.esse)
    (hExcess : ExcessInBeingIsExcessInAct p.InAct MoreIn p.esse) :
    GradesToMaximumAtBeing p.InAct MoreIn p.esse := by
  sorry

theorem criterion : Criterion := by
  sorry

theorem tests : Control.Tests := by
  sorry

end TruthCore.Results.Causality.SourceGrades
