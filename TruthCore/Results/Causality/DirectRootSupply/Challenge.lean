import TruthCore.Causality.DirectRootSupply
import TruthCore.Results.Causality.ThinkingRootFork.Solution
import TruthCore.Results.Causality.PopulationPaths.Applications
import TruthCore.Results.Explanation.ProducerRoot.Solution

namespace TruthCore.Results.Causality.DirectRootSupply
open TruthCore.Causality.DirectRootSupply
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.CompactSuppliers (NecessarySupply)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

theorem path {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (h : EsseCauseIsActualConcreteGround m w G.CausesIn G.esse) :
    EsseCauseHasPath m w G := by
  sorry

theorem supply {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (hRoot : NecessaryActualRootAt m w) (hEM : ExcludedMiddle)
    (hGenus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (hExisting : ExistingInActAt m.ontic G.InAct G.esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w G.CausesIn G.esse)
    (hApproach : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse) :
    NecessarySupply m w := by
  sorry

open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.EsseCausePriority (ActualEsseCausePriority)

theorem godExists {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (ComponentOf : B → B → Prop) (IsGod : B → Prop)
    (hRoot : NecessaryActualRootAt m w) (hEM : ExcludedMiddle)
    (hPrior : SimplyPriorIsActualConcreteGround m w G.PriorSimply)
    (hGenus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (hExisting : ExistingInActAt m.ontic G.InAct G.esse w)
    (hEsse : EsseCauseHasPath m w G)
    (hApproach : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (hTransfer : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf G.PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse
      ComponentOf IsGod) :
    GodExists IsGod := by
  sorry

open TruthCore.Causality.DirectRootSupply.Control
open TruthCore.Causality.RetainedGround.Model (Role fork link)
open TruthCore.Causality.RetainedGround.Model.Role

theorem tests : Control.Tests := by
  sorry

end TruthCore.Results.Causality.DirectRootSupply
