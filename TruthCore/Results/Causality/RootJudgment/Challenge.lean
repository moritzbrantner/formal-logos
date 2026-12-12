import TruthCore.Causality.RootJudgment

namespace TruthCore.Results.Causality.RootJudgment
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge (EsseCauseIsActualConcreteGround)
open TruthCore.Causality.WholeRosterFoundation (WholeRosterNotTrapped)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.ComponentDependence (DependentComponents)
open TruthCore.Alternatives.NameApplicationTransfer (FullDescriptorExists)
open TruthCore.Causality.RootJudgment
open TruthCore.Causality.RootJudgment.Test
open TruthCore.Results.Causality.RootSupplyInterface
  (wholeRosterIsInhabitedRootNotAbsent wholeRosterOfActualRootExists)

theorem specialize (B : Type) (em : ExcludedMiddle) : StableIdentity B := by
  sorry

theorem checkedRoot {W B : Type} (m : Profile W B) (w : W)
    (pop : InhabitedConcreteAt m.ontic m.concrete w) (weak : WholeRosterNotTrapped m w)
    (check : Inspected m w) : ActualRootExistsAt m w := by
  sorry

theorem description {W B T R : Type} (m : Profile W B) (w : W)
    (G : GradesFrame W B T R) (part : B → B → Prop)
    (root : ActualRootExistsAt m w) (stable : StableIdentity B)
    (genus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (act : ExistingInActAt m.ontic G.InAct G.esse w)
    (ground : EsseCauseIsActualConcreteGround m w G.CausesIn G.esse)
    (grades : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse)
    (being : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (transfer : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (dep : DependentComponents G part) :
    FullDescriptorExists G.InAct G.MoreIn G.CausesIn G.esse part := by
  sorry

theorem named {B R : Type} (act : B → R → Prop) (more : R → B → B → Prop)
    (cause : B → B → R → Prop) (esse : R) (part : B → B → Prop) (name : B → Prop)
    (desc : FullDescriptorExists act more cause esse part)
    (full : GodNamesTheFullyDescribedPrinciple act more cause esse part name) :
    GodExists name := by
  sorry

theorem irrefutable {W B T R : Type} (m : Profile W B) (w : W)
    (G : GradesFrame W B T R) (part : B → B → Prop) (name : B → Prop)
    (pop : InhabitedConcreteAt m.ontic m.concrete w) (weak : WholeRosterNotTrapped m w)
    (stable : StableIdentity B)
    (genus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (act : ExistingInActAt m.ontic G.InAct G.esse w)
    (ground : EsseCauseIsActualConcreteGround m w G.CausesIn G.esse)
    (grades : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse)
    (being : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (transfer : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (dep : DependentComponents G part)
    (full : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse part name) :
    NoDenial name := by
  sorry

theorem positive {B : Type} (name : B → Prop) (h : GodExists name) : NoDenial name := by
  sorry

theorem identityBoundary : IdentityBoundary := by
  sorry

theorem casesAtTwo : Test.Cases := by
  sorry

theorem rosterBoundary : RosterBoundary := by
  sorry

end TruthCore.Results.Causality.RootJudgment
