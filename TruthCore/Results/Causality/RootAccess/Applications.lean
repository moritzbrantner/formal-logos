module

public import TruthCore.Results.Causality.RootAccess.Solution
public import TruthCore.Results.Causality.RootStage.Solution
public import TruthCore.Results.Explanation.RepresentedOccurrence.Solution
public import TruthCore.Logic.CogitoEsse

/-! Worked applications of the registered results. Keep population
independent of the returned reason. Retain the same model, grades,
meaning of concreteness, survey and naming predicate throughout. -/
@[expose] public section

namespace TruthCore.Results.Causality.RootAccess.Applications
open TruthCore.Causality.RootAccess
open TruthCore.Causality.RootAccuracy
open TruthCore.Logic.CogitoEsse (profile)
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.FoundationPreference (ForBelief)
open TruthCore.Explanation.ExistencePSR (Model)
open TruthCore.Explanation.WellFoundedSource (PopulatedAt)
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

theorem route {W B T R I V : Type} [Preorder V] (M : Model W B) (w : W)
    (grounds : W → B → B → Prop) (G : GradesFrame W B T R)
    (part : B → B → Prop) (name : B → Prop)
    (f : Frame) (a : f.Agent) (content : Bool ↪ f.Content)
    (against : Bool ↪ f.Consideration) (rank : I → (Bool → Prop) → V)
    (pop : PopulatedAt M w)
    (weak : WholeRosterNotTrapped (profile M.ontic grounds G.InAct G.esse) w)
    (stable : StableIdentity B)
    (genus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (act : ExistingInActAt M.ontic G.InAct G.esse w)
    (ground : EsseCauseIsActualConcreteGround (profile M.ontic grounds G.InAct G.esse)
      w G.CausesIn G.esse)
    (grades : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse)
    (being : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (transfer : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (dep : DependentComponents G part)
    (full : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse part name)
    (role : OrdinaryDefinition f) (link : ConsiderationPresentation f)
    (survey : Application name f a content against rank) :
    NoDenial name ∧ AgainstDenial name ∧ ForBelief f a content against true false ∧
    f.Reason a (content true) ∧ ¬ ForBelief f a content against false true ∧
    (Inspected (profile M.ontic grounds G.InAct G.esse) w →
      GodExists name ∧ OverSuspension name) := by
  let m := profile M.ontic grounds G.InAct G.esse
  have here := TruthCore.Results.Explanation.RepresentedOccurrence.concretePopulation
    M w G.InAct G.esse pop act
  have nn := RootJudgment.irrefutable m w G part name here weak stable genus act
    ground grades being transfer dep full
  have gain := RootAccuracy.againstDenial name nn
  have standard := TruthCore.Results.Logic.FoundationPreference.license f role link
  have comp := RootAccuracy.comparative name f gain standard I V a content against rank
    survey.1 survey.2.1 survey.2.2
  refine ⟨nn, gain, comp.1, comp.2.1, comp.2.2.1, fun check => ?_⟩
  have root := RootJudgment.checkedRoot m w here weak check
  have desc := RootJudgment.description m w G part root stable genus act ground grades
    being transfer dep
  have yes := RootJudgment.named _ _ _ _ _ _ desc full
  exact ⟨yes, RootAccuracy.affirmative name yes⟩

-- A stage with a single marked proof cannot be the stage witnessing
-- an undecided existential in the extensional marker representation.
theorem oneMarker {B S : Type} (name : B → Prop) (proved : S → Prop → Prop)
    (st : S) (someProof : ∃ q, proved st q)
    (noYes : ¬ proved st (GodExists name)) (noNo : ¬ proved st (Denial name)) : False := by
  obtain ⟨q, h⟩ := someProof
  exact (RootStage.markers S proved).2 st (GodExists name) noYes noNo q h

end TruthCore.Results.Causality.RootAccess.Applications
