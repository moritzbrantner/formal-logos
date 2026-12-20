module

public import TruthCore.Causality.LearningOrigin
public import TruthCore.Causality.RootPositiveIntellectWillControl
public import TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer.Solution
public import TruthCore.Explanation.InquiryAccuracy

/-! A matched test of source credit for the producer's own skill.
All seven events are skill exercises or stages of acquisition. The
first input to the coach is either productive or an enabler. Both
records have the same occurrences, participants and skill ranking. -/
@[expose] public section

namespace TruthCore.Causality.LearningPractice
open TruthCore.Causality.LearningOrigin
open TruthCore.Causality.AcquiredHistoryTransfer
open TruthCore.Causality.JointGroups (Exercise)
open TruthCore.Causality.ExerciseContribution (Credit Step)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Explanation.InquiryPresence (Permitted)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge (EsseCauseIsActualConcreteGround)
open TruthCore.Causality.WholeRosterFoundation (WholeRosterNotTrapped)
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
open TruthCore.Causality.CartesianAdequacy (gradesOf)
open TruthCore.Causality.RootPositiveIntellectWillControl (component)

def scene : Profile Unit TransferRole where
  ontic := ⟨⟨fun _ _ => True⟩, fun _ _ => True, fun _ c x => transferCause false c x false⟩
  concrete := fun _ => True
  grounds := fun _ c x => transferCause false c x false
open TruthCore.Causality.RootPositiveIntellectWillControl (component)

inductive Event | drive | coach | practice | mastery | feedback | improvement | pupil
  deriving DecidableEq

open Event TransferRole

def bearer : Event → TransferRole
  | drive | feedback => source
  | coach | improvement => supporter
  | practice | mastery => producer
  | pupil => recipient

def stage : Event → Nat
  | drive => 0
  | coach => 1
  | practice => 2
  | mastery => 3
  | feedback | improvement | pupil => 4

def contributes (b : Bool) (u : Event) : Event → Prop
  | drive => False
  | coach => u = drive ∧ b = true
  | practice => u = coach
  | mastery => u = practice
  | feedback => u = mastery
  | improvement | pupil => u = mastery ∨ u = drive

/-- Only one link changes its productive status. All members, including
the enabler, must be present in the selected actual run. -/
def run (b : Bool) : Exercise TransferRole Event Event Bool where
  groups := ⟨fun v u => contributes b u v,
    fun v u => v = coach ∧ u = drive ∧ b = false, id, fun v => v ≠ drive⟩
  bearer := bearer
  occurs := fun on _ => on = true
  allowed := fun _ => True
  actual := true
  exercised := fun v => v ≠ drive

def selected (a : TransferRole) (e : Event) : Prop :=
  a = source ∧ (e = mastery ∨ e = improvement ∨ e = pupil)

def skill (_ : Event) := true

/-- Credit in this test includes mediated work and may return to a
later event of its own bearer. The old esse edges remain fixed. -/
def frame (b : Bool) : GradesFrame Unit TransferRole Unit Bool :=
  gradesOf transferAct (transferMore false)
    (fun c x r => if r then Credit (run b) skill c x r else transferCause false c x r) false

def transfer (b : Bool) : Prop :=
  UniversalCauseTransfersPerfections transferAct (frame b).CausesIn false

def description (b : Bool) : Prop :=
  FullDescriptorExists transferAct (transferMore false) (frame b).CausesIn false component

def names (b : Bool) (n : TransferRole → Prop) : Prop :=
  GodNamesTheFullyDescribedPrinciple transferAct (transferMore false)
    (frame b).CausesIn false component n

def sufficient (b : Bool) : Prop := ∀ n, names b n → GodExists n

def Comparison : Prop :=
  (∀ a, Permitted Set.univ transfer a ∧ Permitted Set.univ sufficient a) ∧
  (∀ v u, u ∈ (run false).groups.members v ↔ u ∈ (run true).groups.members v) ∧
  (∀ s e, (run false).occurs s e ↔ (run true).occurs s e) ∧
  ∀ b : Bool,
    let G := frame b
    (run b).coherent ∧
    (∀ u v, Step (run b) u v → stage u < stage v) ∧
    Terminating (run b) selected ∧ Situated (run b) selected G ∧
    TargetCoverage (run b) selected skill G.InAct G.CausesIn G.esse ∧
    CreditWarrantsCause (run b) skill G.CausesIn ∧
    InhabitedConcreteAt scene.ontic scene.concrete () ∧ WholeRosterNotTrapped scene () ∧
    MaximumInGenusCausesAllInGenusReading G.InAct G.MoreIn G.CausesIn ∧
    ExistingInActAt scene.ontic G.InAct G.esse () ∧
    EsseCauseIsActualConcreteGround scene () G.CausesIn G.esse ∧
    GradesToMaximumAtBeing G.InAct G.MoreIn G.esse ∧
    ActualityOnlyInsofarAsBeingReading G.InAct G.esse ∧
    DependentComponents G component ∧
    ActualRoot scene () source ∧
    G.CausesIn supporter producer true ∧ G.CausesIn producer supporter true ∧
    G.CausesIn producer source true ∧ G.CausesIn source recipient true ∧
    G.CausesIn source supporter true ∧
    ¬ TruthCore.Greek.Aristotle.Metaphysics.CauseOfQualityInAnotherIsMoreSuchReading
        G.CausesIn G.MoreIn ∧
    (IndependentStarts (run b) selected G ↔ b = true) ∧
    (G.CausesIn source producer true ↔ b = true) ∧
    (transfer b ↔ b = true) ∧ (description b ↔ b = true) ∧
    (∀ n, names b n ↔ (b = true → n source)) ∧ (sufficient b ↔ b = true)

end TruthCore.Causality.LearningPractice
