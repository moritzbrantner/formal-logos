module

public import TruthCore.Causality.EpisodeGround
public import TruthCore.Explanation.InquiryPresence

/-! A worked decision on the controls of EpisodeGround. Analyst comparisons.
Candidate predicates for the naming rule vary. The question stays fixed. -/
@[expose] public section
namespace TruthCore.Causality.EpisodeDecision
open TruthCore.Causality.EpisodeGround
open TruthCore.Causality.EpisodeGround.Control
open TruthCore.Causality.BruteFoundationBoundary (Profile EveryContingentGroundedAt)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.WholeRosterFoundation (WholeRosterNotTrapped)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Explanation.InquiryPresence (AssentRequired Permitted)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism

/-- Can the full naming premise ever hold with no bearer? The affirmative
proposition below excludes this possibility for every candidate name. -/
def NamingSuffices {B : Type} (G : GradesFrame Unit B Unit Bool) (parts : B → B → Prop) : Prop :=
  ∀ label : B → Prop,
    GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse parts label →
    GodExists label

/-- Vary grounding of the two participants, attribution to the source,
and attribution to the stimulus, in that order. -/
abbrev Case := Bool × Bool × Bool

def grades (s : Case) := frame s.1 s.2.1 s.2.2
def credited : Set Case := {s | s.2.1 = true}
def eitherSource : Set Case := {s | s.2.1 = true ∨ s.2.2 = true}

def Decision : Prop :=
  AssentRequired eitherSource
    (fun s => NecessaryRootUncaused (scene s.1) true (grades s)) ∧
  (∀ a, Permitted credited (fun s => EffectGrounded (scene s.1) true (grades s)) a) ∧
  (∀ a, Permitted credited (fun s => GeneralCredit (grades s) effect) a) ∧
  AssentRequired credited (fun s => Transfer (grades s)) ∧
  AssentRequired credited (fun s => NamingSuffices (grades s) part) ∧
  (∀ a, Permitted eitherSource (fun s => Transfer (grades s)) a) ∧
  (∀ a, Permitted eitherSource (fun s => NamingSuffices (grades s) part) a)

/-- Two necessary actual roots. Both count as maxima and each gives
the other esse. This tests omission, with no ban on mutual causation. -/
def two : Profile Unit Bool where
  ontic := ⟨⟨fun _ _ => True⟩, fun _ _ => True, fun _ _ _ => False⟩
  concrete := fun _ => True
  grounds := fun _ _ _ => False

def tie : GradesFrame Unit Bool Unit Bool :=
  { CartesianAdequacy.gradesOf (fun _ _ => True) (fun _ _ _ => False)
      (fun x y _ => x ≠ y) false with PriorSimply := fun _ _ => False }

def Omission : Prop :=
  let parts := fun (_ _ : Bool) => False
  let label := fun (_ : Bool) => False
  TruthCore.Logic.ExcludedMiddle ∧
  InhabitedConcreteAt two.ontic two.concrete () ∧ WholeRosterNotTrapped two () ∧
  EveryContingentGroundedAt two () ∧ NecessaryActualRootAt two () ∧
  SimplyPriorIsActualConcreteGround two () tie.PriorSimply ∧
  MaximumInGenusCausesAllInGenusReading tie.InAct tie.MoreIn tie.CausesIn ∧
  MaximumInBeingCausesAllBeingsReading tie.InAct tie.MoreIn tie.CausesIn tie.esse ∧
  ExistingInActAt two.ontic tie.InAct tie.esse () ∧
  GradesToMaximumAtBeing tie.InAct tie.MoreIn tie.esse ∧
  ActualityOnlyInsofarAsBeingReading tie.InAct tie.esse ∧
  UniversalCauseTransfersPerfections tie.InAct tie.CausesIn tie.esse ∧
  NoComponentIsFirstBeingReading parts tie.PriorSimply ∧
  GodNamesTheFullyDescribedPrinciple tie.InAct tie.MoreIn tie.CausesIn tie.esse parts label ∧
  ¬ NecessaryRootUncaused two () tie ∧ ¬ EffectGrounded two () tie ∧ ¬ GodExists label

end TruthCore.Causality.EpisodeDecision
