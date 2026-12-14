module

public import TruthCore.Causality.DirectRootSupply
public import TruthCore.Causality.WholeRosterFoundation
public import TruthCore.Logic.FirstPersonWitness
public import TruthCore.Logic.AssertionRetorsion

/-! Analyst comparison of the two uses of a concrete episode in the
description argument. The same causal relation and selected esse respect
are used throughout. Attribution deferred. -/
@[expose] public section
namespace TruthCore.Causality.EpisodeGround
open TruthCore.Causality.BruteFoundationBoundary (Profile EveryContingentGroundedAt)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot ActualGroundingWF)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

variable {W B V T R E : Type}

/-- An actual concrete effect with a distinct cause at esse has an actual
concrete ground. No claim about the identity or ancestry of the ground. -/
def EffectGrounded (m : Profile W B) (w : W) (G : GradesFrame V B T R) : Prop :=
  ∀ c x, c ≠ x → ActualConcrete m w x → G.CausesIn c x G.esse →
    ∃ y, ActualConcreteGround m w y x

/-- Only roots that exist at every accessible world are protected. The
restriction to concrete grounds in ActualRoot is unchanged. -/
def NecessaryRootUncaused (m : Profile W B) (w : W) (G : GradesFrame V B T R) : Prop :=
  ∀ n, ActualRoot m w n → NecessaryAt m.ontic w n →
    ∀ c, c ≠ n → ¬ G.CausesIn c n G.esse

/-- The parameter effect indexes the very particular effect under each
description. Nothing requires causal predicates to respect the indexing.
A distinct token is itself actual in esse and differs from bearer and cause. -/
def Token (G : GradesFrame V B T R) (effect : B → R → E) (c x : B) (r : R) (t : B) : Prop :=
  t ≠ x ∧ t ≠ c ∧ G.InAct t G.esse ∧ effect t G.esse = effect x r

/-- Open coverage claim. Includes standing determinations and the actual
respects of tokens themselves whenever the antecedents apply. -/
def Covered (G : GradesFrame V B T R) (effect : B → R → E) : Prop :=
  ∀ c, CausesAllInGenus G.InAct G.CausesIn G.esse c →
    ∀ x r, x ≠ c → G.InAct x r → r ≠ G.esse → ∃ t, Token G effect c x r t

/-- Open interpretation rule for any source, including secondary ones. -/
def Credit (G : GradesFrame V B T R) (effect : B → R → E) (c : B) : Prop :=
  ∀ x r t, x ≠ c → G.InAct x r → r ≠ G.esse → Token G effect c x r t →
    G.CausesIn c t G.esse → G.CausesIn c x r

def GeneralCredit (G : GradesFrame V B T R) (effect : B → R → E) : Prop :=
  ∀ c, Credit G effect c

/-- The same rule confined to universal causes of being. -/
def UniversalCredit (G : GradesFrame V B T R) (effect : B → R → E) : Prop :=
  ∀ c, CausesAllInGenus G.InAct G.CausesIn G.esse c → Credit G effect c

namespace Control
open TruthCore.Causality.CartesianAdequacy (gradesOf)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.DirectRootSupply (EsseCauseHasPath)
open TruthCore.Causality.WholeRosterFoundation (WholeRosterNotTrapped)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.EsseCausePriority (ActualEsseCausePriority)
open TruthCore.Logic.FirstPersonWitness.Control (marked)
open TruthCore.Logic.AssertionRetorsion (OccurringThoughtIsRepresentedAsExisting)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Ontology.ConcreteAbstract (HasEsseInRe)

inductive Item | source | subject | stimulus | episode deriving DecidableEq
open Item

def active (x : Item) (r : Bool) : Prop := r = false ∨ x = subject
def effect (x : Item) (r : Bool) : Item := if r then episode else x

/-- Local bearing is fixed. The switch records whether the source
also grounds the two contingent participants at the selected world. -/
def edge (full : Bool) (a b : Item) : Prop :=
  (a = subject ∧ b = episode) ∨ (full = true ∧ a = source ∧ (b = subject ∨ b = stimulus))

def scene (full : Bool) : Profile Bool Item where
  ontic := { frame := ⟨fun _ _ => True⟩
             ExistsAt := fun v x => v = true ∨ x = source
             Causes := fun _ _ _ => False }
  concrete := HasEsseInRe active false
  grounds := fun v a b => v = true ∧ edge full a b

def supplies (a b : Item) : Prop :=
  (a = source ∧ b ≠ source) ∨ ((a = subject ∨ a = stimulus) ∧ b = episode)

/-- The secondary stimulus and the source can each be credited for the
subject's exercise. Their causal roles at esse stay fixed. -/
def frame (full first second : Bool) : GradesFrame Unit Item Unit Bool :=
  { gradesOf active (fun r a b => r = false ∧ a = source ∧ b ≠ source)
      (fun a b r => if r then
        b = subject ∧ ((first = true ∧ a = source) ∨ (second = true ∧ a = stimulus))
        else supplies a b) false with PriorSimply := edge full }

def part (a b : Item) : Prop := a = episode ∧ b = subject
def name (x : Item) : Prop := x = source

/-- Shared nonmodal premises. The act respect is possessed by the subject
alone. A grade at esse and distinct secondary causal edges are present. -/
def Shared (full : Bool) (G : GradesFrame Unit Item Unit Bool) : Prop :=
  SimplyPriorIsActualConcreteGround (scene full) true G.PriorSimply ∧
  MaximumInGenusCausesAllInGenusReading G.InAct G.MoreIn G.CausesIn ∧
  ExistingInActAt (scene full).ontic G.InAct G.esse true ∧
  GradesToMaximumAtBeing G.InAct G.MoreIn G.esse ∧
  ActualityOnlyInsofarAsBeingReading G.InAct G.esse ∧
  NoComponentIsFirstBeingReading part G.PriorSimply ∧
  GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse part name ∧
  Covered G effect ∧ NecessaryRootUncaused (scene full) true G ∧
  ¬ EsseCauseHasPath (scene full) true G ∧
  ¬ ActualEsseCausePriority (scene full) true G.CausesIn G.esse G.PriorSimply

def Inventory (full : Bool) : Prop :=
  OccurringThoughtIsRepresentedAsExisting marked ((scene full).ontic.ExistsAt true)
    (fun _ => episode) ∧
  InhabitedConcreteAt (scene full).ontic (scene full).concrete true ∧
  WholeRosterNotTrapped (scene full) true ∧
  NecessaryActualRootAt (scene full) true ∧ ActualGroundingWF (scene full) true

def Transfer (G : GradesFrame Unit Item Unit Bool) : Prop :=
  UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse

def Tests : Prop :=
  ExcludedMiddle ∧
  (∀ full, Inventory full ∧ ∀ a b, Shared full (frame full a b)) ∧
  EveryContingentGroundedAt (scene true) true ∧
  (∀ a b, EffectGrounded (scene true) true (frame true a b)) ∧
  ¬ EveryContingentGroundedAt (scene false) true ∧
  ¬ EffectGrounded (scene false) true (frame false true true) ∧
  (∀ full, GeneralCredit (frame full true true) effect ∧ Transfer (frame full true true) ∧
    (Transfer (frame full true false) ∧ ¬ GeneralCredit (frame full true false) effect) ∧
    (¬ Transfer (frame full false true) ∧ ¬ UniversalCredit (frame full false true) effect)) ∧
  GodExists name ∧
  (let G := frame true false true
   GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse part (fun _ => False) ∧
   ¬ GodExists (fun (_ : Item) => False))

end Control
end TruthCore.Causality.EpisodeGround
