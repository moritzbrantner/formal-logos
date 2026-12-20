module

public import TruthCore.Explanation.ProducerRoot
public import TruthCore.Causality.NecessaryClassicalGodRootControl

/-!
# From a contingent recipient to the classical attributes

Analyst control for the producer argument. The four roles and both causal
tables are those of CausalPerfectionTransfer. Change the all-present model
of RootPositiveIntellectWillControl by making the recipient absent at true.
The act and grade tables concern the selected world false throughout.
-/

@[expose] public section

namespace TruthCore.Explanation.ProducerTransfer

open TruthCore.Case.Catholicism
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryClassicalGodRoot (NecessaryClassicalGodRootAt)
open TruthCore.Causality.NecessaryClassicalGodRootControl
  (signature potency infinite eternal)
open TruthCore.Causality.RootPositiveIntellectWillControl
  (prior component profile composite matterForm intellect will)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.Round2Grounding (EsseCausesAreConcrete)
open TruthCore.Causality.NecessarySupportCoverage (NecessarySupportActuallyCovered)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)

/-- Every role is classified as concrete by stipulation. The actual support
edges are shared by both accounts and restricted to present targets. -/
def scene : Profile Bool TransferRole where
  ontic := { frame := ⟨fun _ _ => True⟩
             ExistsAt := fun v x => v = false ∨ x ≠ .recipient
             Causes := fun v c x => (v = false ∨ x ≠ .recipient) ∧ prior c x }
  concrete := fun _ => True
  grounds := fun v c x => (v = false ∨ x ≠ .recipient) ∧ prior c x

/-- The extra fact is the proposed exercise at false. -/
def holds (v : Bool) : Option TransferRole → Prop
  | none => v = false
  | some x => scene.ontic.ExistsAt v x

/-- At false, source existence explains the exercise and the two necessary
effects' existence. The exercise explains the recipient's existence. -/
def reasons (w : Bool) (r f : Option TransferRole) : Prop :=
  w = false ∧ ((r = some .source ∧
    (f = none ∨ f = some .supporter ∨ f = some .producer)) ∨
    (r = none ∧ f = some .recipient))

def arena := arenaOn scene holds some reasons

def Inputs (b : Bool) : Prop :=
  Coherent arena ∧ FactiveWellFoundedAt arena false ∧
  ContingentExistenceNecessitatedAt arena false ∧
  ContingentExistenceReasonsAreExercisesAt arena (transferCause b) false false ∧
  EsseCausesAreConcrete scene (transferCause b) false ∧ SomeContingentExistenceAt arena false ∧
  NecessarySupportHasReasonPath scene false some reasons

/-- The positive clause uses the old signature, including its assigned God
predicate. The negative clause tests failure of universal causal scope,
without drawing a negative conclusion about that predicate. -/
def JointTest : Prop :=
  (∀ b, Inputs b ∧ TransferModelBackground b ∧
    EsseCauseIsActualConcreteGround scene false (transferCause b) false) ∧
  NecessarySupportActuallyCovered scene false ∧
  NecessaryActualRootAt scene false ∧
  UniversalCauseTransfersPerfections transferAct (transferCause true) false ∧
  NecessaryClassicalGodRootAt signature scene false profile transferAct potency
    (transferMore true) prior component composite matterForm infinite eternal intellect will ∧
  GodExists signature.IsGod ∧
  ¬ UniversalCauseTransfersPerfections transferAct (transferCause false) false ∧
  ¬ ∃ x, CausesEveryPerfectionOfOthers transferAct (transferCause false) x

end TruthCore.Explanation.ProducerTransfer
