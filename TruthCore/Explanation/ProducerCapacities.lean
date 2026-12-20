module

public import TruthCore.Explanation.ProducerTransfer
public import TruthCore.Causality.RootIntellectWill

/-! Analyst comparison on the concurrent table of ProducerTransfer.
The cognitive predicates are capacities. No exercise or choice is inferred.
These variations do not interpret a divine name or an attribute field. -/

@[expose] public section

namespace TruthCore.Explanation.ProducerCapacities

open TruthCore.Case.Catholicism
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.RootIntellectWill
open TruthCore.Causality.RootPositiveIntellectWillControl
  (prior component profile composite matterForm)
open TruthCore.Causality.RootWithoutLimitingPrinciple
open TruthCore.Explanation.ProducerTransfer
open TruthCore.Latin.Aquinas.SummaTheologiae

/-- Each column independently retains the recipient and varies the source.
The other two roles remain outside the extension in every column. -/
def capacity (atSource : Bool) (x : TransferRole) : Prop :=
  (x = .source ∧ atSource = true) ∨ x = .recipient

/-- All four assignments to the source with reasons and causal roles fixed.
The iff about the endpoint concerns the whole existential, not just a
candidate chosen to fail. -/
def CapacityTest : Prop :=
  Inputs true ∧ TransferModelBackground true ∧
  UniversalCauseTransfersPerfections transferAct (transferCause true) false ∧
  NecessaryActualRootAt scene false ∧
  EsseCauseIsActualConcreteGround scene false profile.CausesIn profile.esse ∧
  CompositeHasAUnitingCauseReading composite profile.CausesIn profile.esse ∧
  MatterFormAndEsseEssenceAreCompositionsReading matterForm composite profile.essenceOf profile.esseOf ∧
  SimplyPriorIsActualConcreteGround scene false prior ∧
  NoComponentIsFirstBeingReading component prior ∧
  NecessaryRootWithoutLimitingPrincipleAt scene false profile composite prior ∧
  (∀ i, ¬ ∃ r, ∀ x, transferAct x r ↔ capacity i x) ∧
  ∀ i v : Bool,
    (ImmaterialIsIntellectualReading matterForm (capacity i) component ↔ i = true) ∧
    (WillFollowsIntellectReading (capacity i) (capacity v) ↔ (i = true → v = true)) ∧
    (NecessaryRootIntellectWillAt scene false profile prior component composite matterForm
      (capacity i) (capacity v) ↔ i = true ∧ v = true)

end TruthCore.Explanation.ProducerCapacities
