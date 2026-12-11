module

public import TruthCore.Explanation.ProducerTransfer
public import TruthCore.Results.Explanation.ProducerRoot.Solution
public import TruthCore.Results.Causality.NecessaryClassicalGodRootControl.Solution
public import TruthCore.Results.Causality.NecessaryClassicalGodRootFromUnderived.Solution
public import TruthCore.Results.Explanation.AbstractValueFoundation.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.ProducerTransfer
open TruthCore.Explanation.ProducerTransfer
open TruthCore.Case.Catholicism
open TruthCore.Causality.NecessaryClassicalGodRootControl
  (signature potency infinite eternal)
open TruthCore.Causality.RootPositiveIntellectWillControl
  (prior component profile composite matterForm intellect will)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.NecessarySupportCoverage (NecessarySupportActuallyCovered)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.PSRStrength
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer
  (separator rival)

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.Round2Grounding (EsseCausesAreConcrete)
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Latin.Aquinas.SummaTheologiae

/-- Worked composition of arguments 11ee2bdc and 123c8c5d on one profile.
The only naming step is hFull. The application adds no independent support
for either argument and requires no all-world coverage premise. -/
theorem godExistsOfProducerInputs {W B R F : Type} (m : Profile W B) (w : W)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop)
    (InAct : B → R → Prop) (MoreIn : R → B → B → Prop)
    (CausesIn : B → B → R → Prop) (esse : R)
    (PriorSimply ComponentOf : B → B → Prop) (IsGod : B → Prop)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hSound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (hNec : ContingentExistenceNecessitatedAt (arenaOn m holds exist explains) w)
    (hEx : ContingentExistenceReasonsAreExercisesAt (arenaOn m holds exist explains)
      CausesIn esse w)
    (hConc : EsseCausesAreConcrete m CausesIn esse)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (hPath : NecessarySupportHasReasonPath m w exist explains)
    (hEM : ExcludedMiddle)
    (hPrior : SimplyPriorIsActualConcreteGround m w PriorSimply)
    (hGenus : MaximumInBeingCausesAllBeingsReading InAct MoreIn CausesIn esse)
    (hExisting : ExistingInActAt m.ontic InAct esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w CausesIn esse)
    (hApproach : GradesToMaximumAtBeing InAct MoreIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hTransfer : UniversalCauseTransfersPerfections InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf IsGod) :
    GodExists IsGod :=
  ProducerRoot.godExists m w InAct MoreIn CausesIn esse PriorSimply ComponentOf IsGod
    (ProducerRoot.actualRoot m holds exist explains CausesIn esse w
      hCoh hSound hNec hEx hConc hSome hPath)
    hEM hPrior hGenus hExisting hEsse hApproach hBeing hTransfer hNoComponent hFull

private def level : Option TransferRole → Nat
  | some .source => 0
  | some .recipient => 2
  | _ => 1

private theorem actual (x : TransferRole) : scene.ontic.ExistsAt false x :=
  Or.inl rfl

private theorem trueHere (f : Option TransferRole) : holds false f := by
  cases f with
  | none => exact rfl
  | some x => exact actual x

private theorem sound : FactiveWellFoundedAt arena false := by
  constructor
  · intro w r f h
    obtain ⟨rfl, _⟩ := h
    exact ⟨trueHere r, trueHere f⟩
  · apply AbstractValueFoundation.Control.wf_of_rank (reasons false) level
    rintro r f ⟨_, ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide

private theorem generative (b : Bool) : Inputs b := by
  refine ⟨fun _ _ => Iff.rfl, sound, ?_, ?_, fun _ _ _ => trivial, ?_, ?_⟩
  · rintro x ⟨_, v, _, hv⟩
    have heq : x = .recipient := by
      by_contra h
      exact hv (Or.inr h)
    subst x
    exact ⟨none, ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, fun _ _ h => Or.inl h⟩
  · intro s x _ hn h
    cases s with
    | some y => exact (hn ⟨y, rfl⟩).elim
    | none =>
      rcases h.2 with ⟨he, _⟩ | ⟨_, he⟩
      · contradiction
      · cases he
        exact ⟨.source, ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩, Or.inl ⟨rfl, by decide⟩⟩
  · exact ⟨.recipient, actual _, true, trivial, fun h =>
      h.elim (by decide : true ≠ false) (fun hne => hne rfl)⟩
  · rintro x _ hn ⟨y, _, _, _, hy⟩
    have hx : x ≠ .recipient := by
      rintro rfl
      exact (hn true trivial).elim (by decide : true ≠ false) (fun h => h rfl)
    have hne : x ≠ .source := by
      rcases hy with ⟨_, ne⟩ | ⟨_, rfl⟩
      · exact ne
      · contradiction
    refine ⟨.source, ⟨trivial, actual _, actual _, Or.inl ⟨rfl, hne⟩⟩,
      Relation.TransGen.single ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
    cases x <;> simp_all

private theorem coverage : NecessarySupportActuallyCovered scene false := by
  rintro v a b _ _ _ _ ⟨_, h⟩
  exact ⟨a, trivial, actual a, actual b, h⟩

private theorem ground (b : Bool) :
    EsseCauseIsActualConcreteGround scene false (transferCause b) false := by
  intro c x _ _ h
  exact ⟨trivial, actual _, actual _, h⟩

private theorem missingSkill :
    ¬ ∃ x, CausesEveryPerfectionOfOthers transferAct (transferCause false) x := by
  rintro ⟨x, h⟩
  cases x with
  | source =>
    exact (by unfold transferCause; decide :
      ¬ transferCause false .source .recipient true) (h .recipient true (by decide) trivial)
  | supporter | producer | recipient =>
    have bad := h .source false (by decide) trivial
    simp [transferCause] at bad

/-- Joint satisfiability in an assigned signature, with a second interpretation
that keeps the producer inputs but fails transfer to skill. -/
theorem jointTest : JointTest := by
  have shared : ∀ b, Inputs b ∧ TransferModelBackground b ∧
      EsseCauseIsActualConcreteGround scene false (transferCause b) false := by
    intro b
    refine ⟨generative b, ?_, ground b⟩
    cases b
    · exact rival.1
    · exact separator.1
  obtain ⟨hc, hs, hn, he, hconc, hsome, hpath⟩ := generative true
  have root := ProducerRoot.actualRoot scene holds some reasons (transferCause true) false
    false hc hs hn he hconc hsome hpath
  have hu := ProducerRoot.underived scene false root coverage
  -- Keep the old attribute dictionaries. Re-establish the interfaces that
  -- depend on the population or grounding in the new scene.
  obtain ⟨old, hActPrior, hNotBoth, hInfinity, hEternity, hNaming, hMaximal, hSuffice⟩ :=
    (TruthCore.Results.Causality.NecessaryClassicalGodRootControl.checks Classical.em).2.1
  obtain ⟨_, _, _, hGenus, _, _, hApproach, hBeing, hPreexist, hGoodness, hTransfer,
      hUniting, hKinds, _, hNoComponent, hIntellect, hWill⟩ := old
  have hPrior : SimplyPriorIsActualConcreteGround scene false prior :=
    fun _ _ _ h => ⟨trivial, actual _, actual _, h⟩
  have hExisting : TruthCore.Causality.ExistenceActuality.ExistingInActAt
      scene.ontic transferAct false false := fun _ _ => trivial
  have full := TruthCore.Results.Causality.NecessaryClassicalGodRootFromUnderived.derive
    signature scene false profile transferAct potency (transferMore true) prior component
    composite matterForm infinite eternal intellect will hu Classical.em hGenus hExisting
    (ground true) hApproach hBeing hPreexist hGoodness hTransfer hUniting hKinds hPrior
    hNoComponent hIntellect hWill hActPrior hNotBoth hInfinity hEternity hNaming
    hMaximal hSuffice
  have named := godExistsOfProducerInputs scene false holds some reasons transferAct
    (transferMore true) (transferCause true) false prior component signature.IsGod
    hc hs hn he hconc hsome hpath Classical.em hPrior
    hGenus hExisting (ground true) hApproach hBeing hTransfer hNoComponent hNaming
  exact ⟨shared, coverage, root, hTransfer, full, named, rival.2, missingSkill⟩

end TruthCore.Results.Explanation.ProducerTransfer
