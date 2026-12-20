module

public import TruthCore.Results.Causality.CompactSuppliers.Applications
public import TruthCore.Results.Causality.CompactGrades.Applications
public import TruthCore.Results.Explanation.ProducerTransfer.Applications
public import TruthCore.Results.Causality.RootPositiveIntellectWillControl.Solution

/-! Joint interpretation of the inputs of `named`. Keep the concurrent
transfer table at the base world. At the other world only the source and
the recipient exist. No claim of metaphysical possibility or attribution. -/

@[expose] public section
namespace TruthCore.Results.Causality.CompactSuppliers.Joint
open TruthCore.Causality.CompactSuppliers
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.NecessarySupportActualScope (ActualNoContingentConcreteSupport)
open TruthCore.Causality.SubtractionArgument (ConcretePresence)
open TruthCore.Causality.CompactAncestry (CompactPopulation)
open TruthCore.Causality.RetainedGround (Shared Retention)
open TruthCore.Causality.RetainedGround.Model (table)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual (AccessibleSuccessor AbsenceAmalgamation)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.RootPositiveIntellectWillControl (prior component)
open TruthCore.Causality.NecessaryClassicalGodRootControl (god)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism

/-- All four roles are concrete by stipulation. The selected ground edges
are those of `prior` between present roles. Generic causes are empty. -/
def scene : Profile Bool TransferRole :=
  table (fun v x => v = false ∨ x = .source ∨ x = .recipient) prior

/-- The extra supporter of the necessary recipient can disappear.
The chosen name applies exactly to the source by assignment. -/
theorem application :
    AccessibleSuccessor scene.ontic.frame false ∧
    AbsenceAmalgamation scene.ontic.frame (ConcretePresence scene) false ∧
    ClosedPresence scene false ⊥ ∧ CompactPopulation scene false ⊥ ∧
    Shared scene false ∧ CompactSupplies scene false ⊥ ∧
    Retention scene false ∧ SupplierDescent scene false ∧ ExcludedMiddle ∧
    SimplyPriorIsActualConcreteGround scene false prior ∧
    MaximumInBeingCausesAllBeingsReading transferAct (transferMore true) (transferCause true) false ∧
    ExistingInActAt scene.ontic transferAct false false ∧
    EsseCauseIsActualConcreteGround scene false (transferCause true) false ∧
    GradesToMaximumAtBeing transferAct (transferMore true) false ∧
    ActualityOnlyInsofarAsBeingReading transferAct false ∧
    UniversalCauseTransfersPerfections transferAct (transferCause true) false ∧
    NoComponentIsFirstBeingReading component prior ∧
    GodNamesTheFullyDescribedPrinciple transferAct (transferMore true) (transferCause true)
      false component god ∧
    NecessaryAt scene.ontic false .recipient ∧
    ActualConcreteGround scene false .source .recipient ∧ NecessaryAt scene.ontic false .source ∧
    ActualConcreteGround scene false .supporter .recipient ∧ ¬ NecessaryAt scene.ontic false .supporter ∧
    ¬ ActualNoContingentConcreteSupport scene false ∧ GodExists god := by
  let _ : TopologicalSpace TransferRole := ⊥
  let _ : DiscreteTopology TransferRole := ⟨rfl⟩
  have access : AccessibleSuccessor scene.ontic.frame false := ⟨true, trivial⟩
  have subset (v : Bool) (x : TransferRole) (h : ConcretePresence scene x true) :
      ConcretePresence scene x v :=
    ⟨trivial, Or.inr (h.2.resolve_left (by decide))⟩
  have meet : AbsenceAmalgamation scene.ontic.frame (ConcretePresence scene) false :=
    fun a b _ _ => ⟨true, trivial, fun x h => ⟨subset a x h, subset b x h⟩⟩
  have closed : ClosedPresence scene false ⊥ := fun _ _ => isClosed_discrete _
  have compact : CompactPopulation scene false ⊥ :=
    (CompactGrades.transferFinite.subset (Set.subset_univ _)).isCompact
  have supplies := ofClosedSupplies _ _ _ compact (fun _ _ _ => isClosed_discrete _)
  have source : NecessaryAt scene.ontic false .source := fun _ _ => Or.inr (Or.inl rfl)
  have shared : Shared scene false :=
    fun v hv => ⟨.source, ⟨trivial, Or.inl rfl⟩, source v hv⟩
  have edge {c x} (h : prior c x) : ActualConcreteGround scene false c x :=
    ⟨trivial, Or.inl rfl, Or.inl rfl, Or.inl rfl, h⟩
  have keep : Retention scene false := by
    rintro x _ ⟨y, hy⟩ v hv _
    have ne : x ≠ .source := by
      rcases (show transferCause true y x false from hy.2.2.2.2) with h | h
      · exact h.2
      · rw [h.2]
        decide
    exact ⟨.source, edge (Or.inl ⟨rfl, ne⟩), source v hv⟩
  have absent : ¬ NecessaryAt scene.ontic false .supporter := by
    intro h
    exact (show ¬ (true = false ∨ TransferRole.supporter = .source ∨
      TransferRole.supporter = .recipient) by decide) (h true trivial)
  have desc : SupplierDescent scene false := by
    apply NecessarySupportCoverage.wf_of_rank _ (fun x => if x.val = .source then 0 else 1)
    rintro ⟨a, _⟩ ⟨b, _⟩ ⟨hna, _, _, _, _, h⟩
    rcases (show transferCause true a b false from h) with h | h
    · change (if a = .source then 0 else 1) < (if b = .source then 0 else 1)
      rw [ite_eq_left h.1, ite_eq_right h.2]
      exact Nat.zero_lt_one
    · have eq := h.1
      subst a
      exact (absent hna).elim
  have priority : SimplyPriorIsActualConcreteGround scene false prior := fun _ _ _ h => edge h
  have grounding : EsseCauseIsActualConcreteGround scene false (transferCause true) false :=
    fun _ _ _ _ h => edge h
  have existing : ExistingInActAt scene.ontic transferAct false false := fun _ _ => trivial
  obtain ⟨_, _, _, genus, _, _, approach, being, _, _, transfer, _, _, _, parts, _⟩ :=
    (RootPositiveIntellectWillControl.checks Classical.em).2.1
  have naming := (TruthCore.Results.Explanation.ProducerTransfer.namingScope god).1.mpr rfl
  have recipient : NecessaryAt scene.ontic false .recipient := fun _ _ => Or.inr (Or.inr rfl)
  have extra : ActualConcreteGround scene false .supporter .recipient := edge (Or.inr ⟨rfl, rfl⟩)
  have fails : ¬ ActualNoContingentConcreteSupport scene false := fun all =>
    absent (all ⟨.supporter, trivial⟩ ⟨.recipient, trivial⟩ extra.2.1 recipient extra.2.2)
  exact ⟨access, meet, closed, compact, shared, supplies, keep, desc, Classical.em, priority,
    genus, existing, grounding, approach, being, transfer, parts, naming, recipient,
    edge (Or.inl ⟨rfl, by decide⟩), source, extra, absent, fails,
    named scene false ⊥ transferAct (transferMore true) (transferCause true) false prior component god
      access meet closed compact shared supplies keep desc Classical.em priority genus existing
      grounding approach being transfer parts naming⟩

end TruthCore.Results.Causality.CompactSuppliers.Joint
