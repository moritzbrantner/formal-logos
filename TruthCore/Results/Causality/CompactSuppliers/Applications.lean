module

public import TruthCore.Results.Causality.CompactSuppliers.Solution
public import TruthCore.Results.Explanation.ProducerRoot.Solution

/-! Worked applications of the compactness argument. The same candidates,
grounding profile and topology serve both uses of the witness theorem. -/

@[expose] public section
namespace TruthCore.Results.Causality.CompactSuppliers
open TruthCore.Causality.CompactSuppliers
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.SubtractionArgument (ConcretePresence)
open TruthCore.Causality.CompactAncestry (CompactPopulation)
open TruthCore.Causality.RetainedGround (Shared Retention)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual (AccessibleSuccessor AbsenceAmalgamation)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism

/-- A sufficient way to justify supplier compactness from the population
assumption. The extra closedness is about direct suppliers only. -/
theorem ofClosedSupplies {W B : Type} (m : Profile W B) (w : W) (T : TopologicalSpace B)
    (hPop : CompactPopulation m w T)
    (hClosed : ∀ x, ActualConcrete m w x → NecessaryAt m.ontic w x →
      @IsClosed B T {y | ActualConcreteGround m w y x}) :
    CompactSupplies m w T := by
  let _ := T
  intro x hx hn
  exact IsCompact.of_isClosed_subset hPop (hClosed x hx hn) (fun _ hy => ⟨hy.1, hy.2.1⟩)

/-- On the unchanged model with complete turnover of suppliers, making
every set compact loses closedness of the accessible populations. -/
theorem indiscrete :
    CompactPopulation (Model.scene none) 0 ⊤ ∧
    CompactSupplies (Model.scene none) 0 ⊤ ∧
    ¬ ClosedPresence (Model.scene none) 0 ⊤ ∧
    ¬ NecessaryActualRootAt (Model.scene none) 0 := by
  let _ : TopologicalSpace (Option Nat) := ⊤
  have every (s : Set (Option Nat)) : IsCompact s :=
    isCompact_iff_compactSpace.mpr (by infer_instance)
  have grounds : CompactSupplies (Model.scene none) 0 ⊤ := fun _ _ _ => every _
  obtain ⟨⟨_, _, absent, clash⟩, _⟩ := comparison
  exact ⟨every _, grounds, fun closed => clash ⊤ ⟨closed, grounds⟩, absent⟩

/-- The naming premise and the bridges to graded being, universal causation
and transfer are distinct from the topological premises. -/
theorem named {W B R : Type} (m : Profile W B) (w : W) (T : TopologicalSpace B)
    (InAct : B → R → Prop) (MoreIn : R → B → B → Prop)
    (CausesIn : B → B → R → Prop) (esse : R)
    (PriorSimply ComponentOf : B → B → Prop) (IsGod : B → Prop)
    (hAccess : AccessibleSuccessor m.ontic.frame w)
    (hMeet : AbsenceAmalgamation m.ontic.frame (ConcretePresence m) w)
    (hClosed : ClosedPresence m w T) (hPop : CompactPopulation m w T)
    (hShared : Shared m w) (hSup : CompactSupplies m w T)
    (hKeep : Retention m w) (hDesc : SupplierDescent m w)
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
    GodExists IsGod := by
  have bridge := witness m w T hAccess hMeet hClosed
  have start := individual m w T bridge hPop hShared
  have grounds := supply m w T bridge hSup hKeep
  have actual := root m w hEM start grounds hDesc
  exact TruthCore.Results.Explanation.ProducerRoot.godExists m w InAct MoreIn CausesIn esse
    PriorSimply ComponentOf IsGod actual hEM hPrior hGenus hExisting hEsse hApproach hBeing
    hTransfer hNoComponent hFull

end TruthCore.Results.Causality.CompactSuppliers
