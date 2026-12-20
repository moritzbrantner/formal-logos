module

public import TruthCore.Results.Explanation.ExistenceAncestry.Solution
public import TruthCore.Results.Causality.PerfectionReturn.Solution
public import TruthCore.Results.Explanation.ProducerRoot.Solution
public import TruthCore.Results.Causality.UniqueRootPerfection.Solution
public import TruthCore.Results.Causality.PerfectRootPositiveIntellectWill.Solution
public import TruthCore.Results.Causality.ClassicalGodFromPositiveRoot.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.ProducerTransfer

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing
open TruthCore.Causality.NecessaryClassicalGodRoot
open TruthCore.Causality.Round2Grounding (EsseCausesAreConcrete)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

/-- Worked path through results 869d5a7a, 8e80f525, d8f8398f, fa9d868b
and 6d5e7fdc. The selected root need not be unsupported at other worlds.
The proof retains the naming, attribute and cognitive bridges as inputs. -/
theorem classicalOfProducerInputs {W Principle Respect F : Type} (σ : Signature)
    (m : Profile W σ.Being) (w : W)
    (holds : W → F → Prop) (exist : σ.Being → F) (explains : W → F → F → Prop)
    (p : PrimaPars.Question3.Article4.Profile σ.Being Principle Respect)
    (GoodIn InPotency : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (PriorSimply ComponentOf : σ.Being → σ.Being → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hSound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (hNec : ContingentExistenceNecessitatedAt (arenaOn m holds exist explains) w)
    (hEx : ContingentExistenceReasonsAreExercisesAt (arenaOn m holds exist explains)
      p.CausesIn p.esse w)
    (hConc : EsseCausesAreConcrete m p.CausesIn p.esse)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (hPath : NecessarySupportHasReasonPath m w exist explains)
    (hEM : ExcludedMiddle)
    (hGenus : MaximumInBeingCausesAllBeingsReading p.InAct MoreIn p.CausesIn p.esse)
    (hExisting : ExistingInActAt m.ontic p.InAct p.esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (hApproach : GradesToMaximumAtBeing p.InAct MoreIn p.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading p.InAct p.esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading p.InAct p.CausesIn p.esse)
    (hGoodness : GoodnessIsActualityReading GoodIn p.InAct)
    (hTransfer : UniversalCauseTransfersPerfections p.InAct p.CausesIn p.esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite p.CausesIn p.esse)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading MatterForm Composite p.essenceOf p.esseOf)
    (hPrior : SimplyPriorIsActualConcreteGround m w PriorSimply)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hIntellect : ImmaterialIsIntellectualReading MatterForm HasIntellect ComponentOf)
    (hWill : WillFollowsIntellectReading HasIntellect HasWill)
    (hActPrior : ActSimplyPriorToPotencyReading p.InAct InPotency PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading p.InAct InPotency)
    (hInfinity : SubsistentBeingIsInfiniteReading p.essenceOf p.esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNaming : GodNamesTheFullyDescribedPrinciple p.InAct MoreIn p.CausesIn p.esse ComponentOf σ.IsGod)
    (hGodMaximal : GodIsMaximalInBeing σ.IsGod p.InAct MoreIn p.esse)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect p.InAct)
      (IsSupremelyGood p.InAct GoodIn p.CausesIn p.esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill) :
    NecessaryClassicalGodRootAt σ m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill := by
  have root := ProducerRoot.actualRoot m holds exist explains p.CausesIn p.esse w
    hCoh hSound hNec hEx hConc hSome hPath
  have unique := ProducerRoot.uniqueRoot m w p.InAct MoreIn p.CausesIn p.esse
    root hEM hGenus hExisting hEsse hApproach
  have hPerfect :=
    TruthCore.Results.Causality.UniqueRootPerfection.derive
      m w p.InAct MoreIn p.CausesIn p.esse unique hEM hGenus hExisting hEsse
      hApproach hBeing hPreexist
  have hPositive :=
    TruthCore.Results.Causality.PerfectRootPositiveIntellectWill.derive
      m w p GoodIn MoreIn PriorSimply ComponentOf Composite MatterForm HasIntellect HasWill
      hPerfect hEM hGenus hEsse hBeing hGoodness hTransfer hUniting hKinds hPrior
      hNoComponent hIntellect hWill
  exact TruthCore.Results.Causality.ClassicalGodFromPositiveRoot.derive
    σ m w p GoodIn InPotency MoreIn PriorSimply ComponentOf Composite MatterForm
    Infinite Eternal HasIntellect HasWill hPositive hEM hGenus hEsse hActPrior hNotBoth
    hInfinity hEternity hNaming hGodMaximal hSuffice

open TruthCore.Causality.CartesianAdequacy (gradesOf)
open TruthCore.Causality.UniversalPreexistence (UniversalSourcePreexistence)
open TruthCore.Causality.PerfectionReturn (NoReturn)
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)

/-- A second application to the existence question. No producer or
necessitation premise. Causal scope now uses preexistence at a universal
source, exclusion of returns and the stronger, all-respects grade laws.
Only the four supplied grade fields of gradesOf occur in these premises. -/
theorem godExistsViaAncestry {W B R F : Type} (m : Profile W B) (w : W)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop)
    (InAct : B → R → Prop) (MoreIn : R → B → B → Prop)
    (CausesIn : B → B → R → Prop) (esse : R)
    (PriorSimply ComponentOf : B → B → Prop) (IsGod : B → Prop)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hSound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (hPath : NecessarySupportHasReasonPath m w exist explains)
    (hEM : ExcludedMiddle)
    (hPrior : SimplyPriorIsActualConcreteGround m w PriorSimply)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hExisting : ExistingInActAt m.ontic InAct esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w CausesIn esse)
    (hGrades : GradesByApproachToAMaximumReading InAct MoreIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPre : UniversalSourcePreexistence (gradesOf InAct MoreIn CausesIn esse))
    (hNo : NoReturn (gradesOf InAct MoreIn CausesIn esse))
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf IsGod) :
    GodExists IsGod := by
  have root := ExistenceAncestry.actualRoot m holds exist explains w
    hCoh hSound hEarlier hSome hPath
  have transfer := TruthCore.Results.Causality.PerfectionReturn.transfer
    (gradesOf InAct MoreIn CausesIn esse) hPre hBeing hGrades hGenus hNo
  exact ProducerRoot.godExists m w InAct MoreIn CausesIn esse PriorSimply ComponentOf IsGod
    root hEM hPrior (hGenus esse) hExisting hEsse (hGrades esse) hBeing transfer hNoComponent hFull

open TruthCore.Causality.NecessaryRootFork (ContingentRootAt)
open TruthCore.Causality.NecessaryRootUniqueness (UniqueNecessaryActualRootAt)
open TruthCore.Causality.SpineRivalsRootEsse (BottomlessActualGroundingAt)

/-- Two rival checks at different points of the proof. Only the second
uses uniqueness. Neither rules out infinite chains above other individuals. -/
theorem rootExclusions {W B : Type} (m : Profile W B) (w : W) :
    (NecessaryActualRootAt m w → ¬ BottomlessActualGroundingAt m w) ∧
    (UniqueNecessaryActualRootAt m w → ¬ ContingentRootAt m w) := by
  constructor
  · rintro ⟨x, hx, _⟩ ⟨_, hAll⟩
    obtain ⟨y, hy⟩ := hAll x hx.1
    exact hx.2 y hy
  · rintro ⟨x, _, hn, hUnique⟩ ⟨y, hy, _, v, hv, hAbsent⟩
    exact hAbsent ((hUnique y hy).symm ▸ hn v hv)

open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.ExistenceAncestry.Control

/-- The gap between the two checks is realized in the ancestry controls. -/
theorem contingentRootAlongsideNecessary :
    AncestryControls ∧ NecessaryActualRootAt rooted false ∧ ContingentRootAt rooted false := by
  have controls := ExistenceAncestry.checks
  refine ⟨controls, (controls.1 false).2.2.2.2.2.2, false, ?_, ?_⟩
  · exact ⟨⟨trivial, Or.inr rfl⟩, fun _ h => h.2.2⟩
  · exact ⟨Or.inr rfl, true, trivial, fun h => by
      rcases h with h | h <;> cases h⟩

open TruthCore.Causality.RootPositiveIntellectWillControl (component)
open TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer (separator rival)

/-- Apply the open naming rule to an arbitrary extension on each table.
The rule is vacuous on the secondary-only table. On the concurrent table
its content is exactly inclusion of the source, without exclusivity. -/
theorem namingScope (G : TransferRole → Prop) :
    (GodNamesTheFullyDescribedPrinciple transferAct (transferMore true)
      (transferCause true) false component G ↔ G .source) ∧
    GodNamesTheFullyDescribedPrinciple transferAct (transferMore false)
      (transferCause false) false component G := by
  obtain ⟨_, _, _, _, hMax, hAll, _⟩ := separator.1
  have unique : ∀ x, IsMaximumIn transferAct (transferMore true) false x → x = .source := by
    intro x hx
    cases x with
    | source => rfl
    | supporter | producer | recipient => exact (hx.2 .source (by decide)).elim
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro name
    refine name .source hMax hAll ?_ (fun _ h => by cases h.1) unique
    intro x r hne _
    cases r <;> exact Or.inl ⟨rfl, hne⟩
  · intro hs x hx _ _ _ _
    exact (unique x hx).symm ▸ hs
  · intro x _ _ hEvery _ hUnique
    have eq := hUnique .source rival.1.2.2.2.2.1
    subst x
    have bad : ¬ transferCause false .source .recipient true := by decide
    exact (bad (hEvery .recipient true (by decide) trivial)).elim

end TruthCore.Results.Explanation.ProducerTransfer
