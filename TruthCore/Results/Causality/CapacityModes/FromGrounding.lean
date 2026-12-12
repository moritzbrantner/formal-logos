module

public import TruthCore.Results.Causality.CapacityModes.Applications
public import TruthCore.Results.Explanation.ProducerTransfer.Applications
public import TruthCore.Results.Causality.CapacityGrades.Solution
public import TruthCore.Results.Causality.SpineRivalsRootEsse.Solution
public import TruthCore.Causality.SpineRivalsAttributes

/-! Worked composition for the God-existence stage. Use accessibility
to start descent, confluence for uniqueness, realized levels for the
grade step and formal extensions for intellect and will. -/

@[expose] public section
namespace TruthCore.Results.Causality.CapacityModes
open TruthCore.Causality.CapacityModes
open TruthCore.Causality.TermSenseForks (ActFrame)
open TruthCore.Causality.ParticipatedEsseScale (OwnDegreeFromRealizedLevels)
open TruthCore.Causality.Round3FourthWay (MoreInExceedsDegree)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot ContingentRootAt)
open TruthCore.Causality.SpineRivalsRootEsse
  (BottomlessActualGroundingAt EveryActualGradeExceededAtBeing)
open TruthCore.Causality.SpineRivalsAttributes (IntellectOnlyInMaterialCompositesReading)
open TruthCore.Logic.RootDescent (acc_exists_minimal)
open TruthCore.Causality.RetainedGround
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.SourceForest (WeaklyConnected)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)
open TruthCore.Causality.NecessaryClassicalGodRoot (NecessaryClassicalGodRootAt)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)


theorem fromGrounding {W P R D : Type} [Preorder D] (σ : Signature)
    (m : Profile W σ.Being) (w : W)
    (p : PrimaPars.Question3.Article4.Profile σ.Being P R)
    (MoreIn : R → σ.Being → σ.Being → Prop) (PriorSimply : σ.Being → σ.Being → Prop)
    (GoodIn InPotency : σ.Being → R → Prop) (ComponentOf : σ.Being → σ.Being → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (F : ActFrame σ.Being R) (A : Set R → Prop) (i v : R)
    (selected : R → Prop) (level : R → D) (degree : R → σ.Being → D)
    (hHas : MoreSuchHasThePerfectionReading p.InAct MoreIn)
    (hCompare : MoreInExceedsDegree MoreIn degree)
    (hScale : OwnDegreeFromRealizedLevels p selected p.InAct level degree)
    (hRef : m.ontic.frame.access w w) (hStart : SharedStart m w) (hKeep : Retention m w)
    (hEM : ExcludedMiddle)
    (hExclusion : MaximumHasNoDistinctEsseCause p.InAct MoreIn p.CausesIn p.esse)
    (hCompose : ActualEsseCauseComposes p)
    (hConnect : WeaklyConnected (graph p))
    (hFork : LocalForksJoin (graph p))
    (hExisting : ExistingInActAt m.ontic p.InAct p.esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading p.InAct p.esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading p.InAct p.CausesIn p.esse)
    (hGoodness : GoodnessIsActualityReading GoodIn p.InAct)
    (hTransfer : UniversalCauseTransfersPerfections p.InAct p.CausesIn p.esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite p.CausesIn p.esse)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading MatterForm Composite p.essenceOf p.esseOf)
    (hPrior : SimplyPriorIsActualConcreteGround m w PriorSimply)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hMode : Inclusive p.InAct F)
    (hExamples : Examples m w F i v HasIntellect HasWill)
    (hGain : GainVisible m w p.InAct F A)
    (hInclude : CanInclude m w p.InAct F A i v)
    (hActPrior : ActSimplyPriorToPotencyReading p.InAct InPotency PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading p.InAct InPotency)
    (hInfinity : SubsistentBeingIsInfiniteReading p.essenceOf p.esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNaming : GodNamesTheFullyDescribedPrinciple p.InAct MoreIn p.CausesIn p.esse
      ComponentOf σ.IsGod)
    (hGodMaximal : GodIsMaximalInBeing σ.IsGod p.InAct MoreIn p.esse)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect p.InAct)
      (IsSupremelyGood p.InAct GoodIn p.CausesIn p.esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill) :
    NecessaryClassicalGodRootAt σ m w p
      GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill ∧
    GodExists σ.IsGod ∧
    ¬ BottomlessActualGroundingAt m w ∧ ¬ ContingentRootAt m w ∧
    ¬ EveryActualGradeExceededAtBeing p.InAct MoreIn p.esse ∧
    ¬ IntellectOnlyInMaterialCompositesReading MatterForm HasIntellect ComponentOf := by
  obtain ⟨x, _, descent⟩ := hStart w hRef
  obtain ⟨z, _, stop⟩ := acc_exists_minimal
    (P := fun _ : {x // ActualConcrete m w x} => True)
    (fun _ _ => hEM _) descent trivial
  have hz : ActualRoot m w z.val :=
    ⟨z.property, fun y hy => stop ⟨y, hy.1, hy.2.1⟩ hy.2.2 trivial⟩
  have common := SourceGrades.common m w p ⟨z.val, hz⟩ hExisting hEsse hCompose hConnect hFork
  have unique := ActualCommonRoot.uniqueRoot m w common
  obtain ⟨n, hn, always⟩ := RetainedGround.necessary m w unique hStart hKeep
  obtain ⟨_, _, same⟩ := unique
  have only (y) (hy : ActualRoot m w y) : y = n := (same y hy).trans (same n hn).symm
  obtain ⟨bottomless, contingent⟩ := TruthCore.Results.Explanation.ProducerTransfer.rootExclusions m w
  have perfect := SourceGrades.perfectAt m w p n hn hExisting hEsse hCompose hConnect hFork
    hBeing hPreexist
  have excess := CapacityGrades.excess p MoreIn selected level degree hHas hCompare hScale
  have maximum := SourceGrades.maximalOfPerfect excess (hExisting n hn.1.2) perfect
  have bounded := fun h => SpineRivalsRootEsse.unboundedGrades_exclude p.InAct MoreIn
    p.esse h (fun _ => ⟨n, maximum⟩)
  have genus := MaximumCausation.universal p MoreIn hExclusion hCompose hConnect hFork
  obtain ⟨named, god⟩ := identify σ m w p MoreIn PriorSimply GoodIn InPotency ComponentOf
    Composite MatterForm Infinite Eternal HasIntellect HasWill F A i v
    ⟨n, hn, always, only, maximum, perfect⟩ genus hEM hEsse hBeing hGoodness hTransfer
    hUniting hKinds hPrior hNoComponent hMode hExamples hGain hInclude hActPrior hNotBoth
    hInfinity hEternity hNaming hGodMaximal hSuffice
  refine ⟨named, god, bottomless ⟨n, hn, always⟩, contingent ⟨n, hn, always, only⟩,
    bounded, ?_⟩
  obtain ⟨g, _, _, _, immaterial, _, _, ⟨_, _, _, _, _, _, _, mind, _⟩, _⟩ := named
  exact fun material => immaterial (material.1 g mind)

namespace Example
open Control Control.Kind
open TruthCore.Causality.SourceGrades.Control (world)
open SourceGrades.Example (derived parts extra eternal)

def level (r : Kind) : Nat := if r = source then 1 else 0
def degree (_ : Kind) (x : Nat) : Nat := if x = 0 then 1 else 0

/-- Only the distinguishing respect raises the grade. Selection for
the scale is stipulated. No metaphysical purity follows from the test. -/
theorem calibration :
    OwnDegreeFromRealizedLevels p (fun r => r = esse ∨ r = source) act level degree := by
  intro x _
  constructor
  · rintro _ ⟨r, hr, h, rfl⟩
    rcases hr with rfl | rfl
    · exact Nat.zero_le _
    · have eq : x = 0 := h.resolve_right (fun g => g rfl)
      subst x
      exact le_rfl
  · intro k upper
    by_cases h : x = 0
    · subst x
      exact upper ⟨source, .inr rfl, .inl rfl, rfl⟩
    · simp [degree, h]

/-- Joint interpretation of all the inputs, with one accessible world.
The start is 1 and the sole predecessor is 0. -/
theorem joint :
    NecessaryClassicalGodRootAt (named True True) world () p act potency above prior parts
      derived derived extra eternal (capacity True) (capacity True) ∧
    GodExists (named True True).IsGod ∧
    ¬ BottomlessActualGroundingAt world () ∧ ¬ ContingentRootAt world () ∧
    ¬ EveryActualGradeExceededAtBeing act above esse ∧
    ¬ IntellectOnlyInMaterialCompositesReading derived (capacity True) parts := by
  have maximum : IsMaximumIn act above esse 0 :=
    ⟨Or.inl rfl, fun _ h => h.2.2 rfl⟩
  have only (x : Nat) (hx : IsMaximumIn act above esse x) : x = 0 :=
    Classical.byContradiction fun nx => hx.2 0 ⟨rfl, rfl, nx⟩
  have gives : given esse := fun h => Kind.noConfusion h
  have genus : MaximumInBeingCausesAllBeingsReading act above cause esse := by
    intro x h y ne _
    exact ⟨only x h, (only x h) ▸ ne, gives⟩
  obtain ⟨connected, join⟩ := MaximumCausation.converse p above 0 maximum genus
  have grounded : SimplyPriorIsActualConcreteGround world () prior :=
    fun _ _ _ h => ⟨trivial, trivial, rfl, h.1, h.2.1⟩
  obtain ⟨mode, examples, feasible, visibility⟩ := tests.2.2.2.2.1 True True
  refine fromGrounding (named True True) world () p above prior act potency parts
    derived derived extra eternal (capacity True) (capacity True)
    (modes True True) freely understanding choice _ level degree
    (fun _ _ _ h => Or.inl h.2.1) ?_ calibration trivial ?_ ?_ Classical.em
    (fun x hx _ _ h => h.2.1 (only x hx))
    (fun _ _ _ _ h k => (h.2.1 k.2.2.2.1).elim)
    connected join (fun _ _ => Or.inr gives) (fun c x ne _ => grounded c x ne)
    (fun _ _ _ => Or.inr gives) tests.2.2.2.1 (fun _ _ => Iff.rfl) tests.2.2.1
    (fun _ h => ⟨(0 : Nat), Ne.symm h, rfl, h, gives⟩)
    (fun _ => ⟨id, fun h eq => h eq⟩) grounded (fun _ _ h => h.elim)
    mode examples (visibility.mpr ⟨trivial, trivial⟩) feasible
    (fun _ _ h => h.elim) (fun _ _ h => h.2) (fun _ h => h) (fun _ _ => trivial)
    (fun _ _ _ _ _ hu => (hu (0 : Nat) maximum).symm)
    (fun x h => (show (0 : Nat) = x from Eq.symm h) ▸ maximum)
    (fun _ a b c d e f g h j => ⟨a, b, c, d, e, f, g, h, j⟩)
  · intro r x y h
    simp [degree, h.2.1, h.2.2]
  · intro _ _
    refine ⟨⟨(1 : Nat), trivial, trivial⟩, trivial, .intro _ ?_⟩
    intro y h
    exact .intro _ fun _ g => (g.2.2 h.2.1).elim
  · rintro _ _ ⟨y, hy⟩ _ _ _
    exact ⟨y, hy, trivial⟩

/-- Compare the two assignments with both capacities absent or both
present at zero. In the first assignment compare two admissible
families. The material restriction itself holds in that assignment. -/
theorem contrast : ActualRoot world () 0 ∧ IsPerfect act 0 ∧
    IntellectOnlyInMaterialCompositesReading derived (capacity False) parts ∧
    ¬ IntellectOnlyInMaterialCompositesReading derived (capacity True) parts ∧
    GodExists (named False False).IsGod ∧
    ¬ NecessaryClassicalGodRootAt (named False False) world () p act potency above prior parts
      derived derived extra eternal (capacity False) (capacity False) ∧
    includeBoth False False freely ∧ ¬ visible False False freely ∧
    visible False False restricted ∧ ¬ includeBoth False False restricted := by
  obtain ⟨negName, neg⟩ := application False False
  obtain ⟨root, full, _, _, varies, both⟩ := tests
  obtain ⟨_, _, feasible, see⟩ := varies False False
  exact ⟨root, full, ⟨fun _ h => h.elim id False.elim,
    0, fun h => h rfl, fun _ h => h⟩,
    joint.2.2.2.2.2, negName, fun h => (neg.mp h).1,
    feasible, fun h => (see.mp h).1, both⟩

end Example
end TruthCore.Results.Causality.CapacityModes
