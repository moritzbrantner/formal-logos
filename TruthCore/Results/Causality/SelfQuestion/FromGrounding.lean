module

public import TruthCore.Results.Causality.CapacityModes.FromGrounding
public import TruthCore.Results.Causality.SelfQuestion.Applications
public import TruthCore.Results.Causality.AppraisalInclination.Solution

/-! Worked application of the self-question and inclination routes to the
same necessary root. Use one profile throughout for the acts, causes,
essence and esse. Only simple priority is used from the causality frame.
Transfer, recognition, naming and attribution are separate assumptions. -/

@[expose] public section
namespace TruthCore.Results.Causality.SelfQuestion
open TruthCore.Causality.SelfQuestion
open TruthCore.Causality.AppraisalInclination
open TruthCore.Causality.IntellectualAppetite (AppraisedInclinationIsWill)
open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Causality.EsseCauseEfficiency (EfficiencyProfile)
open TruthCore.Causality.ParticipatedEsseScale (GivingPreservesDeterminations)
open TruthCore.Causality.WholePowerPerfection (UnlimitedIsOwnBeing)
open TruthCore.Causality.WholePowerPerfection.WisdomSelfUnderstanding
  (SelfCapacityExercisedOrPotent TrueSelfApprehensionGrounded IntrinsicSelfKnowledge)
open TruthCore.Causality.RootPerfectionIntellect
  (WisdomIsPure GodIntrinsicSelfKnowledgeIsIntellect)
open TruthCore.Causality.DirectEsseRootPerfectionGoodness (NecessaryPerfectRootAt)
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


theorem fromGrounding {W P R D T K C L U V : Type} [Preorder D] (σ : Signature)
    (m : Profile W σ.Being) (w : W)
    (p : EfficiencyProfile σ.Being P R) (F : CausalityFrame W σ.Being T R)
    (MoreIn : R → σ.Being → σ.Being → Prop)
    (GoodIn InPotency : σ.Being → R → Prop) (ComponentOf : σ.Being → σ.Being → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (Own Participated : σ.Being → Prop) (Total : σ.Being → σ.Being → R → Prop)
    (Has : σ.Being → K → Prop) (Pure : K → Prop) (wisdom : K)
    (form : σ.Being → Bool → C) (About Correct : C → σ.Being → Prop)
    (Can Gets Basis : σ.Being → C → Prop) (understanding : R)
    (HasForm Appraises : σ.Being → L → Prop) (Intelligible : L → Prop)
    (primary : σ.Being → L) (table : σ.Being → L → Comparison U V)
    (selected : R → Prop) (level : R → D) (degree : R → σ.Being → D)
    (hHas : MoreSuchHasThePerfectionReading p.InAct MoreIn)
    (hCompare : MoreInExceedsDegree MoreIn degree)
    (hScale : OwnDegreeFromRealizedLevels p.toProfile selected p.InAct level degree)
    (hRef : m.ontic.frame.access w w) (hStart : SharedStart m w) (hKeep : Retention m w)
    (hEM : ExcludedMiddle)
    (hExclusion : MaximumHasNoDistinctEsseCause p.InAct MoreIn p.CausesIn p.esse)
    (hCompose : ActualEsseCauseComposes p.toProfile)
    (hConnect : WeaklyConnected (graph p.toProfile))
    (hFork : LocalForksJoin (graph p.toProfile))
    (hExisting : ExistingInActAt m.ontic p.InAct p.esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading p.InAct p.esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading p.InAct p.CausesIn p.esse)
    (hGoodness : GoodnessIsActualityReading GoodIn p.InAct)
    (hTransfer : UniversalCauseTransfersPerfections p.InAct p.CausesIn p.esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite p.CausesIn p.esse)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading MatterForm Composite p.essenceOf p.esseOf)
    (hPrior : SimplyPriorIsActualConcreteGround m w F.PriorSimply)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf F.PriorSimply)
    (hOwn : UnlimitedIsOwnBeing Composite F.PriorSimply p.essenceOf p.esseOf Own)
    (hRecipient : Recipient m w p Participated Total Has wisdom)
    (hPreserve : GivingPreservesDeterminations p Participated Total Pure Has)
    (hPure : WisdomIsPure Pure wisdom)
    (hPair : Alternatives form About Correct)
    (hAccess : Access Own Has wisdom form Can)
    (hReverse : Reversal Own form Can)
    (hExercise : SelfCapacityExercisedOrPotent Own About Can Gets InPotency understanding)
    (hGround : TrueSelfApprehensionGrounded Own About Correct Gets Basis)
    (hMind : GodIntrinsicSelfKnowledgeIsIntellect σ.IsGod HasIntellect About Correct Gets Basis)
    (hValue : PrincipalAppraisal σ.IsGod HasIntellect HasForm Appraises Intelligible primary table)
    (hOrder : NoReversal σ.IsGod primary table)
    (hDifference : OwnDifference σ.IsGod primary table)
    (hWill : AppraisedInclinationIsWill σ.IsGod Appraises
      (fun g f => Rest (table g f)) Intelligible HasWill)
    (hActPrior : ActSimplyPriorToPotencyReading p.InAct InPotency F.PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading p.InAct InPotency)
    (hInfinity : SubsistentBeingIsInfiniteReading p.essenceOf p.esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNaming : GodNamesTheFullyDescribedPrinciple p.InAct MoreIn p.CausesIn p.esse
      ComponentOf σ.IsGod)
    (hGodMaximal : GodIsMaximalInBeing σ.IsGod p.InAct MoreIn p.esse)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect p.InAct)
      (IsSupremelyGood p.InAct GoodIn p.CausesIn p.esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill) :
    NecessaryClassicalGodRootAt σ m w p.toProfile
      GoodIn InPotency MoreIn F.PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill ∧
    GodExists σ.IsGod ∧ GodHasIntellect σ.IsGod HasIntellect ∧ GodHasWill σ.IsGod HasWill ∧
    (∃ g, σ.IsGod g ∧ ActualRoot m w g ∧ IntrinsicSelfKnowledge About Correct Gets Basis g) ∧
    ¬ BottomlessActualGroundingAt m w ∧ ¬ ContingentRootAt m w ∧
    ¬ EveryActualGradeExceededAtBeing p.InAct MoreIn p.esse ∧
    ¬ IntellectOnlyInMaterialCompositesReading MatterForm HasIntellect ComponentOf := by
  obtain ⟨x, _, descent⟩ := hStart w hRef
  obtain ⟨z, _, stop⟩ := acc_exists_minimal
    (P := fun _ : {x // ActualConcrete m w x} => True)
    (fun _ _ => hEM _) descent trivial
  have hz : ActualRoot m w z.val :=
    ⟨z.property, fun y hy => stop ⟨y, hy.1, hy.2.1⟩ hy.2.2 trivial⟩
  have common := SourceGrades.common m w p.toProfile ⟨z.val, hz⟩ hExisting hEsse hCompose hConnect hFork
  have unique := ActualCommonRoot.uniqueRoot m w common
  obtain ⟨n, hn, always⟩ := RetainedGround.necessary m w unique hStart hKeep
  obtain ⟨_, _, same⟩ := unique
  have only (y) (hy : ActualRoot m w y) : y = n := (same y hy).trans (same n hn).symm
  obtain ⟨bottomless, contingent⟩ := TruthCore.Results.Explanation.ProducerTransfer.rootExclusions m w
  have perfect := SourceGrades.perfectAt m w p.toProfile n hn hExisting hEsse hCompose hConnect hFork
    hBeing hPreexist
  have excess := CapacityGrades.excess p.toProfile MoreIn selected level degree hHas hCompare hScale
  have maximum := SourceGrades.maximalOfPerfect excess (hExisting n hn.1.2) perfect
  have bounded := fun h => SpineRivalsRootEsse.unboundedGrades_exclude p.InAct MoreIn
    p.esse h (fun _ => ⟨n, maximum⟩)
  have genus := MaximumCausation.universal p.toProfile MoreIn hExclusion hCompose hConnect hFork
  have start : NecessaryPerfectRootAt m w p.InAct MoreIn p.esse :=
    ⟨n, hn, always, only, maximum, perfect⟩
  -- Project only the structural conclusions. Neither of the two constant
  -- predicates used to obtain this projection is used for a mental attribute.
  obtain ⟨g, hp, good, ident, simple, first, immat, remote, _, _⟩ :=
    PerfectRootPositiveIntellectWill.derive m w p.toProfile GoodIn MoreIn F.PriorSimply ComponentOf
      Composite MatterForm (fun _ => True) (fun _ => True) start hEM genus hEsse
      hBeing hGoodness hTransfer hUniting hKinds hPrior hNoComponent
      (fun _ _ _ => trivial) (fun _ _ => trivial)
  have maxg := hp.2.2.2.1
  have maxUnique := PerfectRootIntellectFromGovernor.maximumEqualsActualRootAtBeing
    m w p.InAct MoreIn p.CausesIn p.esse g hp.1 maxg.1 hEM genus hEsse
  have named := hNaming g maxg (genus _ maxg) good.2 remote maxUnique
  have pure := TruthCore.Results.Aquinas.SummaTheologiae.FirstBeingNoPotency.firstBeingNoPotency
    InPotency p.InAct F.PriorSimply hActPrior hNotBoth g first
  have know := roots F m w Composite p.essenceOf p.esseOf Own Has Pure wisdom About Correct
    Can Gets Basis InPotency understanding p Participated Total (by
      intro y hy
      obtain rfl := hp.2.2.1 y hy
      rintro (hc | ne | ⟨z, ne, hz⟩)
      · exact simple hc
      · exact ne ident
      · exact ne (first z hz))
    hOwn hRecipient hPreserve hPure
    (capacity _ _ _ _ _ _ _ hEM hPair hAccess hReverse) hExercise hGround g hp.1 pure
  have intellect : GodHasIntellect σ.IsGod HasIntellect := by
    intro y hy
    exact (maxUnique y (hGodMaximal y hy)).symm ▸ hMind g named know
  have will := AppraisalInclination.willFromResponse intellect hValue hOrder hDifference hWill
  have desc := RootDescription.describe m w p.toProfile GoodIn InPotency MoreIn F.PriorSimply ComponentOf
    Composite MatterForm Infinite Eternal HasIntellect HasWill
    ⟨g, hp, good, ident, simple, first, immat, remote, intellect g named, will g named⟩
    hActPrior hNotBoth hInfinity hEternity
  exact ⟨RootDescription.identify σ m w p.toProfile GoodIn InPotency MoreIn F.PriorSimply ComponentOf
    Composite MatterForm Infinite Eternal HasIntellect HasWill desc hEM genus hEsse
    hNaming hGodMaximal hSuffice, ⟨g, named⟩, intellect, will, ⟨g, named, hp.1, know⟩,
    bottomless ⟨n, hn, always⟩, contingent ⟨n, hn, always, only⟩, bounded,
    fun material => immat (material.1 g (intellect g named))⟩

namespace Example
open TruthCore.Causality.CapacityModes.Control (Kind act cause given)

local notation "grade" => TruthCore.Causality.CapacityModes.Control.capacity
open TruthCore.Causality.CapacityModes.Control.Kind
open TruthCore.Causality.AppraisalInclination.Control (assessment)
open TruthCore.Causality.SourceGrades.Control (world)
open SourceGrades.Example (derived parts extra eternal)
open CapacityModes.Example (p above prior potency named level degree calibration)

def q : EfficiencyProfile Nat Nat Kind where
  toProfile := p
  EfficientlyCausesEsse c x := cause c x esse

def frame : CausalityFrame Unit Nat Unit Kind where
  history := ⟨world.ontic, fun _ _ _ => True, ()⟩
  GivesAt := fun _ _ _ _ => False
  CausesIn := cause
  MovesIn := fun _ _ _ => False
  DependsForBeing := fun _ _ => False
  PriorSimply := prior
  esse := esse

abbrev Claim := Nat × Bool
def topic (c : Claim) (g : Nat) := c.1 = g
def right (c : Claim) (g : Nat) := c.2 = decide (g ≠ 0)
def gets (g : Nat) (c : Claim) := c.1 = g
def evidence (g : Nat) (c : Claim) := gets g c ∧ right c g
def wisdom (g : Nat) (_ : Unit) := ∃ c, evidence g c

theorem has (x : Nat) : wisdom x () := ⟨(x, decide (x ≠ 0)), rfl, rfl⟩

-- The selected form represents possession of this understanding. The
-- example uses the same ranking table at every form.
def answer (x : Nat) : Claim := (x, decide (x ≠ 0))
def table (d : Comparison (Bool × Bool) Bool) (_ : Nat) (_ : Claim) := d

theorem responses (d : Comparison (Bool × Bool) Bool) (hm : Matched d) (ho : Respects d) :
    PrincipalAppraisal extra (grade True) gets evidence (fun _ => True) answer (table d) ∧
    NoReversal extra answer (table d) ∧
    AppraisedInclinationIsWill extra evidence (fun g f => Rest (table d g f))
      (fun _ => True) (grade (Rest d)) :=
  ⟨fun _ _ _ => ⟨rfl, trivial, ⟨rfl, rfl⟩, hm⟩, fun _ _ => ho,
    fun _ _ _ _ _ h => .inr h⟩

theorem responsive : Matched assessment ∧ Respects assessment ∧ Distinguishes assessment := by
  obtain ⟨_, _, _, _, _, _, _, common, diff, _⟩ := AppraisalInclination.tests
  exact ⟨(common.2.2.1 true rfl rfl).2.2.2, common.2.2.2.1 true rfl, diff true rfl⟩

/-- All premises of the combined route hold together on one accessible
world, with one common act profile and the same bearer throughout. -/
theorem application :
    NecessaryClassicalGodRootAt (named True (Rest assessment)) world () p act potency above
      prior parts derived derived extra eternal (grade True) (grade (Rest assessment)) ∧
    GodExists extra ∧ GodHasIntellect extra (grade True) ∧
    GodHasWill extra (grade (Rest assessment)) ∧
    (∃ g, extra g ∧ ActualRoot world () g ∧ IntrinsicSelfKnowledge topic right gets evidence g) ∧
    ¬ BottomlessActualGroundingAt world () ∧ ¬ ContingentRootAt world () ∧
    ¬ EveryActualGradeExceededAtBeing act above esse ∧
    ¬ IntellectOnlyInMaterialCompositesReading derived (grade True) parts := by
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
  obtain ⟨app, respects, will⟩ := responses assessment responsive.1 responsive.2.1
  refine fromGrounding (named True (Rest assessment)) world () q frame above act potency parts
    derived derived extra eternal (grade True) (grade (Rest assessment))
    extra derived cause wisdom (fun _ => True) () Prod.mk topic right gets gets evidence
    understanding gets evidence (fun _ => True) answer (table assessment) _ level degree
    (fun _ _ _ h => Or.inl h.2.1) ?_ calibration trivial ?_ ?_ Classical.em
    (fun x hx _ _ h => h.2.1 (only x hx))
    (fun _ _ _ _ h k => (h.2.1 k.2.2.2.1).elim)
    connected join (fun _ _ => Or.inr gives) (fun c x ne _ => grounded c x ne)
    (fun _ _ _ => Or.inr gives) CapacityModes.tests.2.2.2.1 (fun _ _ => Iff.rfl) CapacityModes.tests.2.2.1
    (fun _ h => ⟨(0 : Nat), Ne.symm h, rfl, h, gives⟩)
    (fun _ => ⟨id, fun h eq => h eq⟩) grounded (fun _ _ h => h.elim)
    (fun x h => Classical.byContradiction fun ne => h (.inl ne)) ?_
    (fun c _ _ _ _ _ _ _ _ => has c) trivial ?_
    (fun _ _ _ => ⟨true, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ h => .inl h) (fun _ _ _ _ hc ha => ⟨ha, hc⟩)
    (fun _ _ _ => .inr trivial) app respects (fun _ _ => responsive.2.2) will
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

  · intro (g : Nat) hg
    have eq : g = 0 := Classical.byContradiction fun ne =>
      hg.2 (0 : Nat) ⟨trivial, trivial, rfl, rfl, ne⟩
    subst g
    exact ⟨(1 : Nat), Nat.succ_ne_zero 0, ⟨trivial, trivial⟩, .inr gives, Nat.succ_ne_zero 0,
      ⟨rfl, Nat.succ_ne_zero 0, gives⟩, ⟨rfl, Nat.succ_ne_zero 0, gives⟩, has 1⟩
  · intro (x : Nat) b
    refine ⟨rfl, ?_⟩
    change ((!b) = decide (x ≠ 0) ↔ ¬ b = decide (x ≠ 0))
    cases b <;> cases decide (x ≠ 0) <;> decide

/-- Keep the apprehension and assessment of the good. An indifferent
source satisfies the same response constraints except for a strict
difference. Its attributed will and full description then fail. -/
theorem contrast :
    let d := indifferent assessment
    GodExists extra ∧ GodHasIntellect extra (grade True) ∧
    IntrinsicSelfKnowledge topic right gets evidence 0 ∧
    PrincipalAppraisal extra (grade True) gets evidence (fun _ => True) answer (table d) ∧
    NoReversal extra answer (table d) ∧
    AppraisedInclinationIsWill extra evidence (fun g f => Rest (table d g f))
      (fun _ => True) (grade (Rest d)) ∧
    ¬ OwnDifference extra answer (table d) ∧ ¬ GodHasWill extra (grade (Rest d)) ∧
    ¬ NecessaryClassicalGodRootAt (named True (Rest d)) world () p act potency above
      prior parts derived derived extra eternal (grade True) (grade (Rest d)) := by
  let d := indifferent assessment
  obtain ⟨hm, ho, _, miss⟩ := (AppraisalInclination.boundary assessment responsive.1).2.2
  obtain ⟨app, respects, will⟩ := responses d hm ho
  have no : ¬ grade (Rest d) 0 := fun h => h.elim (fun ne => ne rfl) miss
  refine ⟨⟨0, rfl⟩, fun _ _ => .inr trivial, ⟨answer 0, rfl, rfl, rfl, rfl, rfl⟩,
    app, respects, will, ?_, fun h => no (h 0 rfl), ?_⟩
  · exact fun h => miss (((AppraisalInclination.boundary d hm).1 ho).mpr (h 0 rfl))
  · rintro ⟨g, _, _, _, _, _, hg, ⟨_, _, _, _, _, _, _, _, hw⟩, _⟩
    change g = (0 : Nat) at hg
    subst g
    exact no hw

end Example
end TruthCore.Results.Causality.SelfQuestion
