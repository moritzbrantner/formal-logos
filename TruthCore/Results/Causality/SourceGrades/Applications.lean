module

public import TruthCore.Results.Causality.RetainedGround.Applications
public import TruthCore.Results.Causality.SourceGrades.Solution

@[expose] public section
namespace TruthCore.Results.Causality.SourceGrades
open TruthCore.Causality.DeiFiliusAttributeField (ExcessInBeingIsExcessInAct)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.RetainedGround
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.SourceForest (WeaklyConnected)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)
open TruthCore.Causality.WholeRosterFoundation (WholeRosterNotTrapped)
open TruthCore.Causality.NecessaryClassicalGodRoot (NecessaryClassicalGodRootAt)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)


/-- Use a common actual ground for the modal step. The grade argument
is needed only for the subsequent description and identification. -/
theorem classicalSource {W P R : Type} (σ : Signature)
    (m : Profile W σ.Being) (w : W)
    (p : PrimaPars.Question3.Article4.Profile σ.Being P R)
    (MoreIn : R → σ.Being → σ.Being → Prop) (PriorSimply : σ.Being → σ.Being → Prop)
    (GoodIn InPotency : σ.Being → R → Prop) (ComponentOf : σ.Being → σ.Being → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (hRef : m.ontic.frame.access w w) (hStart : SharedStart m w) (hKeep : Retention m w)
    (hExcess : ExcessInBeingIsExcessInAct p.InAct MoreIn p.esse)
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
    (hIntellect : ImmaterialIsIntellectualReading MatterForm HasIntellect ComponentOf)
    (hWill : WillFollowsIntellectReading HasIntellect HasWill)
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
    GodExists σ.IsGod := by
  have hGenus := MaximumCausation.universal p MoreIn hExclusion hCompose hConnect hFork
  obtain ⟨x, -, ha⟩ := hStart w hRef
  have whole : WholeRosterNotTrapped m w := by
    intro _ trap
    induction ha with
    | intro y _ ih => exact trap.1 y trivial (fun ⟨z, hz⟩ => ih z hz)
  have here : ActualRootExistsAt m w :=
    WholeRosterFoundation.actualRootExists m w ⟨x.val, x.property⟩ whole hEM
  have shared := common m w p here hExisting hEsse hCompose hConnect hFork
  have unique := ActualCommonRoot.uniqueRoot m w shared
  have root := RetainedGround.necessary m w unique hStart hKeep
  have hApproach := maximal m w p MoreIn here hExisting hEsse hCompose hConnect hFork
    hBeing hPreexist hExcess
  have desc := RootDescription.ofRoot m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
    Composite MatterForm Infinite Eternal HasIntellect HasWill root
    hEM hGenus hExisting hEsse hApproach hBeing hPreexist hGoodness hTransfer hUniting
    hKinds hPrior hNoComponent hIntellect hWill hActPrior hNotBoth hInfinity hEternity
  have named := RootDescription.identify σ m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
    Composite MatterForm Infinite Eternal HasIntellect HasWill desc hEM hGenus hEsse
    hNaming hGodMaximal hSuffice
  exact ⟨named, NecessaryClassicalGodRootGodExists.godExists σ m w p GoodIn InPotency
    MoreIn PriorSimply ComponentOf Composite MatterForm Infinite Eternal HasIntellect
    HasWill named⟩

namespace Example
open TruthCore.Causality.SourceGrades.Control (top star)

/-- Add two worlds to the positive star. The individual 1 can be absent.
The selected causes and grounding bridge are evaluated here, at false. -/
def scene : Profile Bool Nat where
  ontic := { frame := ⟨fun _ _ => True⟩
             ExistsAt := fun v x => v = false ∨ x ≠ 1
             Causes := fun _ _ _ => False }
  concrete := fun _ => True
  grounds := fun _ c x => (star false).CausesIn c x false

def p := { star false with essenceOf := fun _ => 0 }
def prior (c x : Nat) := p.CausesIn c x false
def extra (x : Nat) := x = 0
def derived (x : Nat) := x ≠ 0
def potency (_ : Nat) (_ : Bool) : Prop := False
def parts (_ _ : Nat) : Prop := False
def eternal (_ : Nat) : Prop := True

/-- Only Being, IsGod and HasClassicalAttributes enter the theorem. -/
def named : Signature where
  Being := Nat
  IsGod := extra
  HasClassicalAttributes := NineClassicalAttributes (IsSimple derived) (IsPerfect p.InAct)
    (IsSupremelyGood p.InAct p.InAct p.CausesIn false) (IsTheOneGod extra)
    extra (IsImmutable potency) eternal extra extra
  RevealsRecognizably := fun _ => False
  jesus := 1
  ClaimedDivineAuthority := fun _ => False
  RoseFromTheDead := fun _ => False
  Society := Unit
  catholicChurch := ()
  Founded := fun _ _ => False
  VisibleWithAuthority := fun _ => False
  FoundedAsTeachingAuthority := fun _ _ => False
  DefinitivelyProposesAsRevealed := fun _ _ => False
  creedOneGodFatherAlmightyCreator := False
  creedOneLordJesusChristOnlyBegottenConsubstantial := False
  creedIncarnateOfSpiritAndVirginMary := False
  creedCrucifiedUnderPilateSufferedBuried := False
  creedRoseOnTheThirdDay := False
  creedAscendedSeatedAtRightHand := False
  creedWillComeToJudgeKingdomWithoutEnd := False
  creedHolySpiritLordGiverOfLife := False
  creedOneHolyCatholicApostolicChurch := False
  creedOneBaptismForForgiveness := False
  creedResurrectionOfTheDead := False
  creedLifeOfTheWorldToCome := False

/-- The selected start is the recipient 2. A single step goes to 0. -/
theorem start : SharedStart scene false := by
  intro _ _
  refine ⟨⟨2, trivial, Or.inl rfl⟩, Or.inr (by decide), .intro _ ?_⟩
  intro y h
  exact .intro _ fun _ g => (g.2.2 h.2.1).elim

theorem keep : Retention scene false := by
  rintro x _ ⟨y, hy⟩ v _ _
  exact ⟨y, hy, Or.inr (by rw [show y = 0 from hy.2.2.2.1]; decide)⟩

/-- This is a joint model, including an explicit interpretation of both
theological fields. The represented stock of actualities is very small. -/
theorem application :
    ¬ scene.ontic.ExistsAt true 1 ∧
    NecessaryClassicalGodRootAt named scene false p p.InAct potency top prior parts
      derived derived extra eternal extra extra ∧ GodExists named.IsGod := by
  obtain ⟨_, _, excess, exclusion, _⟩ := tests
  obtain ⟨_, _, _, comp, connected, join, being, pre⟩ := tests.1
  have maximalZero : IsMaximumIn p.InAct top false 0 :=
    ⟨Or.inl rfl, fun _ h => h.2.2 rfl⟩
  have grounded : SimplyPriorIsActualConcreteGround scene false prior :=
    fun _ _ _ h => ⟨trivial, Or.inl rfl, h⟩
  refine ⟨fun h => h.elim (by decide) (fun ne => ne rfl),
    classicalSource named scene false p top prior p.InAct potency parts
      derived derived extra eternal extra extra trivial start keep excess Classical.em
      exclusion comp connected join (fun _ _ => Or.inl rfl)
      (fun c x ne _ => grounded c x ne) being pre (fun _ _ => Iff.rfl) ?_
      (fun _ h => ⟨(0 : Nat), Ne.symm h, rfl, rfl, h⟩)
      (fun _ => ⟨id, fun h eq => h eq⟩) grounded (fun _ _ h => h.elim)
      (fun _ h _ => Classical.byContradiction h) (fun _ h => h)
      (fun _ _ h => h.elim) (fun _ _ h => h.2) (fun _ h => h) (fun _ _ => trivial)
      (fun _ _ _ _ _ hu => (hu (0 : Nat) maximalZero).symm)
      (fun x h => (show (0 : Nat) = x from Eq.symm h) ▸ maximalZero)
      (fun _ a b c d e f g h i => ⟨a, b, c, d, e, f, g, h, i⟩)⟩
  intro c _ x r _ hc hx
  rcases hx with rfl | eq | bad
  · exact hc
  · exact (hc.2.2 eq).elim
  · contradiction

end Example
end TruthCore.Results.Causality.SourceGrades
