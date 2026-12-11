module

public import TruthCore.Causality.RootDescription
public import TruthCore.Results.Causality.PerfectRootIntellectFromGovernor.Solution
public import TruthCore.Results.Aquinas.SummaTheologiae.FirstBeingNoPotency.Solution
public import TruthCore.Results.Causality.NecessaryClassicalGodRootControl.Solution

@[expose] public section
namespace TruthCore.Results.Causality.RootDescription
open TruthCore.Causality.RootDescription
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge (EsseCauseIsActualConcreteGround)
open TruthCore.Causality.DirectEsseRootPerfectionGoodness (PerfectRootAt)
open TruthCore.Causality.RootPositiveIntellectWill (NecessaryPositiveRootIntellectWillAt)
open TruthCore.Causality.NecessaryClassicalGodRoot (NecessaryClassicalGodRootAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

theorem describe {W B Principle Respect : Type}
    (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B Principle Respect)
    (GoodIn InPotency : B → Respect → Prop) (MoreIn : Respect → B → B → Prop)
    (PriorSimply ComponentOf : B → B → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : B → Prop)
    (hPositiveRoot : NecessaryPositiveRootIntellectWillAt
      m w p GoodIn MoreIn PriorSimply ComponentOf Composite MatterForm HasIntellect HasWill)
    (hActPrior : ActSimplyPriorToPotencyReading p.InAct InPotency PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading p.InAct InPotency)
    (hInfinity : SubsistentBeingIsInfiniteReading p.essenceOf p.esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal) :
    UniqueDescription m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill := by
  obtain ⟨n, hp, hg, hi, hs, hf, hm, hr, hint, hw⟩ := hPositiveRoot
  have pure := TruthCore.Results.Aquinas.SummaTheologiae.FirstBeingNoPotency.firstBeingNoPotency
    InPotency p.InAct PriorSimply hActPrior hNotBoth n hf
  exact ⟨n, ⟨hp, hg, hi, hs, hf, hm, hr, hInfinity n hi, pure, hEternity n pure, hint, hw⟩,
    fun x hx => hp.2.2.1 x hx.1.1⟩

/-- Compare the two fields without using any law of naming, maximality
or attribution. In particular neither field can repair a missing witness. -/
theorem interpretation {W Principle Respect : Type} (σ : Signature)
    (m : Profile W σ.Being) (w : W)
    (p : PrimaPars.Question3.Article4.Profile σ.Being Principle Respect)
    (GoodIn InPotency : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (PriorSimply ComponentOf : σ.Being → σ.Being → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    : Interpreted σ m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
        Composite MatterForm Infinite Eternal HasIntellect HasWill := by
  constructor
  · rintro ⟨n, hp, hi, hf, hm, hr, hgod,
      ⟨hs, _, hg, hone, hinf, himm, het, hint, hw⟩, hfield⟩
    have unique := hp.2.2.1
    refine ⟨⟨n, ⟨hp, hg, hi, hs, hf, hm, hr, hinf, himm, het, hint, hw⟩,
      fun x hx => unique x hx.1.1⟩, fun x => ⟨?_, ?_⟩, ?_⟩
    · exact fun h => (hone x h).symm ▸ hp.1
    · exact fun h => (unique x h).symm ▸ hgod
    · exact fun y h => (unique y h).symm ▸ hfield
  · rintro ⟨⟨n, ⟨hp, hg, hi, hs, hf, hm, hr, hinf, himm, het, hint, hw⟩, _⟩, names, field⟩
    have hone : IsTheOneGod σ.IsGod n := fun x hx => hp.2.2.1 x ((names x).mp hx)
    exact ⟨n, hp, hi, hf, hm, hr, (names n).mpr hp.1,
      ⟨hs, hp.2.2.2.2, hg, hone, hinf, himm, het, hint, hw⟩, field n hp.1⟩

theorem forgetName {W Principle Respect : Type} (σ : Signature)
    (m : Profile W σ.Being) (w : W)
    (p : PrimaPars.Question3.Article4.Profile σ.Being Principle Respect)
    (GoodIn InPotency : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (PriorSimply ComponentOf : σ.Being → σ.Being → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (hNamed : NecessaryClassicalGodRootAt σ m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill) :
    UniqueDescription m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill := by
  exact ((interpretation σ m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
    Composite MatterForm Infinite Eternal HasIntellect HasWill).mp hNamed).1

theorem identify {W Principle Respect : Type} (σ : Signature)
    (m : Profile W σ.Being) (w : W)
    (p : PrimaPars.Question3.Article4.Profile σ.Being Principle Respect)
    (GoodIn InPotency : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (PriorSimply ComponentOf : σ.Being → σ.Being → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (hDesc : UniqueDescription m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill)
    (hEM : ExcludedMiddle)
    (hGenus : MaximumInBeingCausesAllBeingsReading p.InAct MoreIn p.CausesIn p.esse)
    (hEsse : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (hNaming : GodNamesTheFullyDescribedPrinciple p.InAct MoreIn p.CausesIn p.esse ComponentOf σ.IsGod)
    (hGodMaximal : GodIsMaximalInBeing σ.IsGod p.InAct MoreIn p.esse)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect p.InAct)
      (IsSupremelyGood p.InAct GoodIn p.CausesIn p.esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill) :
    NecessaryClassicalGodRootAt σ m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill := by
  obtain ⟨n, ⟨hp, hg, hi, hs, hf, hm, hr, hinf, himm, het, hint, hw⟩, _⟩ := hDesc
  have hmax := hp.2.2.2.1
  have unique :=
    TruthCore.Results.Causality.PerfectRootIntellectFromGovernor.maximumEqualsActualRootAtBeing
      m w p.InAct MoreIn p.CausesIn p.esse n hp.1 hmax.1 hEM hGenus hEsse
  have named := hNaming n hmax (hGenus n hmax) hg.2 hr unique
  have one : IsTheOneGod σ.IsGod n := fun x h => unique x (hGodMaximal x h)
  exact ⟨n, hp, hi, hf, hm, hr, named,
    ⟨hs, hp.2.2.2.2, hg, one, hinf, himm, het, hint, hw⟩,
    hSuffice n hs hp.2.2.2.2 hg one hinf himm het hint hw⟩

open TruthCore.Causality.NecessaryClassicalGodRootControl
  (signature potency infinite eternal)
open TruthCore.Causality.RootPositiveIntellectWillControl
  (model profile prior component composite matterForm intellect will)

theorem checks : Checks := by
  have data := NecessaryClassicalGodRootControl.checks Classical.em
  have h := (interpretation signature model false profile transferAct potency
    (transferMore true) prior component composite matterForm infinite eternal intellect will).mp
    data.2.2.2.1
  refine ⟨fun _ _ _ => interpretation, h.1, ?_⟩
  intro G A
  have law := interpretation {signature with IsGod := G, HasClassicalAttributes := A}
    model false profile transferAct potency (transferMore true) prior component composite
    matterForm infinite eternal intellect will
  have eq : ∀ x, ActualRoot model false x ↔ x = .source := fun x => (h.2.1 x).symm
  constructor
  · intro hn
    obtain ⟨_, names, attr⟩ := law.mp hn
    exact ⟨fun x => (names x).trans (eq x), attr .source ((eq _).mpr rfl)⟩
  · rintro ⟨names, attr⟩
    refine law.mpr ⟨h.1, fun x => (names x).trans (eq x).symm, ?_⟩
    intro x hx
    exact ((eq x).mp hx).symm ▸ attr

end TruthCore.Results.Causality.RootDescription
