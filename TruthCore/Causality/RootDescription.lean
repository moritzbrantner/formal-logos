module

public import TruthCore.Causality.NecessaryClassicalGodRootControl
public import TruthCore.Logic.ExcludedMiddle

/-! Analyst comparison of the existential description and its interpretation
in an arbitrary case signature. All attribute predicates keep their existing
meanings. The classifier of concrete individuals stays part of the profile. -/

@[expose] public section
namespace TruthCore.Causality.RootDescription
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge (EsseCauseIsActualConcreteGround)
open TruthCore.Causality.DirectEsseRootPerfectionGoodness (PerfectRootAt)
open TruthCore.Causality.RootPositiveIntellectWill (NecessaryPositiveRootIntellectWillAt)
open TruthCore.Causality.NecessaryClassicalGodRoot (NecessaryClassicalGodRootAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

/-- The selected root and its properties with no name or signature.
PerfectRootAt already includes actuality, necessity, uniqueness among
actual roots, maximality in esse and perfection. -/
def Described {W B Principle Respect : Type}
    (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B Principle Respect)
    (GoodIn InPotency : B → Respect → Prop) (MoreIn : Respect → B → B → Prop)
    (PriorSimply ComponentOf : B → B → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : B → Prop)
    (n : B) : Prop :=
  PerfectRootAt m w p.InAct MoreIn p.esse n ∧
    IsSupremelyGood p.InAct GoodIn p.CausesIn p.esse n ∧
    p.esseOf n = p.essenceOf n ∧ IsSimple Composite n ∧
    IsFirstBeing PriorSimply n ∧ ¬ MatterForm n ∧ RemoteFromAll ComponentOf n ∧
    Infinite n ∧ IsImmutable InPotency n ∧ Eternal n ∧ HasIntellect n ∧ HasWill n

/-- Uniqueness concerns this description. No name occurs in it. -/
def UniqueDescription {W B Principle Respect : Type}
    (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B Principle Respect)
    (GoodIn InPotency : B → Respect → Prop) (MoreIn : Respect → B → B → Prop)
    (PriorSimply ComponentOf : B → B → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : B → Prop) : Prop :=
  ∃! n, Described m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill n

/-- Exact condition on both fields. The attribute field is free away
from the actual root. The root predicate is evaluated at w alone. -/
def Interpreted {W Principle Respect : Type} (σ : Signature)
    (m : Profile W σ.Being) (w : W)
    (p : PrimaPars.Question3.Article4.Profile σ.Being Principle Respect)
    (GoodIn InPotency : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (PriorSimply ComponentOf : σ.Being → σ.Being → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop) : Prop :=
  NecessaryClassicalGodRootAt σ m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill ↔
    UniqueDescription m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill ∧
    (∀ x, σ.IsGod x ↔ ActualRoot m w x) ∧
    (∀ x, ActualRoot m w x → σ.HasClassicalAttributes x)

open TruthCore.Causality.NecessaryClassicalGodRootControl (signature potency infinite eternal)
open TruthCore.Causality.RootPositiveIntellectWillControl
  (model profile prior component composite matterForm intellect will)

/-- A populated instance and every reassignment of the two signature
fields. Changing either field never changes the underlying description. -/
def Checks : Prop :=
  (∀ (W Principle Respect : Type) (σ : Signature)
    (m : Profile W σ.Being) (w : W)
    (p : PrimaPars.Question3.Article4.Profile σ.Being Principle Respect)
    (GoodIn InPotency : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (PriorSimply ComponentOf : σ.Being → σ.Being → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop),
    Interpreted σ m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill) ∧
  UniqueDescription model false profile transferAct potency (transferMore true)
    prior component composite matterForm infinite eternal intellect will ∧
  ∀ G A : TransferRole → Prop,
    NecessaryClassicalGodRootAt {signature with IsGod := G, HasClassicalAttributes := A}
      model false profile transferAct potency (transferMore true) prior component composite
      matterForm infinite eternal intellect will ↔
    (∀ x, G x ↔ x = .source) ∧ A .source

end TruthCore.Causality.RootDescription
