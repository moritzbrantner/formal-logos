module

public import TruthCore.Causality.RootRange
public import TruthCore.Results.Causality.RootCoexistence.Solution

@[expose] public section
namespace TruthCore.Results.Causality.RootRange
open TruthCore.Causality.RootRange
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.RootIndividuation (Matches)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism (IsPerfect)

private theorem realizes {B P R : Type} (p : PrimaPars.Question3.Article4.Profile B P R)
    {x : B} (h : IsPerfect p.InAct x) (r : R) :
    p.InAct x r ↔ ∃ z, p.InAct z r :=
  ⟨fun hx => ⟨x, hx⟩, fun ⟨z, hz⟩ => h z r hz⟩

theorem matching {W B P R : Type} (m : Profile W B) (w : W)
    (p : W → PrimaPars.Question3.Article4.Profile B P R)
    (nature : B → P) (content : P → R → Prop)
    (hFull : Coverage m w p)
    (hReflect : Reflects m w p nature content)
    (hRange : SameRange m w p) :
    Matches m w nature content := by
  intro x hx v hv
  obtain ⟨y, hy, perfect⟩ := hFull.2 v hv
  refine ⟨y, hy, fun r => ?_⟩
  exact (hReflect w (Or.inl rfl) x hx r).trans <|
    (realizes (p w) (hFull.1 x hx) r).trans <| (hRange v hv r).trans <|
    (realizes (p v) perfect r).symm.trans (hReflect v (Or.inr hv) y hy r).symm

theorem reverse : Reverse := by
  rintro W B P R m w p nature content ⟨x, hx, px⟩ full bridge matched v hv r
  obtain ⟨y, hy, agree⟩ := matched x hx v hv
  exact (realizes (p w) px r).symm.trans <| (bridge w (Or.inl rfl) x hx r).symm.trans <|
    (agree r).trans <| (bridge v (Or.inr hv) y hy r).trans <| realizes (p v) (full v hv y hy) r

open TruthCore.Causality.RootRange.Control
open TruthCore.Causality.RetainedGround.Model (swap)

private theorem localRoot (v : Bool) : ActualRoot swap v v :=
  ⟨⟨trivial, rfl⟩, fun _ h => h.2.2.2.2⟩

private theorem perfect (b v x : Bool) (hx : ActualRoot swap v x) :
    IsPerfect (scene b v).InAct x := by
  intro z r hz
  have eq : z = x := hz.1.symm.trans hx.1.2
  exact eq ▸ hz

private theorem reflects (b : Bool) : Reflects swap false (scene b) id (feature b) :=
  fun _ _ _ hx _ => ⟨fun h => ⟨hx.1.2, h⟩, fun h => h.2⟩

theorem tests : Control.Tests := by
  have full : ∀ b, Coverage swap false (scene b) :=
    fun b => ⟨perfect b false, fun v _ => ⟨v, localRoot v, perfect b v v (localRoot v)⟩⟩
  have same : SameRange swap false (scene true) :=
    fun v _ _ => ⟨fun _ => ⟨v, rfl, Or.inr (Or.inl rfl)⟩,
      fun _ => ⟨false, rfl, Or.inr (Or.inl rfl)⟩⟩
  have gap : ¬ SameRange swap false (scene false) := by
    intro h
    obtain ⟨y, hy, has⟩ := (h true trivial true).mp ⟨false, rfl, Or.inr (Or.inr rfl)⟩
    subst y
    simp [feature] at has
  refine ⟨fun b => ⟨full b, reflects b⟩,
    ⟨same, matching swap false _ _ _ (full true) (reflects true) same, ?_⟩,
    ⟨gap, fun h => gap (reverse swap false _ _ _ ⟨false, localRoot false,
      perfect false false false (localRoot false)⟩ (fun v _ => perfect false v) (reflects false) h),
      ?_⟩, RootCoexistence.tests.1.2.2.2.2⟩
  · intro h
    exact Bool.false_ne_true (h false true true ⟨rfl, localRoot false, trivial, localRoot true,
      fun _ => ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr (Or.inl rfl)⟩⟩)
  · rintro x v y ⟨_, hx, _, _, agree⟩
    have eq : false = x := hx.1.2
    subst x
    have has := (agree true).mp (Or.inr (Or.inr rfl))
    simp [feature] at has
    exact has.symm

end TruthCore.Results.Causality.RootRange
