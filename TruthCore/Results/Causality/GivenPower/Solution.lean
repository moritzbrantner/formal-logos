module

public import TruthCore.Causality.GivenPower
public import TruthCore.Results.Causality.JointSuppliers.Solution
public import TruthCore.Results.Explanation.BorrowedExercise.Solution

@[expose] public section
namespace TruthCore.Results.Causality.GivenPower
open TruthCore.Causality.GivenPower
open TruthCore.Causality.JointSuppliers (Node)
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)
open TruthCore.Explanation.BorrowedExercise
open TruthCore.Causality.DerivativeJointPower (Supply)

theorem cause {B P R E G S : Type} (p : Profile B P R)
    (m : Networks p E G S) (cap : Powers p E S)
    (stable : Stable p m cap) (withdraw : Withdrawal p m) :
    LenderCause p m cap := by
  intro x hx g hg hb
  by_contra hn
  obtain ⟨s, hs, off⟩ := withdraw x hx g hg (fun c hc edge => hn ⟨c, hc, edge⟩)
  exact off (hb s hs (stable x hx g hg s hs))

theorem joining {B P R E G S : Type} (p : Profile B P R)
    (m : Networks p E G S) (cap : Powers p E S)
    (supply : Supplied p m cap) (one : OneBearer p m cap)
    (causeOfHolder : LenderCause p m cap) :
    LocalForksJoin (graph p) := by
  intro x y z hy hz
  by_cases same : y = z
  · subst z
    exact ⟨y, .refl, .refl⟩
  have hx : Shared p x := ⟨y, z, hy, hz, same⟩
  have trace : ∀ e, (m x).occurs (m x).actual e →
      Supply (lentGroups (m x)) (OwnActive (m x) (cap x)) e →
      ∃ f, OwnActive (m x) (cap x) f ∧
        Relation.ReflTransGen (fun u v => (graph p).edge v u)
          ((m x).bearer e) ((m x).bearer f) := by
    intro e actual deriv
    induction deriv with
    | intrinsic f hf => exact ⟨f, hf, .refl⟩
    | joint g hg _ ih =>
      by_cases hb : Borrowed (m x) (cap x) ((m x).groups.effect g)
      · obtain ⟨c, hc, step⟩ := causeOfHolder x hx g hg hb
        obtain ⟨f, hf, path⟩ := ih c hc (hg.2.2.2 c hc)
        exact ⟨f, hf, .head step path⟩
      · exact ⟨_, ⟨actual, (TruthCore.Results.Explanation.BorrowedExercise.retained_iff _ _ _).mpr hb⟩, .refl⟩
  have reach : ∀ u, (graph p).edge u x →
      ∃ f, OwnActive (m x) (cap x) f ∧
        Relation.ReflTransGen (fun v w => (graph p).edge w v) u ((m x).bearer f) := by
    intro u hu
    obtain ⟨e, rfl, active, deriv⟩ := supply x hx u hu
    exact trace e active deriv
  obtain ⟨f, hf, path⟩ := reach y hy
  obtain ⟨g, hg, path'⟩ := reach z hz
  rw [one x hx f g hf hg] at path
  exact ⟨_, path, path'⟩

open TruthCore.Causality.MaximumCausation.Control (plural)
open TruthCore.Causality.RootPositiveIntellectWillControl (profile)
open TruthCore.Causality.JointSuppliers.Control (a b r)
open TruthCore.Causality.GivenPower.Control

private theorem lending (k : Bool) (x : Node plural) (s : Row) :
    Lent (network k x) s .use ↔ s.2 = true := by
  constructor
  · rintro ⟨g, hg, _⟩
    exact hg.2.2.2 .loan rfl
  · intro on
    refine ⟨(), ⟨trivial, fun _ => trivial, ⟨.loan, rfl⟩, ?_⟩, rfl⟩
    rintro e (rfl : e = Event.loan)
    exact on

private theorem actual (k : Bool) (x : Node plural) :
    Lender (network k x) (network k x).actual () := by
  obtain ⟨_, h, _⟩ := (lending k x (network k x).actual).mpr rfl
  exact h

private theorem instrument (k : Bool) (x : Node plural) :
    Instrument (network k x) (conditionalPower x) .use :=
  ⟨fun s _ => (lending k x s).mpr, trivial, (), actual k x, rfl⟩

private theorem source (k : Bool) (x : Node plural) (e : Event) (ne : e ≠ .use)
    (power : Row → Event → Prop) (h : power (Set.univ, true) e) :
    OwnActive (network k x) power e := by
  refine ⟨?_, (Set.univ, true), ⟨fun _ => rfl, fun _ => rfl⟩, h, ?_⟩
  · cases e <;> first | exact trivial | exact rfl
  · rintro ⟨_, _, eq⟩
    exact ne eq.symm

private theorem available (k : Bool) (x : Node plural) (power : Row → Event → Prop)
    (loan : power (Set.univ, true) .loan) (direct : power (Set.univ, true) .direct)
    (y : Node plural) (either : y.val = .source ∨ y.val = .supporter) :
    ∃ e, (network k x).bearer e = y ∧
      (network k x).occurs (network k x).actual e ∧
      Supply (lentGroups (network k x)) (OwnActive (network k x) power) e := by
  rcases either with h | h
  · exact ⟨.direct, Subtype.ext h.symm, trivial,
      .intrinsic _ (source k x .direct (by intro h; cases h) power direct)⟩
  · refine ⟨.use, Subtype.ext h.symm, trivial, .joint () (actual k x) ?_⟩
    rintro e (rfl : e = Event.loan)
    exact .intrinsic _ (source k x .loan (by intro h; cases h) power loan)

private theorem uniqueHolder (k : Bool) (x : Node plural) (e : Event)
    (h : OwnActive (network k x) (conditionalPower x) e) : (network k x).bearer e = a := by
  cases e with
  | direct | loan => rfl
  | use =>
    exact False.elim (((TruthCore.Results.Explanation.BorrowedExercise.retained_iff _ _ _).mp h.2)
      (instrument k x).1)

private theorem agreement (k : Bool) : Matches k := by
  refine ⟨⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ => ⟨trivial, ?_, trivial⟩⟩,
    ?_, instrument k r, fun s => ⟨fun _ => rfl, fun _ => rfl⟩,
    fun _ hs => ⟨Iff.rfl, Iff.rfl, hs.1⟩,
    (∅, true), ⟨fun _ => rfl, fun _ => rfl⟩, rfl, fun h => h⟩
  · intro e _
    cases e <;> first | exact trivial | exact rfl
  · intro e _
    cases e <;> first | exact trivial | exact rfl

theorem tests : Control.Tests := by
  have shared : Shared plural r :=
    ⟨a, b, ⟨by decide, trivial, trivial, .inl ⟨rfl, rfl⟩⟩,
      ⟨by decide, trivial, trivial, .inr ⟨rfl, .inl rfl⟩⟩, by intro h; cases h⟩
  have no : ¬ (graph plural).edge a b := by
    rintro ⟨_, _, _, ⟨_, h⟩ | ⟨h, _⟩⟩ <;> cases h
  have off : (network false r).allowed (∅, false) :=
    ⟨fun h => False.elim h, fun h => by cases h⟩
  have noLoan : ∀ x, ¬ Lent (network false x) (∅, false) .use :=
    fun x h => Bool.false_ne_true ((lending false x _).mp h)
  have sup (k : Bool) (pow : Powers plural Event Row)
      (hp : ∀ x e, pow x (Set.univ, true) e) : Supplied plural (network k) pow := by
    intro x _ y hy
    apply available k x _ (hp _ _) (hp _ _)
    exact hy.2.2.2.imp And.left And.left
  have yes : (graph profile).edge a b :=
    ⟨by decide, trivial, trivial, .inl ⟨rfl, by decide⟩⟩
  have give : Withdrawal profile (network true) := by
    intro _ _ _ _ hn
    exact False.elim (hn .loan rfl yes)
  have stable : Stable profile (network true) conditionalPower :=
    fun _ _ _ _ _ hs => hs.2 rfl
  have given := cause profile _ _ stable give
  have supplied : Supplied profile (network true) conditionalPower := by
    intro x _ y hy
    apply available true x _ trivial trivial
    exact hy.2.2.2.imp And.left And.left
  have one : OneBearer profile (network true) conditionalPower :=
    fun x _ e f h j => (uniqueHolder true x e h).trans (uniqueHolder true x f j).symm
  have retained : Retained (network false r) capAll .use :=
    ⟨_, off, trivial, noLoan r⟩
  refine ⟨JointSuppliers.tests, ?_, ⟨?_, ?_⟩, ⟨fun _ _ _ _ _ hs => hs.2 rfl, ?_⟩,
    ⟨⟨retained, trivial, (), actual false r, rfl⟩,
      sup false _ (fun _ _ => trivial), fun _ _ _ _ _ _ => trivial, ?_, ?_⟩,
    ⟨?_, supplied, one, stable, give, given, joining profile _ _ supplied one given⟩⟩
  · intro k
    refine ⟨agreement k, sup k _ (by intro x e; cases e <;> first | exact trivial | exact rfl),
      fun x _ e f h j => (uniqueHolder k x e h).trans (uniqueHolder k x f j).symm, ?_⟩
    intro hc
    obtain ⟨e, he, edge⟩ := hc r shared () (actual k r) (instrument k r).1
    change e = Event.loan at he
    subst e
    exact no edge
  · exact fun x _ _ _ _ => ⟨_, off, noLoan x⟩
  · exact fun h => Bool.false_ne_true (h r shared () (actual false r) _ off)
  · intro h
    obtain ⟨s, hs, hn⟩ := h r shared () (actual true r) (by
      rintro e (rfl : e = Event.loan)
      exact no)
    exact hn ((lending true r s).mpr (hs.2 rfl))
  · exact fun x _ _ _ hb => False.elim (noLoan x (hb _ off trivial))
  · intro h
    have eq : a = b := h r shared .direct .use
      (source false r .direct (by intro h; cases h) capAll trivial) ⟨trivial, retained⟩
    cases eq
  · exact ⟨a, b, ⟨by decide, trivial, trivial, .inl ⟨rfl, by decide⟩⟩,
      ⟨by decide, trivial, trivial, .inr ⟨rfl, rfl⟩⟩, by intro h; cases h⟩

end TruthCore.Results.Causality.GivenPower
