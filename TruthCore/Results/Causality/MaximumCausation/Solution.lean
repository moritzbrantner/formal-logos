module

public import TruthCore.Causality.MaximumCausation
public import TruthCore.Causality.MathlibBridges
public import TruthCore.Results.Causality.SourceWitness.Solution
public import TruthCore.Results.Causality.Q44SourceSupply.Solution
public import TruthCore.Results.Causality.SpineRivalsRootEsse.Solution

@[expose] public section
namespace TruthCore.Results.Causality.MaximumCausation
open TruthCore.Causality.MaximumCausation
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Latin.Aquinas.DeEnte (ActualEsseCause)
open TruthCore.Case.Catholicism
open TruthCore.Causality.SourceForest (WeaklyConnected UpstreamConfluent)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)

/-- Composition reduces any upstream path with unequal endpoints to one
edge, even if some intermediate points repeat. -/
private theorem collapse {B P R : Type} (p : Profile B P R)
    (hCompose : ActualEsseCauseComposes p)
    {x y : {x // p.InAct x p.esse}}
    (path : Relation.ReflTransGen (fun u v => (graph p).edge v u) x y)
    (hne : y.val ≠ x.val) : (graph p).edge y x := by
  have forward := (Relation.reflTransGen_swap (r := (graph p).edge)).mp path
  have raw : Relation.ReflTransGen (ActualEsseCause p) y.val x.val :=
    forward.lift Subtype.val (fun _ _ h => h)
  have chain := (Relation.reflTransGen_iff_eq_or_transGen.mp raw).resolve_left (Ne.symm hne)
  exact ⟨hne, y.property, x.property, Q44SourceSupply.causeOfChain p hCompose y.property chain⟩

/-- Where a path already confers causal responsibility, local joining
suffices without any condition excluding infinite regress. -/
theorem confluence {B P R : Type} (p : Profile B P R)
    (hCompose : ActualEsseCauseComposes p)
    (hFork : LocalForksJoin (graph p)) : UpstreamConfluent (graph p) := by
  classical
  intro x y z hy hz
  by_cases ey : y.val = x.val
  · exact ⟨z, (Subtype.ext ey : y = x).symm ▸ hz, .refl⟩
  by_cases ez : z.val = x.val
  · exact ⟨y, .refl, (Subtype.ext ez : z = x).symm ▸ hy⟩
  exact hFork x y z (collapse p hCompose hy ey) (collapse p hCompose hz ez)

theorem universal {B P R : Type} (p : Profile B P R) (MoreIn : R → B → B → Prop)
    (hExclusion : MaximumHasNoDistinctEsseCause p.InAct MoreIn p.CausesIn p.esse)
    (hCompose : ActualEsseCauseComposes p)
    (hConnect : WeaklyConnected (graph p))
    (hFork : LocalForksJoin (graph p)) :
    MaximumInBeingCausesAllBeingsReading p.InAct MoreIn p.CausesIn p.esse := by
  intro m hm x hne hx
  have hs : (graph p).Source ⟨m, hm.1⟩ := by
    rintro ⟨c, hc⟩
    exact hExclusion m hm c.val hc.1 hc.2.2.2
  have route := SourceWitness.path_to_source (graph p) hConnect
    (confluence p hCompose hFork) _ hs ⟨x, hx⟩
  have path := (TruthCore.Causality.finiteCausalPath_iff_reflTransGen _ _ _).mp route
  exact (collapse p hCompose path (Ne.symm hne)).2.2.2

/-- Audit the converse under an actual maximum. In particular a proposed
defence of joining by appeal to the maximum's causal scope would be circular. -/
theorem converse {B P R : Type} (p : Profile B P R) (MoreIn : R → B → B → Prop)
    (m : B) (hm : IsMaximumIn p.InAct MoreIn p.esse m)
    (h : MaximumInBeingCausesAllBeingsReading p.InAct MoreIn p.CausesIn p.esse) :
    WeaklyConnected (graph p) ∧ LocalForksJoin (graph p) := by
  classical
  let s : {x // p.InAct x p.esse} := ⟨m, hm.1⟩
  have toSource (x : {x // p.InAct x p.esse}) : x = s ∨ (graph p).edge s x := by
    by_cases he : x.val = m
    · exact .inl (Subtype.ext he)
    · exact .inr ⟨Ne.symm he, hm.1, x.property, h m hm x.val he x.property⟩
  constructor
  · have connected (x) : Relation.EqvGen (graph p).edge s x := by
      rcases toSource x with rfl | edge
      · exact .refl _
      · exact .rel _ _ edge
    exact fun x y => .trans _ _ _ (.symm _ _ (connected x)) (connected y)
  · have reach (x) : Relation.ReflTransGen (fun u v => (graph p).edge v u) x s := by
      rcases toSource x with rfl | edge
      · exact .refl
      · exact .single edge
    exact fun _ y z _ _ => ⟨s, reach y, reach z⟩

open TruthCore.Causality.RootPositiveIntellectWillControl (profile)
open TruthCore.Causality.SpineRivalsRootEsse (SomeMaximumLeavesBeingToAnother)
open TruthCore.Causality.MaximumCausation.Control
attribute [local instance] transferFourForallDecidable

private theorem via {N : Type} (G : TruthCore.Logic.Regress.Graph N)
    (s : N) (hs : ∀ x, Relation.EqvGen G.edge x s) : WeaklyConnected G :=
  fun x y => .trans _ _ _ (hs x) (.symm _ _ (hs y))

private theorem uniqueJoins (p : Table)
    (h : ∀ x y z, p.CausesIn y x p.esse → p.CausesIn z x p.esse → y = z) :
    LocalForksJoin (graph p) := by
  intro x y z hy hz
  have eq : y = z := Subtype.ext (h _ _ _ hy.2.2.2 hz.2.2.2)
  subst z
  exact ⟨y, .refl, .refl⟩

private theorem omitted (p : Table) (hx : p.InAct .producer p.esse)
    (hm : IsMaximumIn p.InAct (transferMore true) p.esse .source)
    (h : ¬ p.CausesIn .source .producer p.esse) (hc : p.CausesIn .supporter .producer p.esse) :
    failure p := by
  have rival : SomeMaximumLeavesBeingToAnother p.InAct (transferMore true) p.CausesIn p.esse :=
    ⟨.source, .producer, .supporter, hm, by decide, hx, h, by decide, by decide, hc⟩
  exact ⟨rival, SpineRivalsRootEsse.idleMaximum_excludes _ _ _ _ rival⟩

theorem sharedEffect {B P R : Type} (p : Profile B P R) (MoreIn : R → B → B → Prop)
    (hExclusion : MaximumHasNoDistinctEsseCause p.InAct MoreIn p.CausesIn p.esse)
    (hCompose : ActualEsseCauseComposes p)
    (hConnect : WeaklyConnected (graph p))
    (hRival : SomeMaximumLeavesBeingToAnother p.InAct MoreIn p.CausesIn p.esse) :
    SeparateSuppliers p MoreIn := by
  classical
  obtain ⟨m, x, _, hm, hne, hx, hmiss, _⟩ := hRival
  let Node := {b // p.InAct b p.esse}
  let s : Node := ⟨m, hm.1⟩
  let covered (y : Node) := y = s ∨ (graph p).edge s y
  have source : (graph p).Source s := by
    rintro ⟨y, hy⟩
    exact hExclusion m hm y.val hy.1 hy.2.2.2
  by_contra noPair
  have stable {a b : Node} (edge : (graph p).edge a b) : covered a ↔ covered b := by
    constructor
    · rintro (rfl | ha)
      · exact Or.inr edge
      · have hb : s.val ≠ b.val := fun h =>
          source ⟨a, (Subtype.ext h : s = b).symm ▸ edge⟩
        exact Or.inr ⟨hb, s.property, b.property,
          hCompose _ _ _ s.property ha.2.2.2 edge⟩
    · rintro (rfl | hb)
      · exact (source ⟨a, edge⟩).elim
      · by_cases eq : s.val = a.val
        · exact Or.inl (Subtype.ext eq.symm)
        by_contra outside
        apply noPair
        refine ⟨s, a, b, hm, hb, edge, ?_⟩
        rintro ⟨k, hsk, hak⟩
        have hks : k = s :=
          (Relation.reflTransGen_iff_eq (fun y he => source ⟨y, he⟩)).mp hsk
        subst k
        exact outside (.inr (collapse p hCompose hak eq))
  have same {a b : Node} (path : Relation.EqvGen (graph p).edge a b) :
      covered a ↔ covered b := by
    induction path with
    | rel _ _ edge => exact stable edge
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ha hb => exact ha.trans hb
  rcases (same (hConnect s ⟨x, hx⟩)).mp (.inl rfl) with heq | edge
  · exact hne (congrArg Subtype.val heq)
  · exact hmiss edge.2.2.2

theorem tests : Control.Tests := by
  have max : IsMaximumIn profile.InAct (transferMore true) false .source := by
    refine ⟨trivial, ?_⟩
    intro x
    cases x <;> decide
  have ex : excluded profile ∧ excluded plural ∧ excluded separate ∧ excluded relay := by
    unfold excluded MaximumHasNoDistinctEsseCause IsMaximumIn
    dsimp only [plural, separate, relay, table, profile, transferAct, transferMore, transferCause]
    repeat' apply And.intro
    all_goals decide
  obtain ⟨ep, ea, eb, ec⟩ := ex
  have comp : ActualEsseCauseComposes profile ∧ ActualEsseCauseComposes plural ∧
      ActualEsseCauseComposes separate ∧ ActualEsseCauseComposes inverted := by
    unfold ActualEsseCauseComposes ActualEsseCause
    simp only [ite_true, Bool.false_eq_true, ite_false, true_and, true_implies, plural, separate, inverted, table, profile, transferAct, transferCause]
    repeat' apply And.intro
    all_goals decide
  obtain ⟨cp, ca, cb, cd⟩ := comp
  have original :
      MaximumInBeingCausesAllBeingsReading profile.InAct (transferMore true) profile.CausesIn false := by
    unfold MaximumInBeingCausesAllBeingsReading IsMaximumIn CausesAllInGenus
    dsimp only [profile, transferAct, transferMore, transferCause]
    decide
  obtain ⟨link, join⟩ := converse profile (transferMore true) .source max original
  have la : WeaklyConnected (graph plural) := by
    let r : {x // plural.InAct x plural.esse} := ⟨.recipient, trivial⟩
    let c : {x // plural.InAct x plural.esse} := ⟨.supporter, trivial⟩
    apply via _ r
    rintro ⟨x, hx⟩
    cases x
    · exact .rel _ _ ⟨(fun h => nomatch h), trivial, trivial, .inl ⟨rfl, rfl⟩⟩
    · exact .rel _ _ ⟨(fun h => nomatch h), trivial, trivial, .inr ⟨rfl, .inl rfl⟩⟩
    · exact .trans _ c _ (.symm _ _ (.rel _ _
        ⟨(fun h => nomatch h), trivial, trivial, .inr ⟨rfl, .inr rfl⟩⟩))
        (.rel _ _ ⟨(fun h => nomatch h), trivial, trivial, .inr ⟨rfl, .inl rfl⟩⟩)
    · exact .refl _
  have lc : WeaklyConnected (graph relay) := by
    let s : {x // relay.InAct x relay.esse} := ⟨.source, trivial⟩
    let c : {x // relay.InAct x relay.esse} := ⟨.supporter, trivial⟩
    apply via _ s
    rintro ⟨x, hx⟩
    cases x
    · exact .refl _
    · exact .symm _ _ (.rel _ _ ⟨(fun h => nomatch h), trivial, trivial, .inl ⟨rfl, .inl rfl⟩⟩)
    · exact .symm _ _ (.rel _ _ ⟨(fun h => nomatch h), trivial, trivial, .inl ⟨rfl, .inr rfl⟩⟩)
    · exact .symm _ _ (.trans _ c _
        (.rel _ _ ⟨(fun h => nomatch h), trivial, trivial, .inl ⟨rfl, .inl rfl⟩⟩)
        (.rel _ _ ⟨(fun h => nomatch h), trivial, trivial, .inr ⟨rfl, rfl⟩⟩))
  have ld : WeaklyConnected (graph inverted) := by
    apply via _ ⟨.supporter, trivial⟩
    rintro ⟨x, hx⟩
    by_cases h : x = .supporter
    · subst x
      exact .refl _
    · exact .symm _ _ (.rel _ _ ⟨Ne.symm h, trivial, trivial, rfl, h⟩)
  have jb : LocalForksJoin (graph separate) := by
    apply uniqueJoins
    dsimp only [separate, table, profile]
    decide
  have jc : LocalForksJoin (graph relay) := by
    apply uniqueJoins
    dsimp only [relay, table, profile]
    decide
  have jd : LocalForksJoin (graph inverted) := by
    apply uniqueJoins
    dsimp only [inverted, table, profile]
    decide
  have fa := omitted plural trivial max (by dsimp [plural, table, profile]; decide)
    (.inr ⟨rfl, .inr rfl⟩)
  have fb := omitted separate trivial max (by dsimp [separate, table, profile]; decide)
    (.inr ⟨rfl, rfl⟩)
  have fd := omitted inverted trivial max (by dsimp [inverted, table, profile]; decide)
    ⟨rfl, by decide⟩
  have fc : failure relay := by
    have rival : SomeMaximumLeavesBeingToAnother relay.InAct (transferMore true)
        relay.CausesIn relay.esse :=
      ⟨.source, .recipient, .supporter, max, by decide, trivial,
        by dsimp [relay, table, profile]; decide, by decide, by decide, .inr ⟨rfl, rfl⟩⟩
    exact ⟨rival, SpineRivalsRootEsse.idleMaximum_excludes _ _ _ _ rival⟩
  exact ⟨⟨ep, cp, link, join, max, universal profile _ ep cp link join⟩,
    ⟨ea, ca, la, fun h => fa.2 (universal plural _ ea ca la h), fa⟩,
    ⟨eb, cb, fun h => fb.2 (universal separate _ eb cb h jb), jb, fb⟩,
    ⟨ec, fun h => fc.2 (universal relay _ ec h lc jc), lc, jc, fc⟩,
    ⟨fun h => fd.2 (universal inverted _ h cd ld jd), cd, ld, jd, fd⟩⟩

end TruthCore.Results.Causality.MaximumCausation
