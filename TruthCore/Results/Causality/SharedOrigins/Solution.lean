module

public import TruthCore.Causality.SharedOrigins
public import TruthCore.Results.Causality.PopulationPaths.Solution

@[expose] public section
namespace TruthCore.Results.Causality.SharedOrigins
open TruthCore.Causality.SharedOrigins
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.ConcreteExistentialSupply (graph)
open TruthCore.Causality.NecessarilyUnderived (ActualReflexive)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.RootCoexistence (Local Stable Together)

theorem weaken {W B : Type} {m : Profile W B} {u v : W}
    (h : Keep m (ActualConcreteGround m) u v) :
    Keep m (fun t y _ => m.ontic.ExistsAt t y) u v := by
  intro x hx hv incoming
  obtain ⟨y, hy, hvy⟩ := h x hx hv incoming
  exact ⟨y, hy, hvy.2.1⟩

theorem available {W B : Type} (m : Profile W B) (w : W)
    (ha : Active m w) : Available m w := by
  intro u v
  exact Relation.EqvGen.mono (fun _ _ h => ⟨h.1, weaken h.2⟩) u v (ha u v)

/-- Descend among the shared individuals, carrying a path whose steps
pass the test. The step rule excludes a ground at either end world
for the individual reached. -/
theorem descend {W B : Type} (m : Profile W B) (u v : W) (test : W → B → B → Prop)
    (present : ∀ y x, test v y x → m.ontic.ExistsAt v y)
    (keep : Keep m test u v) (x : {a // ActualConcrete m u a})
    (hx : m.ontic.ExistsAt v x.val) (acc : Acc (graph m u).edge x) :
    ∃ z, ActualRoot m u z ∧ ActualRoot m v z ∧
      Relation.ReflTransGen (fun y b => ActualConcreteGround m u y b ∧ test v y b) z x.val := by
  let step := fun y b => ActualConcreteGround m u y b ∧ test v y b
  obtain ⟨z, ⟨hz, path⟩, minimal⟩ := TruthCore.Logic.RootDescent.acc_exists_minimal
    (P := fun a : {a // ActualConcrete m u a} =>
      m.ontic.ExistsAt v a.val ∧ Relation.ReflTransGen step a.val x.val)
    (fun _ _ => Classical.em _) acc ⟨hx, .refl⟩
  have stop : ¬ ((∃ y, ActualConcreteGround m u y z.val) ∨
      ∃ y, ActualConcreteGround m v y z.val) := by
    intro incoming
    obtain ⟨y, hy, pass⟩ := keep z.val z.property hz incoming
    exact minimal ⟨y, hy.1, hy.2.1⟩ hy.2.2 ⟨present _ _ pass, path.head ⟨hy, pass⟩⟩
  exact ⟨z.val, ⟨z.property, fun y h => stop (.inl ⟨y, h⟩)⟩,
    ⟨⟨z.property.1, hz⟩, fun y h => stop (.inr ⟨y, h⟩)⟩, path⟩

theorem throughout {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w) (hl : Local m w) (ha : Available m w) :
    ∃ z, ActualRoot m w z ∧ ∀ v, m.ontic.frame.access w v → ActualRoot m v z := by
  obtain ⟨z, hz, _⟩ := hl w hr
  let agree := fun a b : {s // m.ontic.frame.access w s} =>
    ActualRoot m a.val z ↔ ActualRoot m b.val z
  have eqv : Equivalence agree := ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
  let : IsEquiv _ agree := eqv.isEquiv
  refine ⟨z, hz, fun v hv => ?_⟩
  have same : agree ⟨w, hr⟩ ⟨v, hv⟩ := by
    refine Relation.EqvGen.eqvGen_le ?_ _ _ (ha ⟨w, hr⟩ ⟨v, hv⟩)
    rintro a b ⟨⟨x, hx, _, _, acc⟩, keep⟩
    obtain ⟨y, ya, yb, _⟩ := descend m a.val b.val _ (fun _ _ h => h) keep x hx acc
    obtain ⟨_, _, ua⟩ := hl a.val a.property
    obtain ⟨_, _, ub⟩ := hl b.val b.property
    exact ⟨fun h => ((ua y ya).trans (ua z h).symm) ▸ yb,
      fun h => ((ub y yb).trans (ub z h).symm) ▸ ya⟩
  exact same.mp hz

theorem necessary {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w) (hl : Local m w) (ha : Available m w) :
    NecessaryActualRootAt m w := by
  obtain ⟨hs, ht⟩ := (RootCoexistence.comparison _ _ m w (hl w hr) hl).1.mpr
    (throughout m w hr hl ha)
  obtain ⟨x, hx, _⟩ := hl w hr
  exact RootCoexistence.necessary m w ⟨x, hx⟩ hl hs ht

/-- A graph without steps between distinct nodes cannot connect them. -/
theorem separated {A : Type} {r : A → A → Prop} {a b : A}
    (different : a ≠ b) (same : ∀ x y, r x y → x = y) : ¬ Relation.EqvGen r a b :=
  fun p => different (Relation.EqvGen.eqvGen_le (r' := Eq) same a b p)

open Control Control.Item
open TruthCore.Causality.RetainedGround.Model (table Role)
open TruthCore.Causality.RetainedGround.Model.Role
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Causality.SubtractionArgument (NoNewcomer ConcretePresence)
open TruthCore.Results.Causality.NecessarySupportCoverage (wf_of_rank)

private def rank : Item → Nat
  | root => 0
  | supplier .. => 1
  | target => 2

private theorem gridStep (u v : Bool × Bool) (slot b : Bool)
    (hu : present u (supplier slot b)) (hv : present v (supplier slot b)) :
    Start grid u v ∧ Keep grid (ActualConcreteGround grid) u v := by
  have wf : WellFounded (graph grid u).edge := by
    apply wf_of_rank _ (fun x => rank x.val)
    rintro ⟨x, _⟩ ⟨y, _⟩ ⟨_, _, h⟩
    cases x <;> cases y <;> simp_all [link, rank]
  have supply (w) (h : present w (supplier slot b)) :
      ActualConcreteGround grid w (supplier slot b) target :=
    ⟨trivial, h, h, trivial, trivial⟩
  refine ⟨⟨⟨target, trivial, trivial⟩, trivial, ⟨_, supply u hu⟩, ⟨_, supply v hv⟩, wf.apply _⟩, ?_⟩
  intro x hx there incoming
  cases x with
  | root =>
    rcases incoming with ⟨y, _, _, _, _, h⟩ | ⟨y, _, _, _, _, h⟩ <;> cases y <;> cases h
  | supplier i c =>
    exact ⟨root, ⟨trivial, trivial, trivial, hx.2, trivial⟩,
      ⟨trivial, trivial, trivial, there, trivial⟩⟩
  | target => exact ⟨_, supply u hu, supply v hv⟩

private theorem gridRoot (w : Bool × Bool) : ActualRoot grid w root := by
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  rintro y ⟨_, _, _, _, h⟩
  cases y <;> cases h

private theorem changing :
    Local switch false ∧ Available switch false ∧ ¬ Active switch false ∧
    (∀ v, ActualConcreteGround switch v (middle v) recipient) ∧
    NecessaryActualRootAt switch false := by
  have ground (v : Bool) : ActualConcreteGround switch v (middle v) recipient :=
    ⟨trivial, trivial, trivial, fun _ => rfl⟩
  have base (v b : Bool) : ActualConcreteGround switch v source (middle b) :=
    ⟨trivial, trivial, trivial, by intro e; cases e⟩
  have root (v : Bool) : ActualRoot switch v source := by
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    rintro y ⟨_, _, h, _⟩
    cases y <;> cases h
  have hl : Local switch false := by
    intro v _
    refine ⟨source, root v, ?_⟩
    intro x hx
    cases x with
    | source => rfl
    | middle b => exact (hx.2 source (base v b)).elim
    | recipient => exact (hx.2 _ (ground v)).elim
  have ha : Available switch false := by
    intro u v
    refine .rel _ _ ⟨⟨⟨middle false, trivial, trivial⟩, trivial, ⟨_, base _ _⟩,
      ⟨_, base _ _⟩, .intro _ ?_⟩, ?_⟩
    · rintro ⟨y, _⟩ ⟨h, _⟩
      cases y with
      | source =>
        refine .intro _ ?_
        rintro ⟨z, _⟩ ⟨h, _⟩
        cases z <;> cases h
      | _ => cases h
    · intro x _ _ incoming
      cases x with
      | source =>
        rcases incoming with ⟨y, h⟩ | ⟨y, h⟩ <;> exact ((root _).2 y h).elim
      | middle b => exact ⟨_, base _ b, trivial⟩
      | recipient => exact ⟨_, ground _, trivial⟩
  refine ⟨hl, ha, ?_, ground, necessary _ _ trivial hl ha⟩
  intro paths
  refine separated (a := ⟨false, trivial⟩) (b := ⟨true, trivial⟩) ?_ ?_ (paths _ _)
  · intro h
    exact Bool.false_ne_true (congrArg Subtype.val h)
  · intro a b step
    obtain ⟨y, ay, by'⟩ := step.2 recipient ⟨trivial, trivial⟩ trivial (.inl ⟨_, ground a.val⟩)
    exact Subtype.ext (Role.middle.inj ((ay.2.2.2 rfl).symm.trans (by'.2.2.2 rfl)))

private theorem replacement :
    Local tower false ∧ Start tower false true ∧
    (∀ v, ActualRoot tower v (some (some v)) ∧
      ActualConcreteGround tower v (some (some v)) (some none) ∧
      ActualConcreteGround tower v (some none) none) ∧
    ¬ Available tower false ∧ ¬ NecessaryActualRootAt tower false := by
  have facts : Local tower false ∧
      (∀ v, ActualRoot tower v (some (some v)) ∧
        ActualConcreteGround tower v (some (some v)) (some none) ∧
        ActualConcreteGround tower v (some none) none) ∧
      ¬ NecessaryActualRootAt tower false := by
    simp [Local, UniqueActualRootAt, ActualRoot, ActualConcrete, ActualConcreteGround,
      NecessaryActualRootAt, TruthCore.German.Kant.CosmologicalInference.NecessaryAt,
      tower, TruthCore.Causality.PopulationPaths.Control.exchange,
      TruthCore.Causality.PopulationPaths.Control.split, table,
      Option.exists, Bool.forall_bool, Bool.exists_bool]
  refine ⟨facts.1, ?_, facts.2.1, fun h => facts.2.2 (necessary _ _ trivial facts.1 h), facts.2.2⟩
  refine ⟨⟨none, trivial, Or.inl rfl⟩, Or.inl rfl, ⟨_, (facts.2.1 _).2.2⟩,
    ⟨_, (facts.2.1 _).2.2⟩, .intro _ ?_⟩
  rintro ⟨y, _⟩ ⟨_, _, h⟩
  rcases h with ⟨rfl, _⟩ | ⟨_, _, h⟩
  · refine .intro _ ?_
    rintro ⟨x, hx⟩ ⟨_, _, h⟩
    rcases h with ⟨_, h⟩ | ⟨b, rfl, _⟩
    · cases h
    · have eq : b = false := by
        simpa [tower, table, TruthCore.Causality.PopulationPaths.Control.exchange,
          TruthCore.Causality.PopulationPaths.Control.split] using hx.2
      subst b
      refine .intro _ ?_
      exact fun z hz => ((facts.2.1 false).1.2 z.val ⟨z.property.1, z.property.2, hz⟩).elim
  · cases h

theorem tests : Control.Tests := by
  let w := (false, false)
  have incoming (v : Bool × Bool) : ∃ y, ActualConcreteGround grid v y target :=
    ⟨supplier true v.1, trivial, rfl, rfl, trivial, trivial⟩
  have hl : Local grid w := by
    intro v _
    refine ⟨root, gridRoot v, ?_⟩
    intro x hx
    cases x with
    | root => rfl
    | supplier i b => exact (hx.2 root ⟨trivial, trivial, trivial, hx.1.2, trivial⟩).elim
    | target =>
      obtain ⟨y, hy⟩ := incoming v
      exact (hx.2 y hy).elim
  have ha : Active grid w := by
    intro a b
    let mid := (a.val.1, b.val.2)
    exact .trans _ ⟨mid, trivial⟩ _
      (.rel _ _ (gridStep a.val mid true a.val.1 rfl rfl))
      (.rel _ _ (gridStep mid b.val false b.val.2 rfl rfl))
  have eq (u v) (sub : NoNewcomer grid v u) : u = v :=
    Prod.ext (sub (supplier true u.1) ⟨trivial, rfl⟩).2
      (sub (supplier false u.2) ⟨trivial, rfl⟩).2
  have gone : ∀ y, ActualConcreteGround grid w y target → ¬ grid.ontic.ExistsAt (true, true) y := by
    rintro y ⟨_, hy, _, _, h⟩ hv
    cases y with
    | supplier i b => cases i <;> exact Bool.false_ne_true (Eq.trans hy.symm hv)
    | _ => cases h
  refine ⟨⟨hl, ha, eq, ?_, fun v => ⟨gridRoot v, incoming v⟩, gone, ?_,
    necessary _ _ trivial hl (available _ _ ha)⟩, changing, replacement⟩
  · intro linked
    refine separated (a := ⟨w, trivial⟩) (b := ⟨(true, true), trivial⟩) ?_
      (fun a b h => Subtype.ext (eq _ _ h)) (linked _ _)
    intro h
    exact Bool.false_ne_true (congrArg (fun a => a.val.1) h)
  · intro keep
    obtain ⟨y, hy, hv⟩ := keep target ⟨trivial, trivial⟩ (incoming w) (true, true) trivial trivial
    exact gone y hy hv

end TruthCore.Results.Causality.SharedOrigins
