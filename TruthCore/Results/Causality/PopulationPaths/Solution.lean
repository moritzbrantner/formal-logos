module

public import TruthCore.Causality.PopulationPaths
public import TruthCore.Results.Causality.RootPanel.Solution
public import TruthCore.Results.Causality.RootCoexistence.Solution

@[expose] public section
namespace TruthCore.Results.Causality.PopulationPaths
open TruthCore.Causality.PopulationPaths
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessarilyUnderived (ActualReflexive)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.SubtractionArgument (ConcretePresence NoNewcomer)
open TruthCore.Causality.RootCoexistence (Local Stable Together)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual (AbsenceAmalgamation)
open TruthCore.Modal (Frame)
open TruthCore.Isabelle.AFP.NotesOnGoedel.GoedelVariantHOML1 (ExistsAt)

theorem linked {W B : Type} (F : Frame W) (p : ExistsAt W B) (w : W)
    (h : AbsenceAmalgamation F p w) : Linked F p w := by
  intro u v
  obtain ⟨z, hz, sub⟩ := h u.val v.val u.property v.property
  exact .trans _ ⟨z, hz⟩ _ (.symm _ _ (.rel _ _ (fun x hx => (sub x hx).1)))
    (.rel _ _ (fun x hx => (sub x hx).2))

theorem upward {W B : Type} (m : Profile W B) (w : W)
    (h : Stable m w) : Upward m w := by
  intro u v hu hv inc x hx
  exact h u (.inr hu) x hx v hv (inc x hx.1).2

theorem reflected {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w) (hu : Upward m w) :
    TruthCore.Causality.RootReplacement.Reflected m w :=
  fun u h => hu u w h hr

/-- On each connected component the same individual is a root.
The backward step uses existence below the inclusion and uniqueness above. -/
theorem along {W B : Type} (m : Profile W B) (w : W) (hl : Local m w)
    (hu : Upward m w) (u v : {s // m.ontic.frame.access w s})
    (path : Relation.EqvGen (fun a b => NoNewcomer m b.val a.val) u v) (x : B) :
    ActualRoot m u.val x ↔ ActualRoot m v.val x := by
  induction path with
  | rel a b inc =>
    have step := hu a.val b.val a.property b.property inc
    refine ⟨step x, fun hx => ?_⟩
    obtain ⟨y, hy, _⟩ := hl a.val a.property
    obtain ⟨_, _, uniq⟩ := hl b.val b.property
    exact (show y = x from (uniq y (step y hy)).trans (uniq x hx).symm) ▸ hy
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ab bc => exact ab.trans bc

theorem bridges {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w) (hl : Local m w)
    (hp : Linked m.ontic.frame (ConcretePresence m) w) (hu : Upward m w) :
    Stable m w ∧ Together m w := by
  obtain ⟨x, hx, _⟩ := hl w hr
  apply (RootCoexistence.comparison W B m w (hl w hr) hl).1.mpr
  exact ⟨x, hx, fun v hv =>
    (along m w hl hu ⟨w, hr⟩ ⟨v, hv⟩ (hp _ _) x).mp hx⟩

theorem together {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w) (hl : Local m w)
    (hp : Linked m.ontic.frame (ConcretePresence m) w) (hu : Upward m w) :
    Together m w := by
  exact (bridges m w hr hl hp hu).2

theorem stable {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w) (hl : Local m w)
    (hp : Linked m.ontic.frame (ConcretePresence m) w) (hu : Upward m w) :
    Stable m w := by
  exact (bridges m w hr hl hp hu).1

theorem necessary {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w) (hl : Local m w)
    (hp : Linked m.ontic.frame (ConcretePresence m) w) (hu : Upward m w) :
    NecessaryActualRootAt m w := by
  obtain ⟨x, hx, _⟩ := hl w hr
  obtain ⟨hs, ht⟩ := bridges m w hr hl hp hu
  exact RootCoexistence.necessary m w ⟨x, hx⟩ hl hs ht

open Control
open TruthCore.Causality.RetainedGround.Model (table pair)
open TruthCore.Causality.RootCoexistence.Model (emptyHere)
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.SubtractionArgument (SubtractableAt)
open TruthCore.Causality.RootReplacement (Reflected)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)

/-- On either two-world population table inclusion forces equal worlds,
regardless of the grounding policy. -/
theorem separated (edge : Option Bool → Option Bool → Prop) :
    let m := Control.split edge
    ¬ Linked m.ontic.frame (ConcretePresence m) false := by
  dsimp only
  intro h
  have same : ∀ u v : {w : Bool // (Control.split edge).ontic.frame.access false w},
      Relation.EqvGen (fun a b => NoNewcomer (Control.split edge) b.val a.val) u v →
        u.val = v.val := by
    intro u v path
    induction path with
    | rel a b inc =>
      exact Option.some.inj ((inc (some a.val) ⟨trivial, Or.inr rfl⟩).2.resolve_left
        (Option.some_ne_none _))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ab bc => exact ab.trans bc
  exact Bool.false_ne_true (same ⟨false, trivial⟩ ⟨true, trivial⟩ (h _ _))

theorem pairLinked (b : Bool) (w : Option Bool) :
    Linked (pair b).ontic.frame (ConcretePresence (pair b)) w := by
  intro u v
  exact .trans _ ⟨none, trivial⟩ _ (.rel _ _ (fun _ _ => ⟨trivial, Or.inl rfl⟩))
    (.symm _ _ (.rel _ _ (fun _ _ => ⟨trivial, Or.inl rfl⟩)))

theorem tests : Control.Tests := by
  obtain ⟨_, _, ⟨_, pairSt, _, pairNo, pairNeg⟩, ⟨emptyL, emptyS, _, _, emptyNeg⟩,
    _, _⟩ := RootCoexistence.tests
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨pairLinked _ _, upward _ _ pairSt, pairNo, pairNeg⟩,
    ⟨emptyL, ?_, upward _ _ emptyS, Bool.false_ne_true, emptyNeg⟩⟩
  · have root (v : Option Bool) : ActualRoot growth v none :=
      ⟨⟨trivial, Or.inl rfl⟩, fun _ h => h.2.2.2.2.2 rfl⟩
    have hl : Local growth (some false) := by
      intro v _
      refine ⟨none, root v, fun x hx => ?_⟩
      cases x with
      | none => rfl
      | some b => exact (hx.2 none ⟨trivial, Or.inl rfl, Or.inl rfl, hx.1.2,
          rfl, Option.some_ne_none b⟩).elim
    have hs : Stable growth (some false) :=
      (RootCoexistence.comparison _ _ _ _ (hl _ trivial) hl).1.mpr
        ⟨none, root _, fun v _ => root v⟩ |>.1
    have hp : Linked growth.ontic.frame (ConcretePresence growth) (some false) := by
      intro u v
      exact .trans _ ⟨none, trivial⟩ _
        (.rel _ _ (fun _ _ => ⟨trivial, Or.inr (.inl rfl)⟩))
        (.symm _ _ (.rel _ _ (fun _ _ => ⟨trivial, Or.inr (.inl rfl)⟩)))
    have neg : ¬ SubtractableAt growth (some false) := by
      intro sub
      obtain ⟨v, _, gone, small⟩ := sub (some false) ⟨trivial, Or.inr (.inr rfl)⟩
        ⟨some true, trivial, by simp [growth, table]⟩
      rcases v with _ | (_ | _)
      · exact gone (Or.inr (.inl rfl))
      · exact gone (Or.inr (.inr rfl))
      · have absurd := (small (some true) ⟨trivial, Or.inr (.inr rfl)⟩).2
        simp [growth, table] at absurd
    exact ⟨trivial, hl, upward _ _ hs, hp, fun ha => neg (RootPanel.subtract _ _ trivial ha),
      neg, root, fun _ => ⟨trivial, Or.inl rfl, Or.inl rfl, Or.inr (.inr rfl), rfl,
        Option.some_ne_none _⟩, necessary _ _ trivial hl hp (upward _ _ hs)⟩
  · have hl : Local exchange false := by
      simp [Local, UniqueActualRootAt, ActualRoot, ActualConcrete, ActualConcreteGround,
        exchange, Control.split, table]
    have hs : Stable exchange false := by
      simp [Stable, ActualRoot, ActualConcrete, ActualConcreteGround, exchange, Control.split,
        table, Bool.forall_bool]
    refine ⟨hl, hs, upward _ _ hs, ?_, separated _, ?_, ?_⟩
    · simp [ActualRoot, ActualConcrete, ActualConcreteGround, exchange, Control.split, table]
    · simp [Together, ActualRoot, ActualConcrete, ActualConcreteGround, exchange, Control.split,
        table, Bool.forall_bool, Bool.exists_bool]
    · simp [NecessaryActualRootAt, NecessaryAt, ActualRoot, ActualConcrete, ActualConcreteGround,
        exchange, Control.split, table, Option.exists, Bool.forall_bool]
  · have hl : Local fixed false := by
      simp [Local, UniqueActualRootAt, ActualRoot, ActualConcrete, ActualConcreteGround,
        fixed, Control.split, table]
    have root (v : Bool) : ActualRoot fixed v none :=
      ⟨⟨trivial, Or.inl rfl⟩, fun _ h => h.2.2.2.2.2 rfl⟩
    obtain ⟨hs, ht⟩ := (RootCoexistence.comparison _ _ _ _ (hl _ trivial) hl).1.mpr
      ⟨none, root _, fun v _ => root v⟩
    exact ⟨hl, hs, root, separated _, ht, ⟨none, root _, fun _ _ => Or.inl rfl⟩⟩
  · simp [Local, UniqueActualRootAt, Upward, Stable, NoNewcomer, ConcretePresence,
      ActualRoot, ActualConcrete, ActualConcreteGround, change, Control.split, table,
      Option.exists, Bool.forall_bool, Bool.exists_bool]
  · refine ⟨?_, pairLinked _ _, ?_⟩
    all_goals simp [Local, UniqueActualRootAt, Upward, Reflected, NoNewcomer,
      ConcretePresence, NecessaryActualRootAt, NecessaryAt, ActualRoot, ActualConcrete,
      ActualConcreteGround, pair, table, Option.forall, Bool.forall_bool,
      Bool.exists_bool]
  · intro u v
    exact .rel _ _ (fun _ _ => ⟨trivial, v.property⟩)

end TruthCore.Results.Causality.PopulationPaths
