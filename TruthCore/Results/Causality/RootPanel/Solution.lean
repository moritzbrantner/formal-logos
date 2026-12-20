module

public import TruthCore.Causality.RootPanel
public import TruthCore.Results.Causality.RootReplacement.Applications
public import TruthCore.Results.Modal.FiniteHitting.Solution

@[expose] public section
namespace TruthCore.Results.Causality.RootPanel
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.RootPanel
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessarilyUnderived (ActualReflexive)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.RootReplacement (Supplied Reflected)
open TruthCore.Causality.SubtractionArgument (ConcretePresence NoNewcomer SubtractableAt)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual
open TruthCore.Modal.FiniteHitting (Hitting component)
open TruthCore.Results.Modal.FiniteHitting (hitting_deRe oneFinite_hitting survivor)

theorem subtract {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w)
    (ha : AbsenceAmalgamation m.ontic.frame (ConcretePresence m) w) :
    SubtractableAt m w := by
  rintro x hx ⟨v, hv, gone⟩
  obtain ⟨z, hz, sub⟩ := ha w v hr hv
  exact ⟨z, hz, fun h => gone (sub x ⟨hx.1, h⟩).2.2, fun y hy => (sub y hy).1⟩

/-- All indices are successors of w. Restriction to actual roots
preserves the two inclusions because each such root is concrete. -/
theorem project {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w)
    (ha : AbsenceAmalgamation m.ontic.frame (ConcretePresence m) w) :
    AbsenceAmalgamation (component _) (present m w) ⟨w, hr⟩ := by
  intro u v _ _
  obtain ⟨z, hz, sub⟩ := ha u.val v.val u.property v.property
  refine ⟨⟨z, hz⟩, trivial, ?_⟩
  intro x hx
  obtain ⟨left, right⟩ := sub x.val ⟨x.property.1.1, hx⟩
  exact ⟨left.2, right.2⟩

theorem necessary {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w)
    (ha : AbsenceAmalgamation m.ontic.frame (ConcretePresence m) w)
    (hp : Panel m w) : NecessaryActualRootAt m w := by
  have hits : Hitting (present m w) := by
    obtain ⟨xs, hxs⟩ := hp
    refine ⟨xs, fun v => ?_⟩
    obtain ⟨z, hz, sub⟩ := ha w v.val hr v.property
    obtain ⟨x, hx, here⟩ := hxs ⟨z, hz, fun y hy => (sub y hy).1⟩
    exact ⟨x, hx, (sub x.val ⟨x.property.1.1, here⟩).2.2⟩
  obtain ⟨x, always⟩ := hitting_deRe _ _ hits (project m w hr ha)
  exact ⟨x.val, x.property, fun v hv => always ⟨v, hv⟩ trivial⟩

theorem populated {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w)
    (ha : AbsenceAmalgamation m.ontic.frame (ConcretePresence m) w)
    (hs : Supplied m w) (hb : Reflected m w) :
    DeDicto (component _) (present m w) ⟨w, hr⟩ := by
  intro v _
  obtain ⟨z, hz, sub⟩ := ha w v.val hr v.property
  have small : NoNewcomer m w z := fun y hy => (sub y hy).1
  obtain ⟨x, hx⟩ := hs z hz small
  exact ⟨⟨x, hb z hz small x hx⟩, (sub x hx.1).2.2⟩

theorem panel {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w)
    (ha : AbsenceAmalgamation m.ontic.frame (ConcretePresence m) w)
    (hs : Supplied m w) (hb : Reflected m w) (hf : Sparse m w) :
    Panel m w := by
  obtain ⟨xs, hit⟩ := oneFinite_hitting _ _ (populated m w hr ha hs hb) (project m w hr ha) hf
  exact ⟨xs, fun v => hit ⟨v.val, v.property.1⟩⟩

theorem comparison : Comparison := by
  intro W B m w hr ha
  refine ⟨⟨necessary m w hr ha, ?_⟩, ?_⟩
  · rintro ⟨x, hx, always⟩
    exact ⟨[⟨x, hx⟩], fun v => ⟨⟨x, hx⟩, .head _, always v.val v.property.1⟩⟩
  · intro hs hb no
    apply survivor _ _ (populated m w hr ha hs hb) (project m w hr ha)
    rintro ⟨x, always⟩
    exact no ⟨x.val, x.property, fun v hv => always ⟨v, hv⟩ trivial⟩

open TruthCore.Causality.RootPanel.Control
open TruthCore.Causality.RetainedGround.Model (pair)

theorem tests : Control.Tests := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨pop, _, merge, no, _⟩ := tail_control
    have ha : AbsenceAmalgamation tails.ontic.frame (ConcretePresence tails) 0 := by
      intro u v hu hv
      obtain ⟨z, hz, sub⟩ := merge u v hu hv
      exact ⟨z, hz, fun x h => ⟨⟨trivial, (sub x h.2).1⟩, ⟨trivial, (sub x h.2).2⟩⟩⟩
    have hs : Supplied tails 0 := by
      intro v hv _
      obtain ⟨x, hx⟩ := pop v hv
      exact ⟨x, ⟨trivial, hx⟩, fun _ h => h.2.2.2.2⟩
    have hb : Reflected tails 0 :=
      fun _ _ small y hy => ⟨small y hy.1, fun _ h => h.2.2.2.2⟩
    have hn : ¬ NecessaryActualRootAt tails 0 := fun ⟨x, _, h⟩ => no ⟨x, h⟩
    have cost := comparison tails 0 trivial ha
    exact ⟨trivial, ha, hs, hb, subtract _ _ trivial ha, hn,
      fun h => hn (cost.1.mp h), cost.2 hs hb hn⟩
  · obtain ⟨hs, hb, sub, _, no⟩ := RootReplacement.omissions.1
    have root (x : Bool) : ActualRoot (pair false) none x :=
      ⟨⟨trivial, .inl rfl⟩, fun _ h => Bool.false_ne_true h.2.2.2.2.1⟩
    have hp : Panel (pair false) none := by
      refine ⟨[⟨false, root false⟩, ⟨true, root true⟩], fun v => ?_⟩
      obtain ⟨x, hx⟩ := hs v.val v.property.1 v.property.2
      cases x
      · exact ⟨⟨false, root false⟩, .head _, hx.1.2⟩
      · exact ⟨⟨true, root true⟩, .tail _ (.head _), hx.1.2⟩
    exact ⟨trivial, hs, hb, sub, hp, fun ha => no (necessary _ _ trivial ha hp), no⟩
  · have forced (v : Bool) (hv : remote.ontic.frame.access false v)
        (small : NoNewcomer remote false v) : False :=
      Bool.false_ne_true (small true ⟨trivial, hv⟩).2
    refine ⟨?_, Bool.false_ne_true, ⟨[], fun v => (forced _ v.property.1 v.property.2).elim⟩,
      ?_, ?_⟩
    · rintro u v (hu : u = true) (hv : v = true)
      subst u v
      exact ⟨true, rfl, fun _ hx => ⟨hx, hx⟩⟩
    · intro sub
      obtain ⟨v, hv, _, small⟩ := sub false ⟨trivial, rfl⟩ ⟨true, rfl, (Ne.symm Bool.false_ne_true)⟩
      exact forced v hv small
    · rintro ⟨x, hx, all⟩
      exact Bool.false_ne_true ((show false = x from hx.1.2).trans (all true rfl).symm)
  · have zero (v : Bool) : family.ontic.ExistsAt v (.inl 0) := .inr (.inl rfl)
    have root (v : Bool) (n : Nat) (he : family.ontic.ExistsAt v (.inl n)) :
        ActualRoot family v (.inl n) := by
      refine ⟨⟨trivial, he⟩, ?_⟩
      intro y h
      obtain ⟨_, eq⟩ := h.2.2.2.2.2
      cases eq
    have edge (v : Bool) (n : Nat) : family.grounds v (.inl 0) (.inr n) :=
      ⟨zero v, .inr (.inr ⟨n, rfl⟩), rfl, n, rfl⟩
    have never (v : Bool) (n : Nat) (h : ActualRoot family v (.inr n)) : False :=
      h.2 (.inl 0) ⟨trivial, zero v, edge v n⟩
    have roots (n : Nat) := root false n (.inl rfl)
    have ha : AbsenceAmalgamation family.ontic.frame (ConcretePresence family) false := by
      have sub (v : Bool) : NoNewcomer family v true := by
        intro x hx
        exact ⟨trivial, .inr (hx.2.resolve_left (Ne.symm Bool.false_ne_true))⟩
      exact fun u v _ _ => ⟨true, trivial, fun _ hx => ⟨sub u _ hx, sub v _ hx⟩⟩
    have hs : Supplied family false := fun v _ _ => ⟨_, root v 0 (zero v)⟩
    have hb : Reflected family false := by
      rintro v _ _ (n|n) h
      · exact roots n
      · exact (never v n h).elim
    have hf : Sparse family false := by
      refine ⟨⟨true, trivial⟩, (Set.finite_singleton ⟨.inl 0, roots 0⟩).subset ?_⟩
      rintro ⟨x, hx⟩ (he : family.ontic.ExistsAt true x)
      rcases he with h | h | ⟨n, rfl⟩
      · exact ((Ne.symm Bool.false_ne_true) h).elim
      · exact Subtype.ext h
      · exact (never false n hx).elim
    have hp := panel family false trivial ha hs hb hf
    refine ⟨trivial, ha, hs, hb, hf, hp, necessary family false trivial ha hp, roots, edge, ?_⟩
    rintro ⟨x, _, unique⟩
    have eq := (unique _ (roots 0)).trans (unique _ (roots 1)).symm
    cases eq

end TruthCore.Results.Causality.RootPanel
