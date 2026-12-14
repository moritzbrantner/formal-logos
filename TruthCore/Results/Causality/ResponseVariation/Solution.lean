module

public import TruthCore.Causality.ResponseVariation
public import TruthCore.Results.Logic.BearerEvidence.Solution
public import TruthCore.Results.Causality.EpisodeGround.Solution
public import TruthCore.Results.Causality.ContingentBeingNodeReconciled.Solution

@[expose] public section
namespace TruthCore.Results.Causality.ResponseVariation
open TruthCore.Causality.ResponseVariation
open TruthCore.Causality.EpisodeGround
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.ContingentBeingNode
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.BearerEvidence (Detected Local)

theorem causeOrBackground {V B T R E : Type} (G : GradesFrame V B T R)
    (index : B → R → E) (q : Trials B R) (extra : B → R → Set B)
    (em : ExcludedMiddle) (closed : WithBackground G q extra)
    (needs : RequiresToken G index q) (loss : TokenLoss G index q) :
    ∀ c x r t, x ≠ c → G.InAct x r → r ≠ G.esse → Token G index c x r t →
      G.CausesIn c t G.esse → G.CausesIn c x r ∨ c ∈ extra x r := by
  intro c x r t ne hx nr ht hc
  obtain ⟨yes, dep⟩ := closed x r hx nr
  obtain ⟨_, k, off, keep, no⟩ := loss c x r t ne hx nr ht hc
  have hit : Detected (fun _ => q x r) c :=
    ⟨yes, k, off, keep, fun hr => no (needs c x r t ne hx nr ht k hr)⟩
  -- Apply the existing mask lemma to a set encoded as a one-point
  -- inventory. No existence claim in the metaphysical profile is used.
  let inventory : Profile Unit B :=
    ⟨⟨⟨fun _ _ => False⟩, fun _ y => G.CausesIn y x r ∨ y ∈ extra x r,
      fun _ _ _ => False⟩, fun _ => True, fun _ _ _ => False⟩
  exact TruthCore.Results.Logic.BearerEvidence.present
    (m := inventory) (w := ()) (report := fun _ => q x r) em (fun _ => dep) c hit

theorem credit {V B T R E : Type} (G : GradesFrame V B T R)
    (index : B → R → E) (q : Trials B R)
    (em : ExcludedMiddle) (closed : ProducersFix G q)
    (needs : RequiresToken G index q) (loss : TokenLoss G index q) :
    GeneralCredit G index := by
  have fix : WithBackground G q (fun _ _ => ∅) := by
    intro x r hx nr
    obtain ⟨yes, dep⟩ := closed x r hx nr
    exact ⟨yes, dep.mono (fun _ h => Or.inl h)⟩
  intro c x r t ne hx nr ht hc
  exact (causeOrBackground G index q _ em fix needs loss c x r t ne hx nr ht hc).elim
    id (fun e => e.elim)

theorem notCollapsed {W B : Type} (m : Profile W B) (w : W) (x : B)
    (response : W → Prop) (variation : Varies m w x response) :
    RouteNotCollapsedAt m.ontic w := by
  obtain ⟨_, yes, v, access, _, no⟩ := variation
  exact fun collapse => no (collapse response trivial yes v access)

theorem contingent {W B : Type} (m : Profile W B) (w : W) (x t : B)
    (response : W → Prop) (variation : Varies m w x response)
    (token : ActualConcrete m w t) (fixed : ContentFixed m w t response) :
    SomeActualContingentAt m w := by
  obtain ⟨_, _, v, access, _, no⟩ := variation
  exact ⟨t, token.1, token.2, v, access, fun hv => no (fixed v access hv)⟩

open TruthCore.Causality.EpisodeGround.Control
open TruthCore.Causality.EpisodeGround.Control.Item
open TruthCore.Causality.ResponseVariation.Control

private theorem target {x : Item} {r : Bool} (hx : active x r) (ne : r ≠ false) :
    x = subject ∧ r = true := by
  cases r
  · exact (ne rfl).elim
  · exact ⟨hx.resolve_left ne, rfl⟩

private theorem needs (a b : Bool) :
    RequiresToken (frame true a true) effect (trials b) := by
  intro c x r t _ hx hr ht k h
  obtain ⟨rfl, rfl⟩ := target hx hr
  obtain rfl : t = episode := ht.2.2.2
  exact Or.inr ⟨h.2.1, fun _ => h.2.2⟩

private theorem loss (a : Bool) : TokenLoss (frame true a true) effect (trials true) := by
  intro c x r t ne hx hr ht hc
  obtain ⟨rfl, rfl⟩ := target hx hr
  obtain rfl : t = episode := ht.2.2.2
  refine ⟨Or.inr ⟨rfl, fun _ => rfl⟩, fun y => if y = c then false else true,
    ite_eq_left rfl, fun y hy => ite_eq_right hy, ?_⟩
  rintro (hn | ⟨hp, hd⟩)
  · exact hn rfl
  rcases (show supplies c episode from hc) with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩
  · contradiction
  · exact ne rfl
  · have := hd rfl
    contradiction

private theorem notLoss : ¬ TokenLoss (frame true true true) effect (trials false) := by
  intro h
  obtain ⟨_, k, _, keep, fail⟩ := h stimulus subject true episode (by decide)
    (Or.inr rfl) (by decide) ⟨by decide, by decide, Or.inl rfl, rfl⟩
    (Or.inr ⟨Or.inr rfl, rfl⟩)
  exact fail (Or.inr ⟨keep source (by decide), fun e => by cases e⟩)

private theorem fixes (b : Bool) : ProducersFix (frame true true true) (trials b) := by
  intro x r hx hr
  obtain ⟨rfl, rfl⟩ := target hx hr
  refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
  intro k j eq
  have hp := eq source ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hd := eq stimulus ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  simp only [trials, ite_true, hp, hd]

private theorem enabling :
    WithBackground (frame true false true) (trials true) additions := by
  intro x r hx hr
  obtain ⟨rfl, rfl⟩ := target hx hr
  refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
  intro k j eq
  have hp := eq source (Or.inr ⟨rfl, rfl, rfl⟩)
  have hd := eq stimulus (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
  simp only [trials, ite_true, hp, hd]

private theorem looseHere (v : Bool) (x : Item) : (roster false).ontic.ExistsAt v x :=
  Or.inr ⟨rfl, fun e => by cases e⟩

private theorem varied (b : Bool) : Varies (roster b) true subject responds :=
  ⟨⟨Or.inl rfl, Or.inl (by decide)⟩, ⟨rfl, rfl, rfl⟩, false, trivial,
    Or.inl (by decide), fun h => Bool.false_ne_true h.2.2⟩

private theorem actual (b : Bool) : ActualConcrete (roster b) true episode :=
  ⟨Or.inl rfl, Or.inr ⟨rfl, fun _ => rfl⟩⟩

private theorem necessaryAct : NecessaryActStrictlyYieldsAllAt (roster false) true := by
  let p : TruthCore.Modal.SelectedEffectBridge.OutputProfile Bool Item Unit :=
    ⟨(roster false).ontic, source, fun _ _ => True, fun _ _ x => x ≠ source⟩
  exact ⟨Unit, p, (), rfl, fun _ _ => trivial, fun x _ _ v _ _ => looseHere v x⟩

theorem comparison : Control.Cases := by
  have fixed : ContentFixed (roster true) true episode responds := by
    rintro v _ (h | ⟨p, d⟩)
    · exact (h rfl).elim
    · exact ⟨rfl, p, d rfl⟩
  have node := contingent _ _ _ _ _ (varied true) (actual true) fixed
  obtain ⟨em, common, _, _, _, _, facts, _⟩ := EpisodeGround.tests
  have covered := ((common true).2 true true).2.2.2.2.2.2.2.1
  have success := credit _ _ _ em (fixes true) (needs true true) (loss true)
  have fail := (facts true).2.2.2.1
  have rejected : ¬ GeneralCredit (frame true false true) effect :=
    fun h => (facts true).2.2.2.2 (fun c _ => h c)
  refine ⟨fun b => ⟨fixes b, needs true b, varied b, actual b,
    notCollapsed _ _ _ _ (varied b)⟩, loss true, notLoss, fixed, node,
    ContingentBeingNodeReconciled.noNecessaryActYieldsAll _ _ node, ?_,
    fun x _ _ v _ => looseHere v x, necessaryAct, needs false true, loss false,
    fun h => rejected (credit _ _ _ em h (needs false true) (loss false)), enabling,
    ?_, rejected, fail, success, EpisodeGround.transfer _ _ em covered success⟩
  · exact fun h => Bool.false_ne_true (h false trivial (looseHere _ _)).2.2
  · intro extra h
    have forced := causeOrBackground _ _ _ _ em h (needs false true) (loss false)
      source subject true episode (by decide) (Or.inr rfl) (by decide)
      ⟨by decide, by decide, Or.inl rfl, rfl⟩ (Or.inl ⟨rfl, by decide⟩)
    exact forced.resolve_left (by
      rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> cases h)

end TruthCore.Results.Causality.ResponseVariation
