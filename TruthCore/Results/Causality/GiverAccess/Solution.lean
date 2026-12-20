module

public import TruthCore.Causality.GiverAccess
public import TruthCore.Results.Causality.RootPositiveIntellectWillControl.Solution
public import TruthCore.Results.Logic.CorrectionCriterion.Solution

@[expose] public section
namespace TruthCore.Results.Causality.GiverAccess
open TruthCore.Causality.GiverAccess
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.EsseCauseEfficiency (EfficiencyProfile)
open TruthCore.Causality.SelfQuestion (Recipient)
open TruthCore.Causality.ParticipatedEsseScale (GivingPreservesDeterminations)
open TruthCore.Causality.RootPerfectionIntellect (WisdomIsPure PureActRootsKnowThemselves)
open TruthCore.Causality.GiverAccess.Control
open TruthCore.Logic.CorrectionCriterion (AdmitsCriterion)

theorem roots {W B P R D C : Type}
    (m : Profile W B) (w : W) (q : EfficiencyProfile B P R)
    (Participated : B → Prop) (Total : B → B → R → Prop)
    (Pure : D → Prop) (Has : B → D → Prop) (wisdom : D) (InPotency : B → R → Prop)
    (only : B → Set B → C) (About Correct : C → B → Prop) (App Ground : B → C → Prop)
    (hRecipient : Recipient m w q Participated Total Has wisdom)
    (hPreserve : GivingPreservesDeterminations q Participated Total Pure Has)
    (hPure : WisdomIsPure Pure wisdom)
    (hAccess : Access q Participated Total Has wisdom InPotency only App Ground)
    (hFidelity : Fidelity q Total only App Ground)
    (hJoin : Integration only App Ground)
    (hReference : Reference q Total only About Correct) :
    PureActRootsKnowThemselves m w About Correct App Ground InPotency := by
  intro g hRoot hAct
  obtain ⟨x, _, _, hx, hp, he, ht, hw⟩ := hRecipient g hRoot
  have hg : g ∈ givers q Total x := ⟨⟨rfl, he⟩, ht⟩
  have hwg := hPreserve g x hx hp he ht wisdom hPure hw
  obtain ⟨S, T, hOne, hs, hT⟩ := hAccess g x hAct hwg hx hp hg
  have hBoth := hJoin g x S T hs hT
  have hAll := (hFidelity g x _ hBoth.1 hBoth.2).2
  obtain ⟨ha, hc⟩ := hReference x _ g hg hAll hOne
  exact ⟨_, ha, hc, hBoth⟩

open TruthCore.Causality.RootPositiveIntellectWillControl (model)
open TruthCore.Case.Catholicism (TransferRole)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)

private theorem source : ActualRoot model false .source ∧
    ∀ x, ActualRoot model false x → x = .source := by
  have h := (RootPositiveIntellectWillControl.checks Classical.em).2.2.1.1
  exact ⟨h.1, h.2.2.1⟩

private theorem edge : TransferRole.source ∈ givers q total .producer :=
  ⟨⟨rfl, Or.inl ⟨rfl, by decide⟩⟩, rfl, rfl, rfl⟩

private theorem background {A : Range} (hl : A left) : common A := by
  have wisdom (b : Role) : has A b () :=
    ⟨claim .producer left, ⟨rfl, hl⟩, Or.inl rfl⟩
  refine ⟨?_, ?_, trivial, ?_, ?_, ⟨rfl, hl⟩, Or.inl rfl⟩
  · intro g hg
    have := source.2 g hg
    subst g
    exact ⟨.producer, by decide, ⟨trivial, trivial⟩, trivial, rfl,
      edge.1.2, edge.2, wisdom _⟩
  · exact fun g _ _ _ _ _ _ _ _ => wisdom g
  · intro a x S h hb
    have hx : x = .producer := h.1
    subst x
    refine ⟨⟨_, edge⟩, ?_⟩
    intro b he
    have : b = .source := he.2.1
    exact this.symm ▸ hb.2
  · intro x S g hg hall hs
    have ha : about (claim x S) g := .inr ⟨hall hg, hs⟩
    exact ⟨ha, ha, hg.2.2.1, hg.2.1 ▸ hall hg⟩

private theorem combined {E : Type} (obs : Role → E) : joins (AdmitsCriterion obs) := by
  intro a x S T hs ht
  obtain ⟨s, hS⟩ := hs.1.2
  obtain ⟨t, hT⟩ := ht.1.2
  have h : app (AdmitsCriterion obs) a (claim x (S ∩ T)) :=
    ⟨hs.1.1, fun e => s e ∧ t e, fun b => and_congr (hS b) (hT b)⟩
  exact ⟨h, h, hs.2.2, ht.2.2⟩

private theorem coverage {A : Range} (hl : A left) (hr : A right) : access A := by
  intro g x _ _ _ hx _
  change x = .producer at hx
  subst x
  refine ⟨left, right, ?_, ⟨⟨rfl, hl⟩, ⟨rfl, hl⟩, Or.inl rfl⟩,
    ⟨rfl, hr⟩, ⟨rfl, hr⟩, Or.inl rfl⟩
  have eq (b : Role) (hb : left b ∧ right b) : b = .source := by
    rcases hb.1 with h | h
    · exact h
    · exact hb.2.resolve_right (by rw [h]; decide)
  exact fun b hb c hc => (eq b hb).trans (eq c hc).symm

private theorem ambiguous {E : Type} (obs : Role → E) (b : Role)
    (diff : b ≠ .source) (same : obs .source = obs b)
    {S : Set Role} (h : AdmitsCriterion obs S) (hs : TransferRole.source ∈ S) :
    ¬ S.Subsingleton := by
  have inv := (TruthCore.Results.Logic.CorrectionCriterion.characterization.1
    _ _ obs S).mp h
  exact fun hone => diff (hone ((inv _ _ same).mp hs) hs)

private theorem blind {A : Range} (h : ∀ S, A S → separate S) : ¬ knows A := by
  intro hk
  obtain ⟨⟨x,S⟩, ha, _, happ, hb⟩ := hk .source source.1 (fun _ hp => hp)
  have hx : x = .producer := happ.1
  subst x
  have one := (ha.resolve_left (by change TransferRole.source ≠ .producer; decide)).2
  rcases h S happ.2 with l | r
  · exact ambiguous left .supporter (by decide)
      (propext (iff_of_true (.inl rfl) (.inr rfl))) l hb.2 one
  · exact ambiguous right .recipient (by decide)
      (propext (iff_of_true (.inl rfl) (.inr rfl))) r hb.2 one

private theorem applyRoute {A : Range} (h : common A) (ha : access A)
    (hj : joins A) : knows A :=
  roots model false q participates total pure (has A) () potency claim about correct
    (app A) (basis A) h.1 h.2.1 h.2.2.1 ha h.2.2.2.1 hj h.2.2.2.2.1

theorem tests : Control.Tests := by
  have l : coarse left := ⟨id, fun _ => Iff.rfl⟩
  have c := background l
  have nc : ¬ knows coarse := blind (fun _ h => .inl h)
  have s := background (A := separate) (.inl l)
  have sa : access separate := coverage (.inl l) (.inr ⟨id, fun _ => Iff.rfl⟩)
  have ns : ¬ knows separate := blind (fun _ h => h)
  have jl : joint left := ⟨Prod.fst, fun _ => Iff.rfl⟩
  have j := background jl
  have ja : access joint := coverage jl ⟨Prod.snd, fun _ => Iff.rfl⟩
  exact ⟨source.1, ⟨c, combined left, fun h => nc (applyRoute c h (combined left)), nc⟩,
    ⟨s, sa, fun h => ns (applyRoute s sa h), ns⟩,
    j, ja, combined both, applyRoute j ja (combined both)⟩

end TruthCore.Results.Causality.GiverAccess
