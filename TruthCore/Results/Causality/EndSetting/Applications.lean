module

public import TruthCore.Results.Causality.EndSetting.Solution
public import TruthCore.Results.Causality.GiverAccess.Applications

/-! Scope tests of the end-setting argument for #143. -/

@[expose] public section
namespace TruthCore.Results.Causality.EndSetting
open TruthCore.Causality.EndSetting
open TruthCore.Causality.GiverAccess (givers Fidelity Integration Reference)
open TruthCore.Causality.EsseCauseEfficiency (EfficiencyProfile)

/-- Direction and conflicts already rule out two efficient total givers
to any actual participant, even without the cognitive premises. -/
theorem uniqueBeforeUptake {B P R : Type}
    (q : EfficiencyProfile B P R) (Participated : B → Prop)
    (Total : B → B → R → Prop) (trial : B → Set B → Prop)
    (choose : B → B → Set B → Prop)
    (hDir : Direction q Participated Total trial choose)
    (hDiff : Conflicts q Participated Total trial)
    (x : B) (hx : q.InAct x q.esse) (hp : Participated x) :
    (givers q Total x).Subsingleton := by
  intro b hb g hg
  obtain ⟨S, T, hs, ht, ident⟩ := hDiff x hx hp g hg
  have same (U : Set B) (hu : trial x U) : b ∈ U ↔ g ∈ U :=
    (hDir x hx hp b hb x U hu).trans (hDir x hx hp g hg x U hu).symm
  exact ident b (same S hs) (same T ht)

open TruthCore.Causality.EndSetting.Control
open TruthCore.Causality.GiverAccess.Control
open TruthCore.Causality.RootPositiveIntellectWillControl (model)
open TruthCore.Causality.RootPerfectionIntellect (PureActRootsKnowThemselves WisdomIsPure)
open TruthCore.Causality.SelfQuestion (Recipient)
open TruthCore.Causality.ParticipatedEsseScale (GivingPreservesDeterminations)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Case.Catholicism (TransferRole)

open TruthCore.Logic.CorrectionCriterion (AdmitsCriterion)

/-- Keep the effect fixed for each executor, even in the distinguishing
trial. The verdict distinguishes the source as setter even when the
effects alone cannot. Success in realizing each objective stays open. -/
theorem fixedEffects (delivery : Role → Prop) :
    let log := record two (fun d _ => delivery d)
    let disagree : {S : Set Role // two S} := ⟨right, .inr rfl⟩
    (∀ s d S, (log s d S).2 = delivery d) ∧
    (∀ d, (log .source d disagree).1 ∧ ¬ (log .supporter d disagree).1) ∧
    ¬ AdmitsCriterion (fun s d S => (log s d S).2) (· = .source) ∧
    AdmitsCriterion log (· = .source) := by
  intro log disagree
  refine ⟨fun _ _ _ => rfl, ?_, ?_, (tests.2.2.2.2.1 _).2.2⟩
  · intro d
    change right .source ∧ ¬ right .supporter
    simp [right]
  · intro h
    have same : (fun d S => (log .source d S).2) = (fun d S => (log .supporter d S).2) := rfl
    have bad : TransferRole.supporter = .source :=
      ((Logic.CorrectionCriterion.characterization.1 _ _ _ _).mp h _ _ same).mp rfl
    cases bad

/-- A logic test of the primitive basis slot. Add a mistaken restriction
to supporter for the same subject and recipient, and allow all its
intersections. Only the source gets the extra entries. This extension
is unavailable if a cognitive basis is taken to be factive. -/
def extended (a : Role) (c : Content) :=
  basis joint a c ∨ (a = .source ∧ c.1 = .producer ∧ c.2 ⊆ {TransferRole.supporter})

private theorem integrates : Integration claim (app joint) extended := by
  intro a x S T hs ht
  obtain ⟨s, hS⟩ := hs.1.2
  obtain ⟨t, hT⟩ := ht.1.2
  have ha : app joint a (claim x (S ∩ T)) :=
    ⟨hs.1.1, fun e => s e ∧ t e, fun b => and_congr (hS b) (hT b)⟩
  refine ⟨ha, ?_⟩
  rcases hs.2 with l | l
  · rcases ht.2 with r | r
    · exact .inl ⟨ha, l.2, r.2⟩
    · exact .inr ⟨r.1, r.2.1, fun _ h => r.2.2 h.2⟩
  · exact .inr ⟨l.1, l.2.1, fun _ h => l.2.2 h.1⟩

/-- All eight inputs and the same pure-act root, with an explicit false
restriction. Such a restriction does not enter the proof. -/
theorem outsidePair :
    ActualRoot model false .source ∧
    Recipient model false q participates total (has joint) () ∧
    GivingPreservesDeterminations q participates total pure (has joint) ∧
    WisdomIsPure pure () ∧ directs .source two ∧ conflicts two ∧
    Uptake q participates total (has joint) () potency (fun _ => two)
      (policy .source) claim (app joint) extended ∧
    Integration claim (app joint) extended ∧ Reference q total claim about correct ∧
    (app joint .source (claim .producer {.supporter}) ∧
      extended .source (claim .producer {.supporter}) ∧
      ¬ givers q total .producer ⊆ {TransferRole.supporter}) ∧
    ¬ Fidelity q total claim (app joint) extended ∧
    PureActRootsKnowThemselves model false about correct (app joint) extended potency := by
  have base := GiverAccess.tests.2.2.2.1
  have hd := tests.2.1.2.2.2.1
  have hc := tests.2.1.1
  have hu : Uptake q participates total (has joint) () potency (fun _ => two)
      (policy .source) claim (app joint) extended := by
    intro g x act wise hx hp hg
    obtain ⟨d, h⟩ := tests.2.2.2.1.1 g x act wise hx hp hg
    exact ⟨d, fun S hs ok => ⟨(h S hs ok).1, .inl (h S hs ok).2⟩⟩
  have ref := base.2.2.2.2.1
  have ha : app joint .source (claim .producer {.supporter}) := by
    refine ⟨rfl, fun e => e.1 ∧ ¬ e.2, ?_⟩
    intro b
    change left b ∧ ¬ right b ↔ b = .supporter
    cases b <;> simp [left, right]
  have he : extended .source (claim .producer {.supporter}) :=
    .inr ⟨rfl, rfl, Set.Subset.rfl⟩
  have bad : ¬ givers q total .producer ⊆ {TransferRole.supporter} := by
    have hg : .source ∈ givers q total .producer :=
      ⟨⟨rfl, Or.inl ⟨rfl, by decide⟩⟩, rfl, rfl, rfl⟩
    exact fun h => (by decide : TransferRole.source ≠ .supporter) (h hg)
  exact ⟨GiverAccess.tests.1, base.1, base.2.1, base.2.2.1, hd, hc, hu, integrates,
    ref, ⟨ha, he, bad⟩, fun h => bad (h _ _ _ ha he).2,
    rootsByDirection model false q participates total pure (has joint) () potency
      (fun _ => two) (policy .source) claim about correct (app joint) extended
      base.1 base.2.1 base.2.2.1 hd hc hu integrates ref⟩

end TruthCore.Results.Causality.EndSetting
