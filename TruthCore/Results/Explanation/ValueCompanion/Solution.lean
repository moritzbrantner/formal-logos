module

public import TruthCore.Explanation.ValueCompanion
public import TruthCore.Results.Explanation.JointExistence.Solution
public import TruthCore.Results.Explanation.ValueIndependence.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.ValueCompanion

open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.AbstractValueFoundation.Control (rootCauses)
open TruthCore.Explanation.ExistentialInheritance (ActualResources RulesPreserveTruth)
open TruthCore.Explanation.ExplanatoryClosure (FullSupply)
open TruthCore.Explanation.JointExistence
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ValueCompanion
open TruthCore.Explanation.ValueIndependence.Control
open TruthCore.Explanation.ValueSelection.Inputs.Pair (Datum)
open TruthCore.Results.Explanation.ExplanatoryClosure (full_joint)
open TruthCore.Results.Explanation.JointExistence (missingInput ofContributors)

private theorem source (e f : Bool) : SourceStops (arena e f) false frame.concrete base := by
  intro x hx
  change Fact.ex x = .ex true ∨ Fact.ex x = .law at hx
  rcases hx with (h | h) <;> cases h
  rintro ⟨y, hp, _⟩
  have last : ∀ s, (arena e f).explains false s (.ex true) → s = .law := by
    intro s h
    simp [arena, arenaOn] at h
    exact h.1
  cases hp with
  | single h => cases last _ h
  | tail h k =>
    obtain rfl := last _ k
    cases h with
    | single hr | tail _ hr => simp [arena, arenaOn] at hr

private theorem absent : ¬ holds true (.ex false) := by
  intro h
  cases h <;> contradiction

theorem original : Original := by
  obtain ⟨law, -, -, -, -, -, -, fav, -, -, -, -, -, -, checks⟩ :=
    ValueIndependence.valueIndependenceControls
  have same (w : Bool) : holds w .act ↔ holds w (.ex false) := by
    cases w
    · exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
    · exact ⟨fun h => (by cases h), fun h => (absent h).elim⟩
  refine ⟨same, ?_⟩
  intro e f A
  obtain ⟨coh, sound, -, someE, nec, prod, -⟩ := checks e f
  have anc := ExistenceAncestry.ofProducers frame holds Fact.ex A.explains rootCauses () false
    sound nec prod (fun _ _ _ => trivial)
  have hc : Contingent A false (.ex false) := ⟨Or.inr rfl, true, trivial, absent⟩
  have actual : ActualResources A false row := by
    refine fun _ _ => ⟨hc.1, ?_⟩
    rintro s (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact law
    · rfl
  have rules : RulesPreserveTruth A false row :=
    fun _ _ v _ h => (same v).mp (h .act (Or.inr (Or.inr rfl)))
  have mapped : EligibleContributor A false frame.concrete row := by
    intro g _ x h
    change Fact.ex false = Fact.ex x at h
    cases h
    exact ⟨true, rfl,
      .tail (.single (b := Fact.act) (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩))
        (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩), Or.inl trivial⟩
  have contrib : ContributorsAt A false row base := by
    refine fun _ => ⟨false, hc, fun y _ => Or.inr rfl, ?_⟩
    exact Supply.joint (h := row) (intrinsic := base) () trivial fun s h =>
      .intrinsic _ (Or.inl h)
  have det := ofContributors A false frame.concrete row base contrib mapped (source e f)
  have root := ContributionDescent.actualRoot frame holds Fact.ex A.explains false
    coh det anc someE (by
      rintro x _ h ⟨y, _, _, _, _, rfl⟩
      exact (absent (h true trivial)).elim)
  have need (G : Type) (h : Groups Fact G) (stop : Fact → Prop)
      (ha : ActualResources A false h) (hr : RulesPreserveTruth A false h)
      (hi : SourceStops A false frame.concrete stop) (hs : FullSupply h stop (.ex false)) :
      stop .act := by
    obtain ⟨s, ht, -, hn, he, -⟩ :=
      missingInput _ _ _ _ frame holds .ex A.explains false h stop ha hr hi anc
        (.ex false) hc.1 hs true trivial absent
    cases s with
    | ex b => exact (he ⟨b, rfl⟩).elim
    | law => exact (hn law).elim
    | favouring => exact (hn fav).elim
    | act => exact ht
  refine ⟨actual, rules, mapped, source e f, contrib, det, root, ?_, need, ?_⟩
  · intro hj
    obtain ⟨x, ⟨-, v, -, hn⟩, -, hs⟩ := hj someE
    cases x
    · rcases need _ row base actual rules (source e f) hs with h | h <;> cases h
    · exact hn (Or.inl rfl)
  · refine full_joint (h := row) (Stop := fun s => base s ∨ s = .act) () trivial ?_
    rintro s (h | h | h)
    · exact .intrinsic _ (Or.inl (Or.inl h))
    · exact .intrinsic _ (Or.inl (Or.inr h))
    · exact .intrinsic _ (Or.inr h)

private theorem before (coded : Bool) :
    TruthCore.Explanation.LocalDescent.Earlier (refined coded) here true false := by
  have first : (refined coded).explains here (.inl (.ex true)) (.inl .act) := by
    cases coded <;> exact Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have last : (refined coded).explains here (.inl .act) (.inl (.ex false)) := by
    cases coded <;> exact Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  exact .tail (.single first) last

private theorem stops (coded : Bool) (mask : Datum) :
    SourceStops (refined coded) here frame.concrete (allowed mask) := by
  intro x hx
  change Fact.ex x = .ex true ∨ Fact.ex x = .law at hx
  rcases hx with (h | h) <;> cases h
  rintro ⟨y, hp, _⟩
  have last : ∃ s, (refined coded).explains here s (.inl (.ex true)) := by
    cases hp with
    | single hr | tail _ hr => exact ⟨_, hr⟩
  obtain ⟨s, hs⟩ := last
  cases s <;> simp [refined, arenaOn, arena] at hs

private theorem lower (coded : Bool) (mask : Datum) (G : Type) (h : Groups Token G)
    (ha : ActualResources (refined coded) here h) (hr : RulesPreserveTruth (refined coded) here h)
    (hs : FullSupply h (allowed mask) (.inl (.ex false))) :
    mask.2 = true ∧ (coded = true → mask.1 = true) := by
  let A := refined coded
  have anc : TruthCore.Explanation.ExistenceAncestry.ContingentExistenceHasAncestor
      (profile coded) (atInput coded) A.exist A.explains here := by
    rintro x ⟨-, d, -, hn⟩
    cases x
    · exact ⟨true, before coded, Or.inl trivial⟩
    · exact (hn (Or.inl rfl)).elim
  have fails (d : Datum) (hd : world coded d = true) :
      ∃ s, allowed mask s ∧ ¬ atInput coded d s := by
    have hn : ¬ atInput coded d (.inl (.ex false)) := by
      change ¬ holds (world coded d) (.ex false)
      rw [hd]
      exact absent
    have ht : atInput coded here (.inl (.ex false)) := by
      cases coded <;> exact Or.inr rfl
    obtain ⟨s, ht, -, hn, -⟩ := missingInput _ _ _ _ (profile coded) (atInput coded) A.exist
      A.explains here h (allowed mask) ha hr (stops coded mask) anc _ ht hs d trivial hn
    exact ⟨s, ht, hn⟩
  have report (d : Datum) (hd : world coded d = true) :
      (mask.1 = true ∧ d.1 ≠ false) ∨ (mask.2 = true ∧ d.2 ≠ false) := by
    obtain ⟨s, ht, hn⟩ := fails d hd
    rcases s with s | (_ | _)
    · change base s at ht
      rcases ht with rfl | rfl
      · exact (hn (Or.inl rfl)).elim
      · exact (hn ValueIndependence.valueIndependenceControls.1).elim
    · exact Or.inl ⟨ht, hn⟩
    · exact Or.inr ⟨ht, hn⟩
  constructor
  · rcases report (false,true) (by cases coded <;> rfl) with ⟨_, h⟩ | ⟨h, _⟩
    · exact (h rfl).elim
    · exact h
  · rintro rfl
    rcases report (true,false) rfl with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · exact (h rfl).elim

private theorem member (coded retain : Bool) (s : Token) :
    s ∈ (reports coded retain).members () ↔
      (retain = true ∧ (s = .inl (.ex true) ∨ s = .inl .law)) ∨
      s = .inr true ∨ (coded = true ∧ s = .inr false) := by
  cases retain <;> simp [reports, Groups.members]
  tauto

theorem refinedInputs : RefinedInputs := by
  intro coded A
  refine ⟨?_, fun _ _ => Iff.rfl, ?_, ?_⟩
  · rintro ⟨a,b⟩ x
    cases coded <;> cases a <;> cases b <;> exact Iff.rfl
  · exact ⟨by cases coded <;> exact Or.inr rfl, (false,true), trivial,
      by cases coded <;> exact absent⟩
  intro mask
  refine ⟨stops coded mask, lower coded mask, ?_⟩
  intro retain h
  have actual : ActualResources A here h := by
    rintro ⟨⟩ _
    refine ⟨by cases coded <;> exact Or.inr rfl, ?_⟩
    intro s hs
    rcases (member coded retain s).mp hs with ⟨_, rfl | rfl⟩ | rfl | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact ValueIndependence.valueIndependenceControls.1
    · rfl
    · rfl
  have rules : RulesPreserveTruth A here h := by
    rintro ⟨⟩ _ ⟨a,b⟩ _ hall
    have hb : b = false := hall (.inr true) ((member coded retain _).mpr (Or.inr (Or.inl rfl)))
    subst b
    cases coded
    · exact Or.inr rfl
    · have ha : a = false := hall (.inr false)
        ((member true retain _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      subst a
      exact Or.inr rfl
  refine ⟨actual, rules, ?_, lower coded mask _ h actual rules, ?_⟩
  · constructor
    · intro he
      obtain ⟨y, hy, _⟩ := he () trivial false rfl
      cases retain
      · cases hy
      · rfl
    · rintro rfl _ _ x hx
      change (Sum.inl (.ex false) : Token) = .inl (.ex x) at hx
      cases hx
      exact ⟨true, rfl, before coded, Or.inl trivial⟩
  · rintro ⟨sig, code⟩
    refine full_joint (h := h) (Stop := allowed mask) () trivial ?_
    intro s hs
    apply Supply.intrinsic
    rcases (member coded retain s).mp hs with ⟨_, rfl | rfl⟩ | rfl | ⟨hc, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact sig
    · exact code hc

end TruthCore.Results.Explanation.ValueCompanion
