module

public import TruthCore.Explanation.JointExistence
public import TruthCore.Results.Explanation.ContributionDescent.Solution
public import TruthCore.Results.Explanation.ExplanatoryClosure.Solution
public import TruthCore.Results.Explanation.LocalDescent.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.JointExistence

open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Explanation.ContributionDescent
open TruthCore.Explanation.JointExistence
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ExplanatoryClosure (Closed FullSupply)
open TruthCore.Explanation.ExistentialInheritance (ActualResources RulesPreserveTruth)
open TruthCore.Results.Causality.DerivativeJointPower (source_path_of_contributor_edges)
open TruthCore.Results.Explanation.ExplanatoryClosure (full_joint full_supply)

theorem ofJoint {W B F G : Type} (A : Arena W B F) (w : W) (h : Groups F G) (stop : F → Prop)
    (hj : JointAt A w h stop) : ContributorsAt A w h stop := by
  intro hn
  obtain ⟨z, hz, ht, hd⟩ := hj hn
  exact ⟨z, hz, ht, full_supply h stop (A.exist z) hd⟩

private theorem project {W B F G : Type} (A : Arena W B F) (w : W) (c : B → Prop)
    (h : Groups F G) (stop : F → Prop) (f : F) (hs : Supply h stop f) :
    ∀ x, f = A.exist x → Supply (projected A w c h) (fun y => stop (A.exist y)) x := by
  induction hs with
  | intrinsic f hi =>
    rintro x rfl
    exact .intrinsic _ hi
  | joint g hg _ ih =>
    intro x he
    exact .joint (g, x) ⟨hg, he⟩ fun y hy => ih _ hy.1 y rfl

theorem ofContributors {W B F G : Type} (A : Arena W B F) (w : W) (c : B → Prop)
    (h : Groups F G) (stop : F → Prop)
    (hs : ContributorsAt A w h stop) (he : EligibleContributor A w c h)
    (hi : SourceStops A w c stop) : DeterminationAt A w c := by
  intro hn
  obtain ⟨z, hz, ht, hd⟩ := hs hn
  have hp := project A w c h stop _ hd z rfl
  obtain ⟨x, path, input⟩ := source_path_of_contributor_edges (projected A w c h)
    (fun y => stop (A.exist y)) (R := (graph A w c).edge)
    (fun _ _ _ hy => hy.2) (fun p hg => he p.1 hg.1 p.2 hg.2) z hp
  exact ⟨z, hz, ht, (ContributionDescent.forced_iff_path _ _ _).mpr ⟨x, path, hi x input⟩⟩

theorem missingInput : MissingInput := by
  intro W B F G m holds exist explains w h stop A ha hr hi he f hf hs v hv hn
  induction hs with
  | intrinsic s hs =>
    refine ⟨s, hs, hf, hn, ?_, .refl⟩
    rintro ⟨x, rfl⟩
    exact hi x hs (he x ⟨hf, v, hv, hn⟩)
  | joint g hg _ ih =>
    have fail : ∃ r ∈ h.members g, ¬ holds v r := by
      by_contra hnone
      exact hn (hr g hg v hv fun r hmem => Classical.byContradiction fun nr =>
        hnone ⟨r, hmem, nr⟩)
    obtain ⟨r, hmem, nr⟩ := fail
    obtain ⟨s, hs, hw, nv, hne, path⟩ := ih r hmem ((ha g hg).2 r hmem) nr
    exact ⟨s, hs, hw, nv, hne, path.tail ⟨⟨g, hg, rfl, hmem⟩, nr⟩⟩

open TruthCore.Explanation.LocalDescent.Example
open TruthCore.Explanation.JointExistence.Model

private theorem allHere (f : Nat ⊕ Nat) : holds false f := by
  cases f
  · exact Or.inl rfl
  · exact rfl

private theorem rules : RulesPreserveTruth arena false records := by
  intro g _ v _ h
  cases g with
  | first => exact Or.inr (by decide)
  | second => exact Or.inl (h (.inr 0) (Or.inr ⟨rfl, rfl⟩))
  | next n => exact h (.inr (n+1)) (Or.inl rfl)

private theorem mapped : EligibleContributor arena false mixed.concrete records := by
  intro g _ x he
  change records.effect g = Sum.inl x at he
  cases g with
  | first =>
    cases he
    exact ⟨0, rfl, .single ⟨rfl, Or.inl ⟨by decide, rfl⟩⟩, Or.inl trivial⟩
  | second =>
    cases he
    exact ⟨1, rfl, .single ⟨rfl, Or.inl ⟨by decide, rfl⟩⟩, Or.inl trivial⟩
  | next n => cases he

private theorem input : SourceStops arena false mixed.concrete base := by
  intro x hx
  have hx0 : Sum.inl x = (Sum.inl 0 : Nat ⊕ Nat) := hx
  cases hx0
  rintro ⟨y, hp, _⟩
  have last : ∃ r, reasons false r (.inl 0) := by
    cases hp with
    | single e => exact ⟨.inl y, e⟩
    | tail _ e => exact ⟨_, e⟩
  obtain ⟨r, hr⟩ := last
  cases r <;> simp [reasons] at hr

private theorem account : Closed records base (.inl 2) := by
  refine ⟨{f | f = .inl 0 ∨ f = .inl 1 ∨ f = .inl 2 ∨ ∃ n, f = .inr n},
    Or.inr (Or.inr (Or.inl rfl)), ?_⟩
  rintro _ (rfl | rfl | rfl | ⟨n, rfl⟩)
  · exact Or.inl rfl
  · refine Or.inr ⟨.first, trivial, rfl, ?_⟩
    rintro f (h | ⟨e, _⟩)
    · exact Or.inl h
    · cases e
  · refine Or.inr ⟨.second, trivial, rfl, ?_⟩
    rintro f (h | ⟨_, h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr ⟨0, h⟩))
  · refine Or.inr ⟨.next n, trivial, rfl, ?_⟩
    rintro f (h | ⟨e, _⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨n+1, h⟩))
    · cases e

theorem comparison : Comparison := by
  obtain ⟨_, _, hc, ha, _⟩ := LocalDescent.checks.1
  have act : ActualResources arena false records :=
    fun _ _ => ⟨allHere _, fun _ _ => allHere _⟩
  have derived : Supply records base (.inl 2) := by
    refine Supply.joint (h := records) (intrinsic := base) .second trivial ?_
    intro r hr
    change r = .inl 1 at hr
    subst r
    refine Supply.joint (h := records) (intrinsic := base) .first trivial ?_
    exact fun _ h => .intrinsic _ h
  have weak : ContributorsAt arena false records base :=
    fun _ => ⟨2, hc, fun y _ => allHere (.inl y), derived⟩
  have blocked (x : Nat) (hx : Contingent arena false (.inl x)) :
      ¬ FullSupply records base (.inl x) := by
    intro hs
    obtain ⟨ht, v, hv, hn⟩ := hx
    obtain ⟨s, hs, _, _, hne, _⟩ :=
      missingInput _ _ _ _ mixed holds .inl reasons false records base act rules input ha
        (.inl x) ht hs v hv hn
    exact hne ⟨0, hs⟩
  have full : FullSupply records extended (.inl 2) := by
    refine full_joint (h := records) (Stop := extended) .second trivial ?_
    rintro f (h | ⟨_, h⟩)
    · change f = .inl 1 at h
      subst f
      refine full_joint (h := records) (Stop := extended) .first trivial ?_
      rintro r (hr | ⟨he, _⟩)
      · exact .intrinsic _ (Or.inl hr)
      · cases he
    · exact .intrinsic _ (Or.inr h)
  refine ⟨act, rules, ?_, ha, mapped, input, ?_, hc, account,
    fun n => ⟨.next n, trivial, rfl, Or.inl rfl⟩, derived, weak,
    ofContributors arena false mixed.concrete records base weak mapped input,
    blocked 2 hc, ?_, full, fun _ => ⟨2, hc, fun y _ => allHere (.inl y), full⟩, ?_, ?_⟩
  · intro g f hf
    cases g <;> simp [records, Groups.members] at hf <;> (first | subst f | rcases hf with (rfl | rfl)) <;>
      simp [records, reasons]
  · rintro x (h | h)
    · exact input x h
    · cases h
  · intro hj
    obtain ⟨x, hx, _, hs⟩ := hj ⟨2, hc⟩
    exact blocked x hx hs
  · intro v
    exact ⟨fun h => Or.inl h, fun h => h.resolve_right (by decide)⟩
  · exact ⟨Or.inr (by decide), fun h => Bool.noConfusion (h.resolve_right (by decide))⟩

end TruthCore.Results.Explanation.JointExistence
