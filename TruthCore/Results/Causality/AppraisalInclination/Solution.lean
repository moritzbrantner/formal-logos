module

public import TruthCore.Causality.AppraisalInclination

@[expose] public section
namespace TruthCore.Results.Causality.AppraisalInclination
open TruthCore.Causality.AppraisalInclination
open TruthCore.Causality.IntellectualAppetite
open TruthCore.Case.Catholicism (GodHasIntellect GodHasWill)

theorem boundary : Boundary := by
  intro S R d hd
  obtain ⟨rep, avail, low, high, bounds⟩ := hd
  refine ⟨fun h => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro rest
    refine ⟨d.neutral, d.full, ?_⟩
    rw [← low, ← high]
    exact rest.2.2
  · rintro ⟨s, t, lt⟩
    refine ⟨rep, avail, ?_⟩
    rw [low, high]
    exact Nat.lt_of_le_of_lt (h _ _ (bounds s).1)
      (Nat.lt_of_lt_of_le lt (h _ _ (bounds t).2))
  · intro same rest
    have eq : d.profile.rank true .ignore = d.profile.rank true .retain := same rfl
    exact (Nat.ne_of_lt rest.2.2) eq
  · exact ⟨⟨rep, avail, rfl, rfl, bounds⟩, fun _ _ _ => Nat.le_refl 0,
      rfl, fun h => Nat.lt_irrefl 0 h.2.2⟩

theorem willFromResponse {B F S R : Type}
    {God Intellect Will : B → Prop} {HasForm Appraises : B → F → Prop}
    {Intelligible : F → Prop} {primary : B → F} {D : B → F → Comparison S R}
    (hi : GodHasIntellect God Intellect)
    (ha : PrincipalAppraisal God Intellect HasForm Appraises Intelligible primary D)
    (hw : NoReversal God primary D)
    (hd : OwnDifference God primary D)
    (hr : AppraisedInclinationIsWill God Appraises (fun g f => Rest (D g f)) Intelligible Will) :
    GodHasWill God Will := by
  intro g hg
  obtain ⟨_, kind, sees, matchAt⟩ := ha g hg (hi g hg)
  exact hr g (primary g) hg kind sees
    (((boundary _ matchAt).1 (hw g hg)).mpr (hd g hg))

theorem appraisal {B F S R : Type}
    {God Intellect : B → Prop} {HasForm Appraises : B → F → Prop}
    {Intelligible : F → Prop} {primary : B → F} {D : B → F → Comparison S R}
    (ha : PrincipalAppraisal God Intellect HasForm Appraises Intelligible primary D) :
    GodIntellectApprehendsGood God Intellect HasForm Appraises Intelligible := by
  intro g hg hi
  obtain ⟨has, kind, sees, _⟩ := ha g hg hi
  exact ⟨primary g, has, kind, sees⟩

open TruthCore.Causality.AppraisalInclination.Control
open TruthCore.Causality.IntentionalExemplarExtension.Control (sourceTakesUp goodOwn noWill)

/-- The old response test, when its represented state includes possession,
supplies the local endpoint data. No converse at absence is assumed. -/
theorem restOfCapacity {S R : Type} (d : Comparison S R)
    (rep : d.profile.representedGood true)
    (hc : TruthCore.Causality.PossessionSensitiveAppetite.Capacity d.profile) :
    Rest d := by
  obtain ⟨a, avail, lt, serves, _⟩ := hc true rep
  rcases serves with ⟨absent, _⟩ | ⟨_, rfl⟩
  · contradiction
  · exact ⟨rep, avail, lt⟩

theorem tests : TruthCore.Causality.AppraisalInclination.Control.Tests := by
  have matchAt : Matched assessment := by
    refine ⟨trivial, trivial, rfl, rfl, fun s => ⟨?_, ?_⟩⟩
    · intro i hi
      cases i <;> exact Bool.noConfusion hi
    · intro i _
      cases i <;> rfl
  have respects : Respects assessment := by
    intro s t h
    change (if s.1 then 1 else 0 : Nat) ≤ (if t.1 then 1 else 0 : Nat)
    cases hs : s.1 with
    | false => exact Nat.zero_le _
    | true =>
      have ht : t.1 = true := h (show true ∈ assessment.meets s from hs)
      rw [ht]
  have idle := (boundary _ matchAt).2.2
  have hi : GodHasIntellect goodOwn goodOwn := fun _ h => h
  have ha (v : Bool) :
      PrincipalAppraisal goodOwn goodOwn sourceTakesUp sourceTakesUp
        (fun _ => True) id (row v) := by
    intro g hg _
    change g = true at hg
    subst g
    refine ⟨Or.inl rfl, trivial, Or.inl rfl, ?_⟩
    cases v
    · exact idle.1
    · exact matchAt
  have hw (v : Bool) : NoReversal goodOwn id (row v) := by
    intro g hg
    change g = true at hg
    subst g
    cases v
    · exact idle.2.1
    · exact respects
  have hr : AppraisedInclinationIsWill goodOwn sourceTakesUp (orientation true)
      (fun _ => True) goodOwn := fun _ _ hg _ _ _ => hg
  have hd : OwnDifference goodOwn id (row true) := by
    intro g hg
    change g = true at hg
    subst g
    exact ((boundary _ matchAt).1 respects).mp
      (restOfCapacity assessment trivial
        TruthCore.Results.Causality.PossessionSensitiveAppetite.controls.1.2.2.2)
  refine ⟨⟨true, rfl, rfl, Or.inl rfl, Or.inl rfl⟩, ?_,
    ⟨true, rfl, fun h => Bool.noConfusion h⟩,
    ⟨hi, appraisal (ha false), ha false, hw false, ?_⟩, ?_,
    ⟨true, rfl, fun h => h⟩, fun h => h true rfl,
    ⟨hi, appraisal (ha true), ha true, hw true, hr⟩, hd,
    willFromResponse hi (ha true) (hw true) hd hr, ?_⟩
  · intro g f
    cases f <;> exact ⟨rfl, rfl, rfl⟩
  · intro g f _ _ _ h
    exact idle.2.2.2 h
  · intro h
    exact idle.2.2.2 (((boundary _ idle.1).1 idle.2.1).mpr (h true rfl))
  · intro h
    exact idle.2.2.2 (h true false rfl (Or.inl rfl) trivial (Or.inl rfl))

end TruthCore.Results.Causality.AppraisalInclination
