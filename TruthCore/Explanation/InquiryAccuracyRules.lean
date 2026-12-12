module

public import TruthCore.Explanation.InquiryAccuracy

/-! Common two-aim comparisons for a live set of assessments. -/
@[expose] public section

namespace TruthCore.Results.Explanation.InquiryPresence
open TruthCore.Explanation.InquiryPresence
open TruthCore.Logic.ParetoDominance (StrictInEvery)

theorem perfect {S : Type} {live : Set S} {p : S → Prop}
    {s : S} {a : Option Bool} (hs : s ∈ live) (ha : ∀ i, accuracy (p s) a i) :
    Permitted live p a := by
  rintro ⟨b, _, h⟩
  exact (h s hs).2 (fun i _ => ha i)

/-- The affirmative answer improves on each different answer in every
admitted assessment, including withholding and the exact negation. -/
theorem preferYes {S : Type} {live : Set S} {p : S → Prop}
    (h : ∀ s ∈ live, p s) (a : Option Bool) (hn : a ≠ some true) :
    StrictInEvery live (fun s => accuracy (p s)) (some true) a := by
  intro s hs
  refine ⟨fun _ _ => h s hs, ?_⟩
  intro hle
  have right : accuracy (p s) a true := hle true (h s hs)
  cases a with
  | none => exact Bool.noConfusion right
  | some b =>
    cases b with
    | false => exact right (h s hs)
    | true => exact hn rfl

theorem criterion (S : Type) (live : Set S) (p : S → Prop) (hne : live.Nonempty) :
    AssentRequired live p ↔ ∀ s ∈ live, p s := by
  constructor
  · intro h s hs
    by_contra hn
    have := (h (some false)).mp (perfect hs (fun _ => hn))
    cases this
  · intro h a
    constructor
    · intro ha
      by_contra hn
      apply ha
      exact ⟨some true, Set.mem_univ _, preferYes h a hn⟩
    · rintro rfl
      obtain ⟨s, hs⟩ := hne
      exact perfect hs (fun _ => h s hs)

theorem mixed (S : Type) (live : Set S) (p : S → Prop)
    (yes : ∃ s ∈ live, p s) (no : ∃ s ∈ live, ¬ p s) (a : Option Bool) :
    Permitted live p a := by
  obtain ⟨s, hs, hp⟩ := yes
  obtain ⟨t, ht, hn⟩ := no
  match a with
  | some true => exact perfect hs (fun _ => hp)
  | some false => exact perfect ht (fun _ => hn)
  | none =>
    rintro ⟨b, _, h⟩
    match b with
    | none => exact (h s hs).2 le_rfl
    | some true => exact hn ((h t ht).1 false rfl)
    | some false => exact (h s hs).1 false rfl hp

end TruthCore.Results.Explanation.InquiryPresence
