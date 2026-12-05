module

public import TruthCore.Causality.ExerciseBorrowing
public import TruthCore.Results.Modern.Fine.InfiniteDescent.Solution

@[expose] public section

namespace TruthCore.Results.Causality.ExerciseBorrowing

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.BorrowedFullGround
open TruthCore.Causality.ExerciseBorrowing
open TruthCore.Causality.ExistentialSelfActualization (BearerPrior)
open TruthCore.Explanation.ExistenceIngredient (Fact positive essential other)
open TruthCore.Modern.Fine.PureLogicOfGround
open TruthCore.Modern.Fine.PureLogicOfGround.Sequent
open TruthCore.Results.Modern.Fine.InfiniteDescent (HoldsAtRank holdsAtRank_of_derivable)
open TruthCore.Causality.ExerciseBorrowing.Control

/-- A selected exercise gives the borrowing half of the strict-source route
when bearer-priority is mapped to weak ground for that exercise. -/
theorem sourceBorrowsOfExercise {W B E O : Type} (m : Profile W B) (w : W)
    (S : W → Set (Sequent (Fact B O))) (source : W → B → Fact B O)
    (Occurs : E → Prop) (bearer : E → B) (world : E → W) (label : E → O)
    (Prior : Sum B E → Sum B E → Prop)
    (hPrior : BearerPrior Occurs bearer Prior)
    (hSource : SelectedSourceExercise m w source Occurs bearer world label)
    (hExport : BearerPriorityToWeakGround m S Occurs bearer world label Prior) :
    SelfEdgeSourceBorrows m w S source := by
  intro a v hc hn hv he
  obtain ⟨e, ho, hb, hw, hs⟩ := hSource a v hc hn hv he
  have hex : m.ontic.ExistsAt (world e) (bearer e) := by simpa only [hw, hb] using hv
  have h := hExport e ho hex (hPrior e ho)
  simpa only [hw, hb, hs] using h

/-- A full ground of the selected exercise can give the same weak return
through one of its members, without a mixed priority premise. -/
theorem sourceBorrowsOfExerciseFullGround {W B E O : Type} (m : Profile W B) (w : W)
    (S : W → Set (Sequent (Fact B O))) (source : W → B → Fact B O)
    (Occurs : E → Prop) (bearer : E → B) (world : E → W) (label : E → O)
    (hSource : SelectedSourceExercise m w source Occurs bearer world label)
    (hFull : ExerciseFullGroundWithBearer m S Occurs bearer world label) :
    SelfEdgeSourceBorrows m w S source := by
  intro a v hc hn hv he
  obtain ⟨e, ho, hb, hw, hs⟩ := hSource a v hc hn hv he
  have hex : m.ontic.ExistsAt (world e) (bearer e) := by simpa only [hw, hb] using hv
  obtain ⟨_, hm, hg⟩ := hFull e ho hex
  have h := Derivable.subsumptionWeakFullPartial hg hm
  simpa only [hw, hb, hs] using h

private def existenceRank : Fact Unit Unit → Nat
  | .inl _ => 1
  | .inr _ => 0

private def exerciseRank : Fact Unit Unit → Nat
  | .inl _ => 0
  | .inr _ => 1

private theorem strictRank : ∀ s ∈ strictPresentation (), HoldsAtRank existenceRank s := by
  intro s hs
  rw [Set.mem_singleton_iff.mp hs]
  intro a ha
  rw [Set.mem_singleton_iff.mp ha]
  decide

private theorem weakRank : ∀ s ∈ weakPresentation (), HoldsAtRank exerciseRank s := by
  intro s hs
  rw [Set.mem_singleton_iff.mp hs]
  show (0 : Nat) ≤ 1
  decide

private theorem noStrictReturn :
    ¬ Derivable (strictPresentation ()) (weakPartial (positive ()) (other ())) := by
  intro h
  have hRank := holdsAtRank_of_derivable existenceRank strictRank h
  exact (by decide : ¬ (1 : Nat) ≤ 0) hRank

private theorem noWeakStrictSource :
    ¬ StrictlyGrounds (weakPresentation ()) (other ()) (positive ()) := by
  intro h
  have hRank := holdsAtRank_of_derivable exerciseRank weakRank h
  exact (by decide : ¬ (1 : Nat) < 0) hRank

/-- Matched omission controls for the priority export and strict contribution. -/
theorem controls : Control.MatchedControls := by
  have hn : TruthCore.German.Kant.CosmologicalInference.NecessaryAt profile.ontic () () :=
    fun _ _ => trivial
  have hp : BearerPrior occurs id prior := fun _ _ => trivial
  have hs : SelectedSourceExercise profile () source occurs id id id := by
    rintro ⟨⟩ ⟨⟩ _ _ _ _
    exact ⟨(), trivial, rfl, rfl, rfl⟩
  have hWeak : BearerPriorityToWeakGround profile weakPresentation occurs id id id prior := by
    rintro ⟨⟩ _ _ _
    exact Derivable.assumption rfl
  refine ⟨fun h => h ⟨(), (), trivial, hn, trivial, trivial⟩, hp, hs, ?_, ?_, ?_, ?_,
    ?_, hWeak, sourceBorrowsOfExercise profile () weakPresentation source occurs id id id prior hp hs hWeak,
    ?_⟩
  · rintro ⟨⟩
    exact ⟨_, noStrictReturn⟩
  · rintro ⟨⟩ ⟨⟩ _ _ _ _
    exact Derivable.subsumptionStrictFullPartial (Derivable.assumption rfl) rfl
  · intro h
    exact noStrictReturn (h () trivial trivial trivial)
  · intro h
    exact noStrictReturn (h () () trivial hn trivial trivial)
  · rintro ⟨⟩
    exact ⟨_, noWeakStrictSource⟩
  · intro h
    exact noWeakStrictSource (h () () trivial hn trivial trivial)

private def essentialRank : Fact Unit Unit → Nat
  | .inr (.inl _) => 0
  | _ => 1

private theorem essentialRankSound :
    ∀ s ∈ essentialPresentation (), HoldsAtRank essentialRank s := by
  rintro s (rfl | rfl)
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    decide
  · show (1 : Nat) ≤ 1
    decide

/-- An essential-fact source and a distinct borrowing exercise coexist in
the matched profile. -/
theorem essentialSourceControl : Control.EssentialSourceControl := by
  have hn : TruthCore.German.Kant.CosmologicalInference.NecessaryAt profile.ontic () () :=
    fun _ _ => trivial
  have full : Derivable (essentialPresentation ()) (strictFull {essential ()} (positive ())) :=
    Derivable.assumption (Or.inl rfl)
  have noReturn : ¬ Derivable (essentialPresentation ()) (weakPartial (positive ()) (essential ())) := by
    intro h
    have hr := holdsAtRank_of_derivable essentialRank essentialRankSound h
    exact (by decide : ¬ (1 : Nat) ≤ 0) hr
  refine ⟨controls.1, controls.2.1, ?_, ?_, full, ?_, ?_, ?_⟩
  · rintro ⟨⟩
    exact ⟨_, noReturn⟩
  · rintro ⟨⟩ _ _ _
    exact Derivable.assumption (Or.inr rfl)
  · rintro ⟨⟩ ⟨⟩ _ _ _ _
    exact Derivable.subsumptionStrictFullPartial full rfl
  · intro h
    obtain ⟨_, _, _, _, hlabel⟩ := h () () trivial hn trivial trivial
    cases hlabel
  · intro h
    exact noReturn (h () () trivial hn trivial trivial)

end TruthCore.Results.Causality.ExerciseBorrowing
