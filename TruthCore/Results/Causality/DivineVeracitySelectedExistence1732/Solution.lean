module

public import TruthCore.Causality.DivineVeracitySelectedExistence1732
public import TruthCore.Results.Causality.IntentionalExemplarExtension.Solution

@[expose] public section
namespace TruthCore.Results.Causality.DivineVeracitySelectedExistence1732

open TruthCore.Causality.DivineVeracitySelectedExistence1732
open TruthCore.Case.Catholicism
open TruthCore.Causality.NamingVeracityBatch1 (Veracity)
open TruthCore.Causality.DivineVeracityContent1410
open TruthCore.Causality.DivineVeracityContent1410.Control (σ semantics a domain)
open TruthCore.Causality.IntentionalExemplarExtension.Control
  (frame about correct sourceTakesUp)
open TruthCore.Results.Causality.IntentionalExemplarExtension (controls)

theorem existenceContentTruth (w being : Bool) :
    semantics.trueAt w (existenceContent being) ↔ frame.history.ontic.ExistsAt w being := by
  change ((if w then (existenceContent being).2.1 else (existenceContent being).1) = true) ↔
    being = true ∨ w = true
  cases w <;> cases being <;> decide

theorem selectedExemplar : SelectedExemplar := by
  obtain ⟨_, _, _, _, _, _, hCause, _, _, _, ⟨_, _, hUnderstands⟩, _⟩ := controls
  have hExists : frame.history.ontic.ExistsAt true false := Or.inr rfl
  obtain ⟨k, hAbout, hCorrect, hApprehends, _⟩ := hUnderstands false hExists hCause
  have hIndex : k = false := hAbout
  refine ⟨rfl, trivial, hCause, k, hAbout, hCorrect, hApprehends, congrArg existenceContent hIndex,
    ?_, ?_⟩
  · rw [hIndex]
    exact (existenceContentTruth true false).mpr hExists
  · rw [hIndex]
    intro hTruth
    rcases (existenceContentTruth false false).mp hTruth with hBeing | hWorld
    · exact Bool.noConfusion hBeing
    · exact Bool.noConfusion hWorld

theorem representsSelectedAssertion (assented : Bool × Bool × Bool) :
    AssertionRepresentation σ semantics true (attitudes assented) legacy := by
  intro g _ _ p hAsserts
  obtain ⟨hGod, hReport⟩ := hAsserts
  refine ⟨existenceContent false, ⟨hGod, rfl⟩, ?_⟩
  intro hTruth
  rw [hReport]
  exact (existenceContentTruth true false).mp hTruth

theorem matchedAssentControls : MatchedAssentControls := by
  have hTruth := (existenceContentTruth true false).mpr (Or.inr rfl)
  refine ⟨selectedExemplar, ⟨rfl, rfl⟩, rfl, ?_, ?_, ?_, ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro assented
    refine ⟨⟨rfl, rfl⟩, representsSelectedAssertion assented, ?_, ?_⟩
    · intro _ _ _ _ hAssertion
      exact Or.inr hAssertion.2
    · intro _ _ _ _ hAssertion
      exact hAssertion.2.symm ▸ hTruth
  · intro _ _ _ _ hAssertion
    exact hAssertion
  · intro _ _ _ _ _ hAssent
    exact hAssent.2.symm ▸ hTruth
  · intro hSincere
    have hEqual := (hSincere true rfl trivial (existenceContent false) ⟨rfl, rfl⟩).2
    exact (by decide : existenceContent false ≠ a) hEqual
  · intro hAccurate
    have hFalse := hAccurate true rfl trivial a (Or.inl rfl) ⟨rfl, rfl⟩
    exact Bool.noConfusion (show false = true from hFalse)

end TruthCore.Results.Causality.DivineVeracitySelectedExistence1732
