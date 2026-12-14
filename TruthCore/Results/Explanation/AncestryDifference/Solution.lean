module

public import TruthCore.Explanation.AncestryDifference
public import TruthCore.Results.Explanation.AncestryExceptions.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.AncestryDifference

open TruthCore.Explanation.AncestryDifference
open TruthCore.Explanation.AncestryExceptions
open TruthCore.Explanation.ContributionDescent
open TruthCore.Explanation.ExistenceAncestry.Control (regress chain)
open TruthCore.Explanation.PSRStrength
open TruthCore.Results.Explanation.AncestryExceptions (ofUniversal ordinary trace)

theorem transmission : TransmissionDifference := by
  intro W B F A w c P
  let G := graph A w c
  constructor
  · intro h
    refine ⟨ordinary A w c P h, fun hi => ?_⟩
    obtain ⟨z, hz, ht, hm⟩ := h hi
    refine ⟨z, hz, ht, fun E hE _ sub => ?_⟩
    obtain ⟨x, p, hx, ho⟩ := (trace G E z).mp (hm E (.inr hE))
    exact ho (sub ⟨p, hx⟩)
  · rintro ⟨hd, hs⟩ hi
    by_cases some : ∃ E ∈ P, E.Nonempty
    · obtain ⟨z, hz, ht, ho⟩ := hs hi
      refine ⟨z, hz, ht, fun E hE => (trace G E z).mpr ?_⟩
      obtain ⟨D, hD, hn, sub⟩ : ∃ D ∈ P, D.Nonempty ∧ E ⊆ D := by
        by_cases h : E.Nonempty
        · exact ⟨E, hE.resolve_left (Set.nonempty_iff_ne_empty.mp h), h, Set.Subset.rfl⟩
        obtain ⟨D, hD, hn⟩ := some
        exact ⟨D, hD, hn, fun x hx => (h ⟨x, hx⟩).elim⟩
      obtain ⟨x, ⟨p, hx⟩, hout⟩ := Set.not_subset.mp (ho D hD hn)
      exact ⟨x, p, hx, fun h => hout (sub h)⟩
    · obtain ⟨z, hz, ht, h⟩ := hd hi
      refine ⟨z, hz, ht, fun E hE => ?_⟩
      have empty : E = ∅ := by
        rcases hE with he | he
        · exact he
        · exact Set.not_nonempty_iff_eq_empty.mp fun hn => some ⟨E, he, hn⟩
      simpa [survives, empty] using h

theorem regressTest : RegressTest := by
  obtain ⟨_, _, hi, _, _, _, _, _, _, hd, _⟩ := ContributionDescent.checks.2.2
  refine ⟨hd, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, hz, fun _ _ => rfl, fun _ he => he.elim⟩
  · intro h
    obtain ⟨z, _, _, ho⟩ := h hi
    apply ho {0} rfl ⟨0, rfl⟩
    rintro x ⟨_, hs⟩
    exact (hs ⟨x+1, .single ⟨rfl, rfl⟩, .inl trivial⟩).elim

theorem coverage : CoverageDifference := by
  intro W B F m h e r w P
  constructor
  · exact fun ha => ⟨ofUniversal m h e r w P ha, fun x hx => ha x hx.2⟩
  · rintro ⟨⟨E, hE, out⟩, inside⟩ x hx
    by_cases he : x ∈ E
    · rcases hE with rfl | hE
      · exact he.elim
      · exact inside x ⟨⟨E, hE, he⟩, hx⟩
    · exact out x ⟨he, hx⟩

end TruthCore.Results.Explanation.AncestryDifference
