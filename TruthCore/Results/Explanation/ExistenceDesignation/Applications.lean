module

public import TruthCore.Results.Explanation.ExistenceDesignation.Solution

/-! A worked application of the explicit transfer convention. -/

@[expose] public section

namespace TruthCore.Results.Explanation.ExistenceDesignation

open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation (SomeContingentExistenceAt)
open TruthCore.Explanation.ContributionDescent (DeterminationAt graph)
open TruthCore.Explanation.ContributionDescent.Model (arena links)
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)
open TruthCore.Explanation.LocalDescent (Earlier)
open TruthCore.Explanation.LocalDescent.Example (mixed)
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ExistenceDesignation

def mixedTags := tagged mixed mixed.ontic.ExistsAt (transfer id links)

/-- The path from 0 to 2 still serves when tags and old labels are
interchangeable in the reason relation. There is also a regress.
The interchangeability is stipulated by the choice of arrows. -/
theorem mixedExample :
    Coherent mixedTags ∧ Factive mixedTags ∧
    DeterminationAt mixedTags false mixed.concrete ∧
    ContingentExistenceHasAncestor mixed mixedTags.holds mixedTags.exist mixedTags.explains false ∧
    SomeContingentExistenceAt mixedTags false ∧
    NecessarySupportHasReasonPath mixed false mixedTags.exist mixedTags.explains ∧
    Earlier mixedTags false 0 2 ∧
    (∀ n, 2 ≤ n → Earlier mixedTags false (n + 1) n) ∧
    NecessaryActualRootAt mixed false := by
  obtain ⟨_, hf, ct, ha, hp, _, regress, hd, _, _⟩ := ContributionDescent.checks.2.1
  obtain ⟨_, _, _, _, _, _, htruth, paths, _⟩ :=
    designation Bool Nat Nat mixed mixed.ontic.ExistsAt id links
  have hc := taggedCoherent mixed mixed.ontic.ExistsAt (transfer id links)
  have he := htruth.mp ContributionDescent.checks.2.1.1
  have factive : Factive mixedTags := by
    intro w r f h
    obtain ⟨hr, ht⟩ := hf w (forget id r) (forget id f) h
    exact ⟨(he w r).mpr hr, (he w f).mpr ht⟩
  have hgraph : graph mixedTags false mixed.concrete = graph arena false mixed.concrete := by
    apply congrArg TruthCore.Logic.Regress.Graph.mk
    funext y x
    exact propext (and_congr (paths false y x) Iff.rfl)
  have hs : SomeContingentExistenceAt mixedTags false := ⟨2, ct⟩
  have det : DeterminationAt mixedTags false mixed.concrete := by
    intro _
    obtain ⟨z, hz, ht, hforce⟩ := hd ⟨2, ct⟩
    refine ⟨z, hz, fun y h => ht y ((paths false y z).mp h), ?_⟩
    rw [hgraph]
    exact hforce
  have anc : ContingentExistenceHasAncestor mixed mixedTags.holds mixedTags.exist
      mixedTags.explains false := by
    intro x h
    obtain ⟨y, path, eligible⟩ := ha x h
    exact ⟨y, (paths false y x).mpr path, eligible⟩
  have support : NecessarySupportHasReasonPath mixed false mixedTags.exist mixedTags.explains := by
    intro x hx hn h
    obtain ⟨y, hy, path⟩ := hp x hx hn h
    exact ⟨y, hy, (paths false y x).mpr path⟩
  have first : Earlier arena false 0 2 :=
    .tail (.single ⟨rfl, .inl ⟨by decide, rfl⟩⟩ : Relation.TransGen (links false) 0 1)
      ⟨rfl, .inl ⟨by decide, rfl⟩⟩
  exact ⟨hc, factive, det, anc, hs, support, (paths false 0 2).mpr first,
    fun n hn => (paths false (n + 1) n).mpr (regress n hn),
    ContributionDescent.actualRoot mixed mixedTags.holds mixedTags.exist mixedTags.explains
      false hc det anc hs support⟩

end TruthCore.Results.Explanation.ExistenceDesignation
