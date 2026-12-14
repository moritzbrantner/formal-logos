module

public import TruthCore.Explanation.ExistenceDesignation
public import TruthCore.Results.Explanation.ContributionDescent.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.ExistenceDesignation

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation (arenaOn SomeContingentExistenceAt)
open TruthCore.Explanation.ContributionDescent (DeterminationAt)
open TruthCore.Explanation.ContributionDescent.Model (links)
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)
open TruthCore.Explanation.ExistenceAncestry.Control (chain)
open TruthCore.Explanation.ExistencePSR (ExistenceFact)
open TruthCore.Explanation.LocalDescent.Example (mixed)
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Explanation.PSRStrength
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Explanation.ExistenceDesignation
open TruthCore.Explanation.ExistenceDesignation.Example

theorem taggedCoherent {W B F : Type} (m : Profile W B) (holds : W → F → Prop)
    (explains : W → (ExistenceFact B ⊕ F) → (ExistenceFact B ⊕ F) → Prop) :
    Coherent (tagged m holds explains) :=
  fun _ _ => Iff.rfl

/-- Only the truth of designated facts enters the temporary population.
The source is then tested for existence in the original profile. -/
private theorem source {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (h : SoundAt (arenaOn m holds exist explains) w)
    (hDet : DeterminationAt (arenaOn m holds exist explains) w m.concrete)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w) :
    ∃ x, m.concrete x ∧ m.ontic.ExistsAt w x ∧ NecessaryAt m.ontic w x ∧
      (TruthCore.Explanation.ContributionDescent.graph
        (arenaOn m holds exist explains) w m.concrete).Source x := by
  let m' : Profile W B :=
    { m with ontic := { m.ontic with ExistsAt := fun v x => holds v (exist x) } }
  obtain ⟨_, x, _, _, hc, he, hn, hs⟩ :=
    ContributionDescent.sourceOnPath m' holds exist explains w
      (fun _ _ => Iff.rfl) hDet hEarlier hSome
  exact ⟨x, hc, h w (.inl rfl) x he, fun v hv => h v (.inr hv) x (hn v hv), hs⟩

private theorem liftPath {W B F : Type} (exist : B → F) (explains : W → F → F → Prop)
    (w : W) {p q : F} (path : Relation.TransGen (explains w) p q)
    (r f : ExistenceFact B ⊕ F) (hr : forget exist r = p) (hf : forget exist f = q) :
    Relation.TransGen (transfer exist explains w) r f := by
  induction path generalizing f with
  | single e => exact .single (show explains w (forget exist r) (forget exist f) from
      hr.symm ▸ hf.symm ▸ e)
  | @tail b _ _ e ih =>
    refine .tail (ih (.inr b) rfl) ?_
    change explains w b (forget exist f)
    rwa [hf]

private theorem mismatch {W B F : Type} (A : Arena W B F) :
    ¬ Coherent A ↔ ∃ w x, (A.holds w (A.exist x) ∧ ¬ A.ontic.ExistsAt w x) ∨
      (A.ontic.ExistsAt w x ∧ ¬ A.holds w (A.exist x)) := by
  constructor
  · intro hn
    by_contra no
    apply hn
    intro w x
    constructor
    · intro hf
      by_contra hx
      exact no ⟨w, x, Or.inl ⟨hf, hx⟩⟩
    · intro hx
      by_contra hf
      exact no ⟨w, x, Or.inr ⟨hx, hf⟩⟩
  · rintro ⟨w, x, h | h⟩ hc
    · exact h.2 ((hc w x).mp h.1)
    · exact h.2 ((hc w x).mpr h.1)

private theorem correctAgreement : Coherent correct := by
  intro w x
  change (w = false ∨ x + 2 < 2) ↔ w = false
  exact ⟨fun h => h.resolve_right (by omega), Or.inl⟩

private theorem correctAncestry :
    ContingentExistenceHasAncestor chain correct.holds correct.exist correct.explains false := by
  intro x _
  refine ⟨x + 1, .single ?_, .inl trivial⟩
  change links false (x + 1 + 2) (x + 2)
  exact ⟨rfl, .inr ⟨by omega, rfl⟩⟩

private theorem fullPaths :
    NecessarySupportHasReasonPath full false partialReport.exist partialReport.explains := by
  rintro x _ _ ⟨y, hy⟩
  obtain ⟨_, rfl, rfl⟩ := hy.2.2
  exact ⟨0, hy, .single ⟨rfl, .inl ⟨by decide, rfl⟩⟩⟩

private theorem noTagPath {W B F : Type} (explains : W → F → F → Prop)
    (w : W) (y x : B) : ¬ Relation.TransGen (retain explains w) (tag y) (tag x) := by
  intro path
  cases path with
  | single h | tail _ h => exact h

theorem sound {W B F : Type} (A : Arena W B F) (w : W)
    (h : Coherent A) : SoundAt A w := by
  exact fun v _ x => (h v x).mp

theorem necessaryConcrete {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (h : SoundAt (arenaOn m holds exist explains) w)
    (hDet : DeterminationAt (arenaOn m holds exist explains) w m.concrete)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w) :
    NecessaryConcreteAt m w := by
  obtain ⟨x, hc, he, hn, _⟩ := source m holds exist explains w h hDet hEarlier hSome
  exact ⟨x, hc, he, hn⟩

theorem actualRoot {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (h : SoundAt (arenaOn m holds exist explains) w)
    (hDet : DeterminationAt (arenaOn m holds exist explains) w m.concrete)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (hPath : NecessarySupportHasReasonPath m w exist explains) :
    NecessaryActualRootAt m w := by
  obtain ⟨x, hc, he, hn, hs⟩ := source m holds exist explains w h hDet hEarlier hSome
  refine ⟨x, ⟨⟨hc, he⟩, ?_⟩, hn⟩
  intro y hy
  obtain ⟨b, hb, path⟩ := hPath x ⟨hc, he⟩ hn ⟨y, hy⟩
  exact hs ⟨b, path, Or.inl hb.1⟩

theorem designation : TagTest := by
  intro W B F m holds exist explains A T U
  refine ⟨taggedCoherent m holds, ?_, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    noTagPath explains, ?_, ?_, ?_, mismatch A⟩
  · intro x y he
    exact ExistenceFact.fact.inj (Sum.inl.inj he)
  · rintro w ⟨x, hx⟩ anc
    obtain ⟨y, path, _⟩ := anc x hx
    exact noTagPath explains w y x path
  · constructor
    · rintro hc w (q | f)
      · cases q with
        | fact x => exact (hc w x).symm
      · exact Iff.rfl
    · exact fun h w x => (h w (tag x)).symm
  · intro w y x
    constructor
    · intro path
      exact Relation.TransGen.lift (p := explains w) (r := transfer exist explains w)
        (forget exist) (fun _ _ h => h) (tag y) (tag x) path
    · exact fun path => liftPath exist explains w path (tag y) (tag x) rfl rfl

theorem checks : Controls := by
  obtain ⟨_, hf, ct, ha, _, _, _, hd, _, _⟩ := ContributionDescent.checks.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hn⟩ := ContributionDescent.checks.2.2
  have wrongAtZero : wrong.holds true (wrong.exist 0) := Or.inr (by decide)
  have absent : ¬ chain.ontic.ExistsAt true 0 := by
    change true ≠ false
    decide
  have correctStart : SomeContingentExistenceAt correct false := ⟨0, ct⟩
  have ok : SoundAt partialReport false := fun _ _ _ _ => trivial
  have notFull : ¬ Coherent partialReport := by
    intro h
    exact ct.2.elim fun v hv => hv.2 ((h v 2).mpr trivial)
  refine ⟨correctAgreement, fun h => absent ((h true 0).mp wrongAtZero),
    fun _ => ⟨fun _ => rfl, fun _ => Or.inl rfl⟩, trivial, wrongAtZero, absent,
    hf, hd, ha, ⟨2, ct⟩, ?_, hn, ?_, correctAncestry, correctStart, ?_,
    ok, notFull, hd, ha, ⟨2, ct⟩, fullPaths, fun _ _ _ => trivial, ?_⟩
  · rintro _ _ _ ⟨_, _, _, h⟩
    exact h.elim
  · rintro ⟨x, ⟨⟨hc, he⟩, _⟩, h⟩
    exact hn ⟨x, hc, he, h⟩
  · intro det
    exact hn (ContributionDescent.necessaryConcrete chain correct.holds correct.exist
      correct.explains false correctAgreement det correctAncestry correctStart)
  · exact actualRoot full partialReport.holds partialReport.exist partialReport.explains
      false ok hd ha ⟨2, ct⟩ fullPaths

end TruthCore.Results.Explanation.ExistenceDesignation
