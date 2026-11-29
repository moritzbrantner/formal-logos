module

public import TruthCore.Causality.ActualizationConstituency
public import TruthCore.Results.Causality.IntentionalUnity.Solution

/-! #2190 certificate for `rootsSimpleFromActualization` (result 8352638b).

The six presentation premises are parametric in a `Presentation D`, which no
record fixes. With D (and its carrier types) existentially closed, the bundle
holds exactly when every actual root is constitutively simple. Asymmetry and
transitivity are held fixed. Three side conditions are stated: the constituent
carrier is inhabited, each actual root has a real constituent, and each actual
root's existence fact strictly explains some fact at the world.

The converse witness is an intended model of the recorded meaning of D
(d9b8c61c): the target is the root's own existence fact, the specification a
posterior fact (an idea or mode) realized by the root's sole constituent, the
contributing-factor supports are empty, and the responses constant
(`SimpleSupportConstancyLaw`). So the split premises add no warrant beyond
the conclusion itself; independently warranted versions remain possible. -/

@[expose] public section

namespace TruthCore.Results.Causality.ActualizationConstituency

open TruthCore.Causality.ActualizationConstituency
open TruthCore.Causality.IntentionalUnity
open TruthCore.Causality.ImitabilityGrounding
  (FactPriorityAsymmetricAt FactPriorityTransitiveAt)
open TruthCore.Explanation.PSRStrength (Arena)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.PossibiliaContent (RootsConstitutivelySimple)

/-- `(∃ presentation, bundle) ↔ RootsConstitutivelySimple`, with asymmetry
and transitivity held fixed and three listed side conditions. The forward
direction repeats the root theorem's derivation; the converse builds the
one-constituent presentation described in the module docstring. -/
theorem presentationIffRootsSimple {W B F A : Type}
    (m : Profile W B) (I : Arena W B F) (w : W) (real : B → A → Prop)
    (hAsym : FactPriorityAsymmetricAt I w)
    (hTrans : FactPriorityTransitiveAt I w)
    (inhabited : Nonempty A)
    (constituent : ∀ b, ActualRoot m w b → ∃ a, real b a)
    (posterior : ∀ b, ActualRoot m w b → ∃ q, I.explains w (I.exist b) q) :
    (∃ (C S V O : Type) (D : Presentation B A C F S V O),
        RootsHaveWholePresentations m w real D ∧
        RootSpecificationsPosterior m I w D ∧
        RootRealizersContribute m I w real D ∧
        RootsHaveLocalSupports m w real D ∧
        RootConstituentsDetectable m w real D ∧
        RootRealizersSupportClosed m w D) ↔
      RootsConstitutivelySimple m w real := by
  classical
  constructor
  · rintro ⟨C, S, V, O, D, hWhole, hPosterior, hContribute, hLocal, hDetect, hClosed⟩
    intro b hb
    have hSupport : SupportsCoverConstituents real b (D.whole b) (D.eligible b)
        (D.realize b) (D.support b) := by
      intro a ha hDistinct
      obtain ⟨c, hc, s, t, hVariation, hDifferent⟩ := hDetect b hb a ha hDistinct
      refine ⟨c, hc, ?_⟩
      by_contra hMissing
      apply hDifferent
      apply (hLocal b hb).2 c hc s t
      intro z hz
      apply hVariation.2 z ((hLocal b hb).1 c hc z hz).2
      intro hza
      subst z
      exact hMissing hz
    have hCover : RealizersCoverConstituents real b (D.eligible b) (D.realize b) := by
      intro a ha
      by_cases h : a = D.whole b
      · obtain ⟨c, hc, hRealize⟩ := (hWhole b hb).2
        exact ⟨c, hc, hRealize.trans h.symm⟩
      · obtain ⟨c, hc, hMember⟩ := hSupport a ha h
        exact hClosed b hb c hc a hMember
    exact (TruthCore.Results.Causality.IntentionalUnity.posteriorConstitutionLaws
      W B C A F I w real b (D.whole b) (D.eligible b) (D.realize b)
      (D.specification b) (D.target b) hAsym hTrans (hPosterior b hb)
      (hContribute b hb)).2 hCover
  · intro hSimple
    obtain ⟨a₀⟩ := inhabited
    let whole : B → A := fun b => if h : ∃ a, real b a then h.choose else a₀
    let spec : B → Unit → F := fun b _ =>
      if h : ∃ q, I.explains w (I.exist b) q then h.choose else I.exist b
    have hWholeReal : ∀ b, ActualRoot m w b → real b (whole b) := by
      intro b hb
      have h := constituent b hb
      simp only [whole]
      rw [dite_eq_left_of_eq_true (eq_true h)]
      exact h.choose_spec
    refine ⟨Unit, Unit, Unit, Unit,
      { whole := whole, eligible := fun _ => Set.univ, realize := fun b _ => whole b,
        specification := spec, target := fun b => I.exist b,
        support := fun _ _ => ∅, state := fun _ _ _ => (),
        response := fun _ _ _ => () }, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      exact ⟨hWholeReal b hb, (), Set.mem_univ _, rfl⟩
    · intro b hb c _
      have h := posterior b hb
      refine Relation.TransGen.single ?_
      simp only [spec]
      rw [dite_eq_left_of_eq_true (eq_true h)]
      exact h.choose_spec
    · intro b _ c _ _ hne
      exact (hne rfl).elim
    · intro b _
      exact ⟨fun _ _ a ha => ha.elim, fun _ _ _ _ _ => rfl⟩
    · intro b hb a ha hne
      exact (hne (hSimple b hb a (whole b) ha (hWholeReal b hb))).elim
    · intro b _ c _ a ha
      exact ha.elim

end TruthCore.Results.Causality.ActualizationConstituency
