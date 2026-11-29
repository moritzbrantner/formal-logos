module

public import TruthCore.Causality.SemanticGrounding
public import TruthCore.Results.Logic.CorrectionCriterion.Solution
public import TruthCore.Results.Causality.ImitabilityPlurality.Solution

@[expose] public section

namespace TruthCore.Results.Causality.SemanticGrounding

open TruthCore.Causality.SemanticGrounding
open TruthCore.Alternatives.Intentionality943 (Consumer)

private theorem candidateTruthAgreement {O R E S C : Type}
    (consumer : Consumer O R E S) (Holds : C → S → Prop) (token : O)
    (uniform : UniformFunctionProfile consumer token)
    {c d : C} (hc : c ∈ ContentCandidates consumer Holds token)
    (hd : d ∈ ContentCandidates consumer Holds token) :
    ∀ s, Holds c s ↔ Holds d s := by
  obtain ⟨r, g, hSelected, hTruth⟩ := hc
  obtain ⟨r', g', hSelected', hTruth'⟩ := hd
  intro s
  exact (hTruth s).trans ((uniform r g r' g' hSelected hSelected' s).trans
    (hTruth' s).symm)

/-- Function individuation fixes truth conditions; content identity is a
separate application of the explicitly exposed extensionality commitment.
The final interface equality is only bookkeeping. -/
theorem functionalDeterminacy : FunctionalDeterminacyLaws := by
  refine ⟨?_, ?_, ?_⟩
  · intro O R E S C consumer Holds token uniform c hc d hd
    exact candidateTruthAgreement consumer Holds token uniform hc hd
  · intro O R E S C consumer Holds token uniform extensional c hc d hd
    exact extensional c d (candidateTruthAgreement consumer Holds token uniform hc hd)
  · intro O K R E S C f s consumer
    rfl

section Content

open Control

private theorem coarseCandidates : ContentCandidates consumer coarseHolds () = {false} := by
  ext c
  constructor
  · rintro ⟨_, _, _, h⟩
    exact (h false).mpr rfl
  · intro hc
    have hc' : c = false := hc
    subst c
    refine ⟨(), (), trivial, ?_⟩
    intro s
    exact eq_comm

private theorem richCandidate (c : Content) :
    c ∈ ContentCandidates consumer holds () ↔ c.1 = false := by
  constructor
  · rintro ⟨_, _, _, h⟩
    exact (h false).mpr rfl
  · intro hc
    refine ⟨(), (), trivial, ?_⟩
    intro s
    change c.1 = s ↔ s = false
    rw [hc]
    exact eq_comm

private theorem refinedSingleton (mode : Bool) : refined mode = {(false, mode)} := by
  ext c
  change (c ∈ ContentCandidates consumer holds () ∧ c.2 = mode) ↔ c = (false, mode)
  rw [richCandidate]
  constructor
  · rintro ⟨hFirst, hSecond⟩
    exact Prod.ext hFirst hSecond
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

private theorem richNotSubsingleton :
    ¬ (ContentCandidates consumer holds ()).Subsingleton := by
  intro h
  have bad : (false, false) = (false, true) :=
    h ((richCandidate _).mpr rfl) ((richCandidate _).mpr rfl)
  have : false = true := congrArg Prod.snd bad
  cases this

private theorem multipleCandidate (bit : Bool) :
    bit ∈ ContentCandidates multiple coarseHolds () :=
  ⟨bit, (), trivial, fun _ => Iff.rfl⟩

theorem contentControls : Control.ContentControls := by
  refine ⟨?_, ?_, coarseCandidates, ?_, ?_, richNotSubsingleton,
    refinedSingleton, multipleCandidate, ?_, ?_⟩
  · intro r g r' g' _ _ s
    rfl
  · intro c d h
    exact (h d).mpr rfl
  · intro tag
    exact (richCandidate _).mpr rfl
  · intro h
    have bad : (false, false) = (false, true) := h _ _ (fun _ => Iff.rfl)
    have : false = true := congrArg Prod.snd bad
    cases this
  · intro h
    have bad : true = false := (h false () true () trivial trivial false).mp rfl
    cases bad
  · intro h
    have bad : false = true := h (multipleCandidate false) (multipleCandidate true)
    cases bad

private theorem locusControls : Control.LocusControls := by
  refine ⟨refinedSingleton, ?_, ?_, ?_, ?_⟩
  · intro mode
    exact ⟨richNotSubsingleton, refinedSingleton mode⟩
  · intro mode
    constructor
    · simpa [GroundProfile.withRelations, interpretedProfile] using richNotSubsingleton
    · simpa [GroundProfile.complete, GroundProfile.withRelations, interpretedProfile,
        refined] using refinedSingleton mode
  · intro tag
    simpa [GroundProfile.complete, GroundProfile.withRelations, unresolvedProfile]
      using (richCandidate (false, tag)).mpr rfl
  · simpa [GroundProfile.complete, GroundProfile.withRelations, unresolvedProfile]
      using richNotSubsingleton

end Content

section Tasks

open Control
open TruthCore.Logic.CorrectionCriterion

/-- Existing criterion factorization is applied to both concrete pairs of
equal-data worlds. The positive classifiers use only the declared data. -/
theorem taskControls : Control.TaskControls := by
  have task : ∀ token world approach,
      succeeds (action token approach) approach world ↔ coarseCorrect token world := by
    intro token ⟨site, tag⟩ approach
    cases token <;> cases site <;> cases approach <;>
      simp [Control.succeeds, action, coarseCorrect]
  refine ⟨task, ?_, ?_, ?_, ?_⟩
  · intro token
    refine ⟨(fun evidence : Prop × Prop => evidence.1), ?_⟩
    intro world
    exact task token world true
  · intro token h
    have invariant :=
      (TruthCore.Results.Logic.CorrectionCriterion.characterization.1
        (Bool × Bool) (Prop × Prop) (taskData token) (fineCorrect token)).mp h
    have bad : false = true :=
      ((invariant (token, true) (token, false) rfl).mp ⟨rfl, rfl⟩).2
    cases bad
  · intro token
    refine ⟨(fun evidence : (Prop × Prop) × Bool =>
      evidence.1.1 ∧ evidence.2 = true), ?_⟩
    intro world
    change (succeeds (action token true) true world ∧ world.2 = true) ↔
      (coarseCorrect token world ∧ world.2 = true)
    rw [task token world true]
  · intro token h
    have invariant :=
      (TruthCore.Results.Logic.CorrectionCriterion.characterization.1
        (Bool × Bool) Bool (fun _ => token) (coarseCorrect token)).mp h
    have bad : token = !token :=
      (invariant (token, false) (!token, false) rfl).mp rfl
    cases token <;> cases bad

end Tasks

private theorem groundingLaws : GroundingLaws := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro C p
    by_cases hi : p.intrinsic.Subsingleton
    · exact Or.inl hi
    by_cases hr : p.withRelations.Subsingleton
    · exact Or.inr (Or.inl ⟨hi, hr⟩)
    by_cases hc : p.complete.Subsingleton
    · exact Or.inr (Or.inr (Or.inl ⟨hr, hc⟩))
    · exact Or.inr (Or.inr (Or.inr hc))
  · intro C p hNonselective
    constructor
    · intro h x hx y hy
      obtain ⟨hxr, hxi⟩ := hNonselective x hx
      obtain ⟨hyr, hyi⟩ := hNonselective y hy
      exact h ⟨⟨hx, hxr⟩, hxi⟩ ⟨⟨hy, hyr⟩, hyi⟩
    · intro h x hx y hy
      exact h hx.1.1 hy.1.1
  · intro C G p ActualGround RulesOut actual hCoverage hActual hPlural
    have alternative : ∃ c ∈ p.complete, c ≠ actual := by
      by_contra h
      apply hPlural
      intro x hx y hy
      have hx' : x = actual := by
        by_contra hx'
        exact h ⟨x, hx, hx'⟩
      have hy' : y = actual := by
        by_contra hy'
        exact h ⟨y, hy, hy'⟩
      exact hx'.trans hy'.symm
    obtain ⟨c, hc, hne⟩ := alternative
    exact ⟨c, hne, (hCoverage c).mp hc⟩

theorem groundingAndControls : GroundingAndControls :=
  ⟨groundingLaws, locusControls⟩

private theorem realizationLaws : RealizationLaws := by
  intro W B T Q S C F w Holds Realized map sound
  have forward : ∀ c, (∃ s, Holds c s) →
      ∃ v, F.history.ontic.frame.access w v ∧ Realized c v := by
    rintro c ⟨s, hs⟩
    exact ⟨map s, sound.1 s, sound.2 c s hs⟩
  refine ⟨forward, ?_⟩
  intro coverage c
  constructor
  · exact forward c
  · rintro ⟨v, hv, hRealized⟩
    exact coverage c v hv hRealized

private theorem realizationControls : Control.RealizationControls := by
  dsimp [Control.RealizationControls]
  refine ⟨?_, ?_, ⟨false, trivial⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => trivial, fun _ _ _ => Or.inr rfl⟩
  · intro _ _ _ _
    exact ⟨false, trivial⟩
  · rintro ⟨_, _, hAbsent⟩
    exact hAbsent (Or.inl rfl)
  · intro map hSound
    exact hSound.2 () false trivial (Or.inl rfl)
  · exact ⟨fun _ => trivial, fun _ _ h => h.elim⟩
  · intro hCoverage
    obtain ⟨_, hFalse⟩ := hCoverage () true trivial (Or.inr rfl)
    exact hFalse

theorem realizationAndControls : RealizationAndControls :=
  ⟨realizationLaws, realizationControls⟩

section Source

open TruthCore.Causality
open Control

/-- The same numerical nature supports the stipulated order but not its
reverse. Uniqueness is conditional on the openly supplied constitution rule. -/
theorem normativeControls : Control.NormativeControls := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hGiving, _⟩ :=
    TruthCore.Results.Causality.ImitabilityPlurality.intrinsicGroundingControls
  dsimp only [Control.NormativeControls]
  refine ⟨hGiving, (fun _ _ => Iff.rfl), ?_, ?_, ?_, ?_⟩
  · intro hReverse
    have hWrong := (hReverse SelectionScope.Outcome.c SelectionScope.Outcome.d).2
      (by decide)
    change (2 : Nat) < 1 at hWrong
    exact (by decide : ¬ (2 : Nat) < 1) hWrong
  · decide
  · decide
  · intro G H hG hH x y
    exact (hG x y).trans (hH x y).symm

/-- The new calculation identifies the selected semantic fiber with the
existing recipient uptake. Production, cognition of the effect, and source
eminence are reused; actual uptake by the source remains a separate slot. -/
theorem sourceControls : Control.SourceControls := by
  intro mode noesis
  obtain ⟨_, hNoncognitive, hCognitive, _⟩ :=
    TruthCore.Results.Causality.ImitabilityPlurality.intrinsicGroundingControls
  have hAccount : ImitabilityPlurality.PositiveControl.SourceBasedAccount noesis
      ImitabilityPlurality.PositiveControl.values := by
    cases noesis
    · exact hNoncognitive
    · exact hCognitive
  obtain ⟨_, _, _, _, hKnows, hProduces, hIntrinsic⟩ :=
    SourceIntellectControls.ContentSelection.selectedContentProfiles
      mode false True True (noesis = true)
  dsimp only
  refine ⟨hAccount, ?_, ?_, ⟨rfl, rfl, rfl⟩,
    hProduces.mpr trivial, hIntrinsic.mpr ⟨trivial, trivial⟩, hKnows, ?_⟩
  · rw [refinedSingleton]
    exact Set.subsingleton_singleton
  · intro c
    rw [SourceIntellectControls.ContentSelection.recipientContent,
      refinedSingleton]
    simp
  · intro c h
    exact (SourceIntellectControls.ContentSelection.sourceContent c).mp h |>.1

end Source

end TruthCore.Results.Causality.SemanticGrounding
