module

public import TruthCore.Explanation.NextValueExposure
public import TruthCore.Results.Explanation.AdjacentPairContainment.Solution
public import TruthCore.Results.Explanation.NoFoundationLawChaos.Solution

/-! #2103 slice 1: the #1808 stance discipline from populated one-step
recombination, without #1874's prefix closure. The proof composes
`recombinationFork` (populated one-step extension gives finite richness),
`exposureCertificate` (finite richness gives adjacent-pair and then one-bit
richness) and `Norm.selfApplication`, the step #1808's `internalDiscipline`
uses, now with the two opposite next values supplied by the selector instead
of the fixed histories `on` and `delayedFailure (n+1)`. -/

@[expose] public section

namespace TruthCore.Results.Explanation.NextValueExposure

open TruthCore.Modern.Hume.Induction (Trace delayedFailure)
open TruthCore.Epistemology.UltimateExplanation (on Cell openFuture Follows payoff Action)
open TruthCore.Epistemology.NoFoundationPractice
open TruthCore.Explanation.NoFoundationLawChaos
open TruthCore.Explanation.AdjacentPairContainment
open TruthCore.Explanation.NextValueExposure
open TruthCore.Results.Explanation.NoFoundationLawChaos.Adapters (selectorStance)
open TruthCore.Logic.SelfApplication

/-- With both next values admitted, every particular strict claim fails the
stance's own strict standard. The forecast half reuses `exposureCertificate`;
the policy half (the three-action payoff menu) is new. -/
private theorem strict_fails (allowed : Trace → Prop) (entitled : Claim → Prop)
    (rich : NextValueRich allowed) (c : Claim) :
    ¬ (strictNorm (selectorStance allowed entitled)).standard c := by
  cases c with
  | scientific method n =>
    -- The forecast half is #1927's `BitRich ↔ ForecastObstruction`
    -- (`exposureCertificate`, conjunct 2) at k = n+1, for the constant
    -- record-only estimator that returns the method's value on the record.
    intro guarantee
    exact (TruthCore.Results.Explanation.AdjacentPairContainment.exposureCertificate.2.1
      allowed n (n+1)).1 (rich n) (fun _ => method on n) (fun _ _ _ => rfl)
      (fun f hf => guarantee f hf)
  | practical policy n =>
    intro guarantee
    cases h : policy on n with
    | safe =>
      obtain ⟨f, hf, _⟩ := rich n true
      have := guarantee f hf
      simp [h, payoff] at this
    | betTrue =>
      obtain ⟨f, hf, hfv⟩ := rich n false
      have := guarantee f hf
      simp [h, hfv, payoff] at this
    | betFalse =>
      obtain ⟨f, hf, hfv⟩ := rich n true
      have := guarantee f hf
      simp [h, hfv, payoff] at this

/-- Next-value richness gives #1808's discipline for the selector stance. -/
theorem discipline_of_nextValue (allowed : Trace → Prop)
    (rich : NextValueRich allowed) (entitled : Claim → Prop) :
    SelectorStanceDiscipline allowed entitled := by
  constructor
  · intro own c
    exact (Norm.selfApplication
      (N := strictNorm (selectorStance allowed entitled))
      (Acceptable := (selectorStance allowed entitled).entitled) (self := c)
      trivial (strict_fails allowed entitled rich c)).1 own
  · rintro ⟨c, endorsed⟩ own
    exact strict_fails allowed entitled rich c (own c trivial endorsed)

/-- Populated one-step recombination at every cutoff gives next-value
richness, through #1874's finite richness and #1927's pair richness. -/
theorem nextValue_of_recombination (allowed : Trace → Prop)
    (populated : PopulatedAtEveryCutoff allowed)
    (step : OneStepRichAtEveryCutoff allowed) : NextValueRich allowed := by
  intro n
  have cert := TruthCore.Results.Explanation.AdjacentPairContainment.exposureCertificate
  exact cert.2.2.2.1 allowed n (cert.2.2.2.2 allowed n (populated n) (step n))
    (n+1) (Nat.le_refl _)

/-- Registered step 1: next-value richness gives the #1808 stance discipline
for every supplied entitlement predicate. -/
theorem disciplineFromNextValue (allowed : Trace → Prop)
    (entitled : Claim → Prop) (rich : NextValueRich allowed) :
    SelectorStanceDiscipline allowed entitled :=
  discipline_of_nextValue allowed rich entitled

/-- Registered step 2: population and one-step recombination at every cutoff
give next-value richness. Prefix closure is not used. -/
theorem nextValueFromRecombination (allowed : Trace → Prop)
    (populated : PopulatedAtEveryCutoff allowed)
    (step : OneStepRichAtEveryCutoff allowed) : NextValueRich allowed :=
  nextValue_of_recombination allowed populated step

private theorem prefix_admitted (n : Nat) (f : Trace)
    (hpre : ∀ i, i < n+1 → f i = true) :
    Cell (openFuture n) on n f := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact hpre 0 (Nat.succ_pos _)
  · intro t ht
    rw [hpre t (by omega), hpre (t+1) (by omega)]
  · intro i hi
    exact hpre i hi

/-- A history true through `n` and false afterwards is not `on`. -/
private theorem cut_admitted (n : Nat) :
    Admitted notOnClass n (delayedFailure (n+1)) := by
  refine ⟨prefix_admitted n _ ?_, ?_⟩
  · intro i hi
    simp [delayedFailure, hi]
  · intro h
    have := congrFun h (n+1)
    simp [delayedFailure, on] at this

private theorem notOn_step (n : Nat) : OneStepRich notOnClass n := by
  intro m f b hm hf
  refine ⟨fun t => if t ≤ m then f t else if t = m+1 then b else false,
    ⟨prefix_admitted n _ ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    have : i ≤ m := by omega
    simp only [this, ↓reduceIte]
    exact hf.1.2 i hi
  · intro h
    have := congrFun h (m+2)
    have hm2 : ¬ (m+2 ≤ m) := by omega
    simp [on, hm2] at this
  · intro t ht
    simp [ht]
  · simp

private theorem single_rich (n : Nat) (b : Bool) :
    ∃ f, Admitted singleFailureClass n f ∧ f (n+1) = b := by
  cases b with
  | true =>
    refine ⟨on, ⟨prefix_admitted n _ (fun _ _ => rfl), Or.inl rfl⟩, rfl⟩
  | false =>
    refine ⟨delayedFailure (n+1),
      ⟨prefix_admitted n _ ?_, Or.inr ⟨n, rfl⟩⟩, ?_⟩
    · intro i hi
      simp [delayedFailure, hi]
    · simp [delayedFailure]

/-- After a failure, #1808's selector admits no return to truth. -/
private theorem single_not_step (n : Nat) : ¬ OneStepRich singleFailureClass n := by
  intro step
  obtain ⟨f, hf, hfv⟩ := single_rich n false
  obtain ⟨g, hg, hagree, hgv⟩ := step (n+1) f true (by omega) hf
  have hg1 : g (n+1) = false := (hagree (n+1) (Nat.le_refl _)).trans hfv
  rcases hg.2 with rfl | ⟨k, rfl⟩
  · simp [on] at hg1
  · simp only [delayedFailure] at hg1 hgv
    split at hg1
    · simp at hg1
    · split at hgv
      · omega
      · simp at hgv

/-- Converse of step 1: if the discipline holds for every entitlement
predicate, both next values are admitted at every cutoff. Entitle the single
forecast that predicts the missing value; the discipline then forces that
forecast to be unentitled, a contradiction unless the missing value occurs. -/
private theorem nextValue_of_discipline (allowed : Trace → Prop)
    (h : ∀ entitled, SelectorStanceDiscipline allowed entitled) :
    NextValueRich allowed := by
  intro n b
  by_contra missing
  let c : Claim := .scientific (fun _ _ => !b) n
  apply (h (· = c)).1 ?_ c rfl
  intro c' _ hc'
  subst hc'
  intro f hf
  have hne : f (n+1) ≠ b := fun hfb => missing ⟨f, hf, hfb⟩
  show (!b) = f (n+1)
  cases b <;> cases hfv : f (n+1) <;> simp_all

/-- Each finite
prefix of `on` through the record is matched by an admitted `delayedFailure`,
yet `on` itself is excluded. So the not-on selector is not prefix-closed. -/
private theorem notOn_not_prefixClosed (n : Nat) : ¬ PrefixClosed notOnClass n := by
  intro closed
  apply closed on (prefix_admitted n on (fun _ _ => rfl)) ?_ rfl
  intro m
  refine ⟨delayedFailure (max m n + 1), ?_, ?_⟩
  · refine ⟨prefix_admitted n _ ?_, ?_⟩
    · intro i hi
      have : i < max m n + 1 := by omega
      simp [delayedFailure, this]
    · intro hon
      have := congrFun hon (max m n + 1)
      simp [delayedFailure, on] at this
  · intro t ht
    have : t < max m n + 1 := by omega
    simp [delayedFailure, on, this]

/-- Next-value richness gives both values at every later coordinate: the
witness for `k` comes from cutoff `k-1` and is admitted at every earlier
cutoff, because admission at a cutoff only fixes the record through it. -/
private theorem nextValue_later (allowed : Trace → Prop) (rich : NextValueRich allowed)
    (n k : Nat) (hk : n+1 ≤ k) : BitRich allowed n k := by
  intro b
  obtain ⟨f, hf, hfv⟩ := rich (k-1) b
  refine ⟨f, ⟨prefix_admitted n f (fun i hi => hf.1.2 i (by omega)), hf.2⟩, ?_⟩
  have : k - 1 + 1 = k := by omega
  rw [this] at hfv
  exact hfv

/-- After cutoff 0 the single-failure selector never returns to truth, so the
pair false, true at times 1 and 2 is not admitted. -/
private theorem single_not_pair : ¬ AdjacentPairRich singleFailureClass 0 := by
  intro pair
  obtain ⟨f, hf, h1, h2⟩ := pair 1 false true (by omega)
  rcases hf.2 with rfl | ⟨k, rfl⟩
  · simp [on] at h1
  · simp only [delayedFailure] at h1 h2
    split at h1
    · simp at h1
    · split at h2
      · omega
      · simp at h2

theorem controls : Controls := by
  refine ⟨discipline_of_nextValue, nextValue_of_recombination,
    ⟨?_, notOn_step, ?_, ?_, notOn_not_prefixClosed⟩,
    ⟨fun n b => single_rich n b, ?_, single_not_step⟩,
    ⟨?_, ?_⟩, fun allowed => ⟨fun rich entitled => discipline_of_nextValue allowed rich entitled,
      nextValue_of_discipline allowed⟩, nextValue_later, single_not_pair⟩
  · exact fun n => ⟨_, cut_admitted n⟩
  · intro entitled both
    exact (both 0).1.2 rfl
  · intro n whole
    apply (whole (fun _ => true)).2
    funext t
    show (if t < n+1 then true else true) = true
    split <;> rfl
  · exact fun entitled => discipline_of_nextValue singleFailureClass
      (fun n b => single_rich n b) entitled
  · exact fun n => (TruthCore.Results.Explanation.NoFoundationLawChaos.recombinationFork.2.2.2.2.1 n).1
  · exact fun n => (TruthCore.Results.Explanation.NoFoundationLawChaos.recombinationFork.2.2.2.2.1 n).2.1

end TruthCore.Results.Explanation.NextValueExposure
