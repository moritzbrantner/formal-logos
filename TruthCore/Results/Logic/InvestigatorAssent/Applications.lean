module

public import TruthCore.Results.Logic.InvestigatorAssent.Solution
public import TruthCore.Results.Explanation.InquiryPresence.Applications
public import TruthCore.Results.Explanation.AncestryEvidence.Applications
public import TruthCore.Results.Explanation.ExistenceDesignation.Solution

/-!
One investigator, one set of interpretations and the same premises at each
stage. The worlds inside an interpretation describe metaphysical possibility.
The distribution over interpretations describes the investigator's evidence.
The first two decisions do not need that distribution.
-/

@[expose] public section

namespace TruthCore.Results.Logic.InvestigatorAssent

open MeasureTheory Set
open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.ContingentBeingNode (EveryActualConcreteNecessaryAt)
open TruthCore.Causality.ConcreteExistentialSupply (ActualConcreteSupply)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Case.Catholicism (GodExists)
open TruthCore.Explanation.ContributionDescent (DeterminationAt)
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)
open TruthCore.Explanation.ExistenceDesignation (tagged taggedHolds tag)
open TruthCore.Explanation.ExistencePSR (ExistenceFact)
open TruthCore.Explanation.InquiryPresence (AssentRequired)
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Explanation.PSRStrength (Coherent)
open TruthCore.German.Kant.CosmologicalInference (Ontic)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.AssertionRetorsion (OccurringThoughtIsRepresentedAsExisting)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Logic.CogitoEsse (profile)
open TruthCore.Logic.ContrastiveWorldview (Comparison posteriorW)
open TruthCore.Logic.EpistemicAuthority
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.InvestigatorAssent
open TruthCore.Results.Explanation

/-- For any given full-support assessment, the rule with two unweighted
accuracy aims selects assent alone exactly when assent wins for every
allowed cost of suspension. A single live counterexample blocks this
robust conclusion, even if it is too unlikely to change today's answer. -/
theorem stableAnswer {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (weight : ∀ s, 0 < μ.real {s}) (actual : Ω) (p : Ω → Prop) :
    AssentRequired univ p ↔ ∀ k : ℝ, 0 < k → k ≤ 1/2 → Wins (μ.real {s | p s}) k := by
  rw [InquiryPresence.inquiry.1 Ω univ p ⟨actual, mem_univ _⟩]
  constructor
  · intro yes k hk cap
    apply wins cap
    rw [eq_univ_of_forall (fun s => show s ∈ {s | p s} from yes s (mem_univ _)),
      probReal_univ, sub_self]
    exact hk
  · intro all s _
    let k : ℝ := min (μ.real {s} / 2) (1/2)
    have small : k < μ.real {s} :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self (weight s))
    have win := (all k (lt_min (half_pos (weight s)) (by norm_num)) (min_le_right _ _)).2
    have core : s ∈ TruthCore.Logic.ThresholdBelief.HeavyCore μ (1-k) := by
      change 1 - (1-k) < μ.real {s}
      linarith
    apply (ThresholdBelief.coreMembership μ (1-k) s).mp core {s | p s}
    unfold TruthCore.Logic.ThresholdBelief.Accepted
    norm_num [TruthCore.Logic.EpistemicAccuracy.error] at win
    linarith

/-- If both answers have a live witness, an investigator can strictly
prefer suspension, even at the same weights that justified answering at
a higher cost. No independence or symmetry of those weights is needed. -/
theorem cheapSuspension {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → Prop) (x y : Ω) (yes : p x) (no : ¬ p y)
    (hx : 0 < μ.real {x}) (hy : 0 < μ.real {y}) :
    0 < min (μ.real {x}) (μ.real {y}) ∧ ∀ k : ℝ, 0 < k → k < min (μ.real {x}) (μ.real {y}) →
      let q := μ.real {s | p s}
      k < TruthCore.Logic.EpistemicAccuracy.error q 1 ∧
        k < TruthCore.Logic.EpistemicAccuracy.error q 0 := by
  refine ⟨lt_min hx hy, ?_⟩
  intro k _ h q
  have a : μ.real {x} ≤ q := measureReal_mono (singleton_subset_iff.mpr yes)
  have b := measureReal_mono (μ := μ)
    (show {y} ⊆ {s | p s}ᶜ from singleton_subset_iff.mpr no)
  rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ] at b
  norm_num [TruthCore.Logic.EpistemicAccuracy.error]
  exact ⟨lt_of_lt_of_le (lt_min_iff.mp h).2 b, lt_of_lt_of_le (lt_min_iff.mp h).1 a⟩

open TruthCore.Logic.InvestigatorAssent.Control (events question)

/-- Two assignments with a common root. The full causal premise is
precisely the one whose favorable verdict cannot withstand every price
under any positive weights. The conclusion varies with it in this test. -/
theorem scopeTest (μ : Measure Bool) [IsProbabilityMeasure μ]
    (weight : ∀ b, 0 < μ.real {b}) :
    (∀ i, (∀ k : ℝ, 0 < k → k ≤ 1/2 → Wins (μ.real (events i)) k) ↔ i ≠ 3) ∧
    (∀ k : ℝ, 0 < k → k < min (μ.real {true}) (μ.real {false}) →
      k < TruthCore.Logic.EpistemicAccuracy.error (μ.real question) 1 ∧
      k < TruthCore.Logic.EpistemicAccuracy.error (μ.real question) 0) := by
  obtain ⟨single, inputs, _⟩ := tests
  constructor
  · intro i
    have result := stableAnswer μ weight true (fun s => s ∈ events i)
    rw [InquiryPresence.inquiry.1 Bool univ _ Set.univ_nonempty] at result
    simp only [ofPred_mem_eq] at result
    rw [← result, inputs i, single]
    by_cases h : i = 3 <;> simp [h]
  · exact (cheapSuspension μ (fun b => b ∈ question) true false
      (by rw [single]; simp) (by rw [single]; simp) (weight true) (weight false)).2

/-- All the surviving interpretations retain the performance. Coherence
concerns the proposed tags, not an arbitrary pre-existing fact table.
The later conclusions each state the extra evidence or bridges they use.
No step infers truth from the investigator's having a reason. -/
theorem stages {Ω E W B V T R F : Type}
    (actual : Ω) (occurs performs : Ω → E → Prop)
    (o : Ω → Ontic W B) (w : Ω → W) (g : Ω → W → B → B → Prop)
    (G : Ω → GradesFrame V B T R) (rep : Ω → E → B) (holds : Ω → W → F → Prop)
    (why : Ω → W → (ExistenceFact B ⊕ F) → (ExistenceFact B ⊕ F) → Prop)
    (retained : ∀ s, ∃ e, performs s e)
    (counts : ∀ s e, performs s e → occurs s e)
    (represented : ∀ s, OccurringThoughtIsRepresentedAsExisting (occurs s)
      ((o s).ExistsAt (w s)) (rep s))
    (contract : ∀ s, ExistingInActAt (o s) (G s).InAct (G s).esse (w s)) :
    let m := fun s => profile (o s) (g s) (G s).InAct (G s).esse
    let A := fun s => tagged (m s) (holds s) (why s)
    let pop := fun s => InhabitedConcreteAt (o s) (m s).concrete (w s)
    let H := {s | ContingentExistenceHasAncestor (m s) (taggedHolds (m s) (holds s))
      tag (why s) (w s)}
    AssentRequired univ pop ∧ AssentRequired univ (fun s => Coherent (A s)) ∧
    ∀ [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℝ) (c : Comparison)
      (f : Frame) (a : f.Agent) (r : f.Consideration) (aims : f.Preference → Prop)
      (code : Set Ω → f.Content),
      0 < k → k ≤ 1/2 → Standard μ k f a r aims code actual →
      OrdinaryDefinition f → GoalRelativeForce f aims →
      ForBelief f a r code {s | pop s} ∧ ForBelief f a r code {s | Coherent (A s)} ∧
      (μ.real H = (posteriorW c : ℝ) → 1 - k < (posteriorW c : ℝ) →
       ForBelief f a r code H ∧
       (ExcludedMiddle → (∀ s ∈ H, DeterminationAt (A s) (w s) (m s).concrete) →
        ForBelief f a r code {s | NecessaryConcreteAt (m s) (w s)} ∧
        ((∀ s ∈ H, NecessarySupportHasReasonPath (m s) (w s) tag (why s)) →
         (∀ s ∈ H, pop s → EveryActualConcreteNecessaryAt (m s) (w s) →
           ActualConcreteSupply (m s) (w s)) →
         ∀ (part : Ω → B → B → Prop) (name : Ω → B → Prop),
           (∀ i : Fin 11, i ≠ 0 → H ⊆ inputs m w G part name i) →
           Verdict μ k f a r code actual (inputs m w G part name)
             {s | GodExists (name s)}))) := by
  intro m A pop H
  have ne : (univ : Set Ω).Nonempty := ⟨actual, mem_univ _⟩
  have live : {s | ∃ e, performs s e} = univ := eq_univ_of_forall retained
  have existsReason := (InquiryPresence.inquiry.2.2 Ω E occurs performs actual
    (retained actual) counts).2.2 B (fun s => (o s).ExistsAt (w s)) rep
      (fun s _ => represented s)
  rw [live] at existsReason
  have accepted : AssentRequired univ pop :=
    (InquiryPresence.population Ω W B Unit univ o g
      (fun s x _ => (G s).InAct x (G s).esse) () w ne existsReason
      (fun s _ => contract s)).1
  have present (s : Ω) : pop s :=
    (InquiryPresence.inquiry.1 Ω univ pop ne).mp accepted s (mem_univ _)
  have faithful (s : Ω) : Coherent (A s) :=
    ExistenceDesignation.taggedCoherent (m s) (holds s) (why s)
  refine ⟨accepted, (InquiryPresence.inquiry.1 Ω univ _ ne).mpr (fun s _ => faithful s), ?_⟩
  intro inst meas single μ prob k c f a r aims code hk cap std ord goal
  have sure (D : Set Ω) (d : ∀ s, s ∈ D) : ForBelief f a r code D := by
    apply reason std ord goal D
    apply wins cap
    rw [eq_univ_of_forall d, probReal_univ, sub_self]
    exact hk
  refine ⟨sure _ present, sure _ faithful, ?_⟩
  intro calibration threshold
  have win : Wins (μ.real H) k := by
    rw [calibration]
    exact (AncestryEvidence.answerCosts c k cap).1.mpr threshold
  refine ⟨reason std ord goal H win, ?_⟩
  intro em det
  have sufficient : H ⊆ {s | NecessaryConcreteAt (m s) (w s)} := by
    intro s hs
    exact InquiryPresence.fromPresence (m s) (taggedHolds (m s) (holds s)) tag (why s)
      (w s) (present s) em (faithful s) (det s hs) hs
  have margin : 1 - μ.real H < k := by rw [calibration]; linarith
  refine ⟨reason std ord goal _ (wins cap
    (lt_of_le_of_lt (sub_le_sub_left (measureReal_mono (μ := μ) sufficient) 1) margin)), ?_⟩
  intro path supply part name rest
  have all (i : Fin 11) : H ⊆ inputs m w G part name i := by
    by_cases h : i = 0
    · subst i
      intro s hs
      exact (InquiryPresence.roots.1 W B (ExistenceFact B ⊕ F) (m s) (w s) (taggedHolds (m s) (holds s)) tag
        (why s) em (faithful s) (det s hs) hs (path s hs)).1.mpr (supply s hs (present s))
    · exact rest i h
  apply assent m w G part name μ k H f a r aims code actual _ std ord goal
  refine ⟨prob, hk, cap, ?_⟩
  have zero (i : Fin 11) : 1 - μ.real (inputs m w G part name i ∪ Hᶜ) = 0 := by
    have top : inputs m w G part name i ∪ Hᶜ = univ := by
      apply eq_univ_of_forall
      intro s
      by_cases h : s ∈ H
      · exact Or.inl (all i h)
      · exact Or.inr h
    rw [top, probReal_univ, sub_self]
  simpa only [zero, Finset.sum_const_zero, add_zero] using margin

open TruthCore.Explanation.AncestryEvidence.Example (comparison)
open TruthCore.Logic.EpistemicAccuracy (error)

/-- Holding the cost of suspension fixed, vary the sampling design
then the prior. These are three tests of the rule, not empirical odds. -/
theorem threeAnswers :
    let narrow : ℝ := posteriorW (comparison false)
    let wide : ℝ := posteriorW (comparison true)
    let skeptical : Comparison := { comparison true with
      prior := 1/10, prior_pos := by norm_num, prior_lt_one := by norm_num }
    let low : ℝ := posteriorW skeptical
    (1/3 < error narrow 1 ∧ 1/3 < error narrow 0) ∧
    Wins wide (1/3) ∧ 1 - 1/3 < wide ∧
    (error low 0 < error low 1 ∧ error low 0 < 1/3) := by
  intro narrow wide skeptical low
  obtain ⟨eqs, yes, _, _, no, _⟩ := AncestryEvidence.workedCosts (1/3) (by norm_num)
  have win : Wins wide (1/3) := yes.mpr (by norm_num)
  refine ⟨?_, win, (AncestryEvidence.answerCosts (comparison true) (1/3)
    (by norm_num)).1.mp win, no.mpr (by norm_num)⟩
  unfold narrow
  rw [eqs.1, eqs.2]
  norm_num

open TruthCore.Logic.ParetoDominance
open TruthCore.Explanation.AbstractValueFoundation (arenaOn)

/-- A proposed record answers positive and negative existence questions
about each particular bearer. Score only the answers matching the ontology,
without credit for silence. No ordering of the bearers or worlds enters. -/
def correctAnswers {W B : Type} (o : Ontic W B) (report : W → B → Prop) :
    Set (W × B × Bool) :=
  {z | match z.2.2 with
    | true => report z.1 z.2.1 ∧ o.ExistsAt z.1 z.2.1
    | false => ¬ report z.1 z.2.1 ∧ ¬ o.ExistsAt z.1 z.2.1}

/-- Choosing a designation scheme is different from judging whether an
unknown table happens to implement it. Every failure of coherence costs
at least one correct answer. This compares semantics, not data collection. -/
theorem preferFaithful {W B F : Type}
    (m : TruthCore.Causality.BruteFoundationBoundary.Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) :
    let A := arenaOn m holds exist explains
    let T := tagged m holds (TruthCore.Explanation.ExistenceDesignation.retain explains)
    let given := correctAnswers m.ontic (fun w x => A.holds w (A.exist x))
    let fixed := correctAnswers m.ontic (fun w x => T.holds w (T.exist x))
    (¬ Coherent A ↔ StrictlyDominates fixed given) ∧
    (¬ Coherent A → ∀ {R : Type} [Preorder R] (rank : Set (W × B × Bool) → R),
       StrictRanking rank → rank given < rank fixed) := by
  intro A T given fixed
  have gold : Coherent T := ExistenceDesignation.taggedCoherent _ _ _
  have subset : given ⊆ fixed := by
    rintro ⟨w, x, b⟩ h
    cases b
    · exact ⟨(gold w x).not.mpr h.2, h.2⟩
    · exact ⟨(gold w x).mpr h.2, h.2⟩
  have back : fixed ⊆ given ↔ Coherent A := by
    constructor
    · intro sub w x
      constructor
      · intro recorded
        by_contra absent
        have h : (w, x, false) ∈ fixed := ⟨(gold w x).not.mpr absent, absent⟩
        exact (sub h).1 recorded
      · intro present
        have h : (w, x, true) ∈ fixed := ⟨(gold w x).mpr present, present⟩
        exact (sub h).1
    · rintro coh ⟨w, x, b⟩ h
      cases b
      · exact ⟨(coh w x).not.mpr h.2, h.2⟩
      · exact ⟨(coh w x).mpr h.2, h.2⟩
  have result : ¬ Coherent A ↔ StrictlyDominates fixed given :=
    ⟨fun h => ⟨subset, fun rev => h (back.mp rev)⟩, fun h c => h.2 (back.mpr c)⟩
  exact ⟨result, fun h _ _ _ mono => rank_lt_of_dominates mono (result.mp h)⟩

open TruthCore.Explanation.ExistenceDesignation.Example (correct wrong)

/-- A survey here, even with no mistakes here, cannot choose between
the two proposed meanings. Both assignments are still available. -/
theorem localAgreement :
    let table := fun b : Bool => if b then correct else wrong
    (∀ b x, (table b).holds false ((table b).exist x) ↔
      (table b).ontic.ExistsAt false x) ∧
    ∀ a, TruthCore.Explanation.InquiryPresence.Permitted univ
      (fun b => Coherent (table b)) a := by
  intro table
  obtain ⟨yes, no, here, _⟩ := ExistenceDesignation.checks
  constructor
  · intro b x
    cases b
    · exact here x
    · exact yes false x
  · exact InquiryPresence.inquiry.2.1 Bool univ (fun b => Coherent (table b))
      ⟨true, mem_univ _, yes⟩ ⟨false, mem_univ _, no⟩

end TruthCore.Results.Logic.InvestigatorAssent
