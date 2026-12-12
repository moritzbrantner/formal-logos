module

public import TruthCore.Logic.AncestryTransfer
public import TruthCore.Results.Logic.InvestigatorAssent.Applications
public import TruthCore.Results.Explanation.ContributionDescent.Solution
public import TruthCore.Results.Causality.ConcreteExistentialSupply.Solution
import Mathlib.Tactic.FinCases

/-! Analyst controls for #143. The same row fixes both the graph tested by
the search and the interpretation of the mediated argument. -/
@[expose] public section

namespace TruthCore.Results.Logic.AncestryTransfer
open TruthCore.Logic.AncestryTransfer

open MeasureTheory Set
open TruthCore.Case.Catholicism (GodExists)
open TruthCore.Causality.RetainedGround.Model (Role fork link present)
open TruthCore.Causality.RetainedGround.Model.Role
open TruthCore.Causality.DirectRootSupply.Control (frame part)
open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)
open TruthCore.Causality.ConcreteExistentialSupply (ActualConcreteSupply)
open TruthCore.Explanation.AncestryEvidence
open TruthCore.Explanation.ContributionDescent (graph DeterminationAt)
open TruthCore.Explanation.ExistenceDesignation (tagged tag transfer forget)
open TruthCore.Explanation.PSRStrength (Coherent Contingent)
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Logic.ContrastiveWorldview
open TruthCore.Logic.EpistemicAccuracy (error)
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.EpistemicAuthority
open TruthCore.Logic.InvestigatorAssent
open TruthCore.Logic.ThresholdBelief (skew)
open TruthCore.Results.Explanation

private theorem actual (x : Role) : fork.ontic.ExistsAt none x := by
  cases x
  · trivial
  · exact Or.inl rfl
  · trivial

private theorem concrete (s : Row) (x : Role) : (model s).concrete x := by
  cases s <;> exact Or.inl rfl

private theorem contingent (s : Row) : Contingent (facts s) none (tag target) :=
  ⟨actual target, some true, trivial, by
    change ¬ present (some true) (middle false)
    simp [present]⟩

private theorem ancestor (s : Row) (x : Role) (hx : Contingent (facts s) none (tag x))
    (ok : s = none → x ≠ target) :
    ∃ y, (graph (facts s) none (model s).concrete).edge y x := by
  obtain ⟨_, v, _, hn⟩ := hx
  change ¬ present v x at hn
  cases x with
  | source | recipient => exact (hn trivial).elim
  | middle b =>
    refine ⟨source, .single ?_, Or.inl (concrete _ _)⟩
    have e : fork.grounds none source (middle b) := ⟨trivial, Or.inl rfl, trivial⟩
    cases s
    · exact ⟨e, ok rfl⟩
    · exact e

private theorem positive (b : Bool) : some b ∈ H :=
  fun x hx => ancestor (some b) x hx (by simp)

private theorem gap : OneBrute (facts none) none (model none).concrete target := by
  refine ⟨⟨contingent _, ?_⟩, fun x h => ancestor none x h.2 (fun _ => h.1)⟩
  rintro ⟨_, h⟩
  exact h.2 rfl

private theorem missed : ¬ Covered (facts none) none (model none).concrete (panel ()) :=
  fun h => (AncestryEvidence.covered_iff gap (s := panel ())
    (by rintro x (rfl : x = target); exact contingent _)).mp h rfl

private theorem denied : none ∉ H := fun h =>
  missed (by rintro x (rfl : x = target); exact h _ (contingent _))

private theorem ancestry : H = {none}ᶜ := by
  ext s
  cases s with
  | none => exact iff_of_false denied (by simp)
  | some b => exact iff_of_true (positive b) (by simp)

private theorem likelihoods (c : Comparison) :
    (∀ b, report c (some b) = c.likelihoodW) ∧ report c none = c.likelihoodV := by
  classical
  constructor
  · intro b
    have hit : Covered (facts (some b)) none (model (some b)).concrete (panel ()) := by
      rintro x (rfl : x = target)
      exact positive b _ (contingent _)
    simp [report, likelihood, hit]
  · simp [report, likelihood, missed]

/-- The source belongs to every solution of the transmission equation.
Its contribution reaches the tested target in both accounts with ancestry. -/
private theorem determined (b : Bool) :
    DeterminationAt (facts (some b)) none (model (some b)).concrete := by
  let G := graph (facts (some b)) none (model (some b)).concrete
  have root : G.Source source := by
    have no (x : Role) : ¬ fork.grounds none x source := by
      intro hx
      have impossible : link x source := hx.2.2
      cases x <;> exact impossible
    rintro ⟨y, path, _⟩
    cases path with
    | single e => exact no y e
    | tail _ e => exact no (forget id _) e
  have edge : G.edge source target :=
    ⟨.single ⟨trivial, Or.inl rfl, trivial⟩, Or.inl (concrete _ _)⟩
  intro _
  refine ⟨target, contingent _, fun y _ => actual y, ?_⟩
  intro S fixed
  have src : source ∈ S := by rw [← fixed]; exact Or.inl root
  rw [← fixed]
  exact Or.inr ⟨source, edge, src⟩

private theorem path (s : Row) :
    NecessarySupportHasReasonPath (model s) none tag (why s) :=
  fun _ _ _ ⟨y, hy⟩ => ⟨y, hy, .single hy.2.2⟩

private theorem supply (s : Row) : ActualConcreteSupply (model s) none := by
  apply (TruthCore.Results.Causality.ConcreteExistentialSupply.supplyRootEquivalence
    _ _ _ _).mpr
  refine ⟨source, ⟨concrete _ _, actual _⟩, ?_⟩
  intro y h
  have bad : link y source := by
    cases s
    · exact h.2.2.1.2.2
    · exact h.2.2.2.2
  cases y <;> exact bad

private theorem same (b : Bool) : model (some b) = fork := by
  have h : (model (some b)).concrete = fork.concrete :=
    funext fun x => propext (iff_of_true (concrete _ x) trivial)
  exact congrArg (fun p => TruthCore.Causality.BruteFoundationBoundary.Profile.mk
    fork.ontic p fork.grounds) h

private theorem question : C = {some true} := by
  have q := InvestigatorAssent.tests.1
  ext s
  change s.getD false ∈ Control.question ↔ _
  rw [q]
  cases s <;> simp

/-- Transport the existing control on all eleven inputs along the equality
of profiles. In particular the naming conditional holds in both rows. -/
private theorem rest (b : Bool) (i : Fin 11) : some b ∈ A i ↔ i ≠ 3 ∨ b = true := by
  have ev : some b ∈ A i ↔ b ∈ Control.events i := by
    fin_cases i <;> try rfl
    · change TruthCore.Causality.NecessaryConcreteRouteBridge.NecessaryActualRootAt
        (model (some b)) none ↔ _
      rw [same]
      rfl
    · change TruthCore.Causality.NecessaryConcreteRouteBridge.SimplyPriorIsActualConcreteGround
        (model (some b)) none (frame b false).PriorSimply ↔ _
      rw [same]
      rfl
    · change TruthCore.Causality.DirectRootSupply.EsseCauseHasPath
        (model (some b)) none (frame b false) ↔ _
      rw [same]
      rfl
  rw [ev, InvestigatorAssent.tests.2.1 i, InvestigatorAssent.tests.1]
  split <;> simp_all

private theorem masses (q t : ℝ) (hq : 0 < q) (hq' : q < 1) (ht : 0 < t) (ht' : t < 1) :
    let μ := weights q t
    IsProbabilityMeasure μ ∧ μ.real H = q ∧ μ.real C = q*t ∧
    μ.real {none} = 1-q ∧ μ.real {some false} = q*(1-t) ∧ μ.real {some true} = q*t := by
  intro μ
  have a := (mul_pos hq ht).le
  have b := (mul_pos hq (sub_pos.mpr ht')).le
  have d := (sub_pos.mpr hq').le
  have prob : IsProbabilityMeasure μ := by
    constructor
    simp [μ, weights, Measure.add_apply, Measure.smul_apply, ← ENNReal.ofReal_add a b,
      ← ENNReal.ofReal_add (add_nonneg a b) d, show q*t + q*(1-t) + (1-q) = 1 by ring]
  have n : μ.real {none} = 1-q := by
    simp [μ, weights, Measure.real, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply', ENNReal.toReal_ofReal d]
  have u : μ.real {some true} = q*t := by
    simp [μ, weights, Measure.real, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply', ENNReal.toReal_ofReal a]
  have v : μ.real {some false} = q*(1-t) := by
    simp [μ, weights, Measure.real, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply', ENNReal.toReal_ofReal b]
  let := prob
  refine ⟨prob, ?_, by rw [question, u], n, v, u⟩
  rw [ancestry, measureReal_compl (measurableSet_singleton _), probReal_univ, n]
  ring

/-- No independence of ancestry and GOD_4 existence is assumed. The two
ancestry rows share reporting chances by construction. Check each posterior against
the prior times the panel likelihood divided by the common normalizer. -/
private theorem update (c : Comparison) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    let q : ℝ := posteriorW c
    let π := weights c.prior t
    let μ := weights q t
    IsProbabilityMeasure π ∧ IsProbabilityMeasure μ ∧
    (∀ s, 0 < μ.real {s} ∧
      μ.real {s} = π.real {s} * (report c s : ℝ) / (normalizer c : ℝ)) ∧
    π.real H = c.prior ∧ μ.real H = q ∧ π.real C = c.prior * t ∧ μ.real C = q * t ∧
    (μ.real C > π.real C ↔ c.likelihoodV < c.likelihoodW) ∧
    μ.real {some false} = q*(1-t) := by
  intro q π μ
  obtain ⟨z, total, _, _, gain, _⟩ := ContrastiveWorldview.updateConstraints c
  have hq : 0 < q := by
    unfold q
    exact_mod_cast (div_pos (mul_pos c.prior_pos c.likelihoodW_pos) z)
  have hq' : q < 1 := by
    have pos : 0 < posteriorV c :=
      div_pos (mul_pos (sub_pos.mpr c.prior_lt_one) c.likelihoodV_pos) z
    have lt : posteriorW c < 1 := by linarith
    unfold q
    exact_mod_cast lt
  obtain ⟨p, ph, pc, pn, pf, pt⟩ :=
    masses c.prior t (by exact_mod_cast c.prior_pos) (by exact_mod_cast c.prior_lt_one) ht ht'
  obtain ⟨m, mh, mc, mn, mf, mt⟩ := masses q t hq hq' ht ht'
  refine ⟨p, m, ?_, ph, mh, pc, mc, ?_, mf⟩
  · intro s
    obtain ⟨w, v⟩ := likelihoods c
    unfold μ π
    match s with
    | none =>
      rw [mn, pn, v]
      refine ⟨sub_pos.mpr hq', ?_⟩
      have sub : 1 - posteriorW c = posteriorV c := by linarith
      unfold q
      rw [← Rat.cast_one (α := ℝ), ← Rat.cast_sub, sub]
      simp [posteriorV]
    | some true =>
      rw [mt, pt, w]
      refine ⟨mul_pos hq ht, ?_⟩
      simp only [q, posteriorW, Rat.cast_div, Rat.cast_mul]
      ring
    | some false =>
      rw [mf, pf, w]
      refine ⟨mul_pos hq (sub_pos.mpr ht'), ?_⟩
      simp only [q, posteriorW, Rat.cast_div, Rat.cast_mul]
      ring
  · unfold π μ
    rw [mc, pc, gt_iff_lt, mul_lt_mul_iff_left₀ ht]
    unfold q
    exact_mod_cast gain

/-- Among the interpretations with ancestry the sole residual failure
event is the immediate row for input 3. -/
private theorem budget (μ : Measure Row) [IsProbabilityMeasure μ] (q t k : ℝ)
    (mh : μ.real H = q) (mf : μ.real {some false} = q*(1-t))
    (hk : 0 < k) (cap : k ≤ 1/2) (high : 1-k < q*t) : Budget μ k H A := by
  have risk (i : Fin 11) : 1 - μ.real (A i ∪ Hᶜ) =
      if i = 3 then q*(1-t) else 0 := by
    split
    · next eq =>
      subst i
      have eq : A 3 ∪ Hᶜ = {some false}ᶜ := by
        ext s
        cases s with
        | none => simp [denied]
        | some b => cases b <;> simp [positive, rest]
      rw [eq, measureReal_compl (measurableSet_singleton _), probReal_univ, mf]
      ring
    · next ne =>
      have eq : A i ∪ Hᶜ = univ := eq_univ_of_forall (by
        intro s
        cases s with
        | none => exact Or.inr denied
        | some b => exact Or.inl ((rest b i).mpr (Or.inl ne)))
      rw [eq, probReal_univ, sub_self]
  refine ⟨inferInstance, hk, cap, ?_⟩
  simp_rw [risk]
  rw [mh]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  linarith

private theorem forceIff {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℝ}
    {f : Frame} {a : f.Agent} {r : f.Consideration} {code : Set Ω → f.Content}
    {here : Ω} {aims : f.Preference → Prop} (cap : k ≤ 1/2)
    (std : Standard μ k f a r aims code here) (ord : OrdinaryDefinition f)
    (goal : GoalRelativeForce f aims) (E : Set Ω) :
    ForBelief f a r code E ↔ 1-k < μ.real E := by
  constructor
  · intro h
    have win := ((std.2 E).2.2.2.mp h.1.2.2.2).2
    norm_num [error] at win
    linarith
  · exact fun high => InvestigatorAssent.reason std ord goal E
      (InvestigatorAssent.wins cap (by linarith))

/-- Outside the control, stable conditional shares can give either sign. -/
theorem acrossProfiles : AcrossProfiles := by
  intro Ω W B F fin meas sing m holds exist explains w applies π μ prob prior
    c t u k f a r code here aims D E p q strict _ _ pt pu qt qu
  have riseQ := (ContrastiveWorldview.updateConstraints c).2.2.2.2.1.mpr strict
  have rise : 0 < q-p := by
    apply sub_pos.mpr
    unfold q p
    exact_mod_cast riseQ
  have before := measureReal_inter_add_sdiff (μ := π) (s := E) (Set.toFinite D).measurableSet
  have after := measureReal_inter_add_sdiff (μ := μ) (s := E) (Set.toFinite D).measurableSet
  rw [pt, pu] at before
  rw [qt, qu] at after
  have diff : μ.real E - π.real E = (q-p)*(t-u) := by
    rw [← before, ← after]
    ring
  refine ⟨diff, ?_, ?_, ?_, ?_⟩
  · rw [← sub_pos, diff, mul_pos_iff_of_pos_left rise, sub_pos]
  · rw [eq_comm, ← sub_eq_zero, diff, mul_eq_zero, or_iff_right rise.ne', sub_eq_zero, eq_comm]
  · rw [← sub_neg, diff, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left rise, neg_pos, sub_neg]
  · intro _ cap std ord goal
    rw [forceIff cap std ord goal, forceIff cap std ord goal,
      measureReal_compl (Set.toFinite E).measurableSet, probReal_univ, ← after]
    exact ⟨Iff.rfl, by constructor <;> intro h <;> linarith⟩

/-- Pull back one interpretation table along the selected roster.
The full verdict here requires every remaining premise on the ancestry side. -/
private theorem staged {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (index : Ω → Row) (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℝ)
    (c : Comparison) (f : Frame) (a : f.Agent) (r : f.Consideration)
    (code : Set Ω → f.Content) (here : Ω) (aims : f.Preference → Prop)
    (hk : 0 < k) (cap : k ≤ 1/2) (std : Standard μ k f a r aims code here)
    (ord : OrdinaryDefinition f) (goal : GoalRelativeForce f aims)
    (cal : μ.real (index ⁻¹' H) = (posteriorW c : ℝ)) (high : 1-k < (posteriorW c : ℝ)) :
    ForBelief f a r code {s | InhabitedConcreteAt fork.ontic (model (index s)).concrete none} ∧
    ForBelief f a r code {s | Coherent (facts (index s))} ∧
    ForBelief f a r code (index ⁻¹' H) ∧
    ForBelief f a r code {s | NecessaryConcreteAt (model (index s)) none} ∧
    ((∀ i : Fin 11, i ≠ 0 → ∀ s, index s ∈ H → index s ∈ A i) →
      Verdict μ k f a r code here (fun i => index ⁻¹' A i) (index ⁻¹' C)) := by
  have det (s : Ω) (h : index s ∈ H) :
      DeterminationAt (facts (index s)) none (model (index s)).concrete := by
    revert h
    cases index s with
    | none => exact fun h => (denied h).elim
    | some b => exact fun _ => determined b
  have first := InvestigatorAssent.stages here (fun _ (_ : Unit) => True)
    (fun _ _ => True) (fun _ => fork.ontic) (fun _ => none)
    (fun s => ground (index s)) (fun s => grades (index s))
    (fun _ _ => middle true) (fun _ => fork.ontic.ExistsAt) (fun s => why (index s))
    (fun _ => ⟨(), trivial⟩) (fun _ _ h => h) (fun _ _ _ => actual (middle true))
    (fun s x _ => concrete (index s) x)
  obtain ⟨pop, coh, follow⟩ := first.2.2 μ k c f a r aims code hk cap std ord goal
  obtain ⟨anc, nextStep⟩ := follow cal high
  obtain ⟨necessary, finish⟩ := nextStep TruthCore.Results.Causality.DirectRootSupply.tests.1 det
  refine ⟨pop, coh, anc, necessary, fun other => ?_⟩
  have result := finish (fun s _ => path (index s)) (fun s _ _ _ => supply (index s))
    (fun _ => part) (fun s => name (index s))
  have pull : inputs (fun s => model (index s)) (fun _ => none)
      (fun s => grades (index s)) (fun _ => part) (fun s => name (index s)) =
      (fun i => index ⁻¹' A i) := by
    funext i
    fin_cases i <;> rfl
  rw [← pull]
  apply result
  change ∀ i : Fin 11, i ≠ 0 → index ⁻¹' H ⊆ inputs (fun s => model (index s))
    (fun _ => none) (fun s => grades (index s)) (fun _ => part) (fun s => name (index s)) i
  rw [pull]
  exact fun i hi s => other i hi s

/-- Both the posterior calibration and the extra premises of stages hold
in this pair. The report can still be a false positive. -/
theorem pairTest : PairTest := by
  unfold PairTest
  intro f D E
  obtain ⟨pr, heavy, _, _, _, _, light, _⟩ := ThresholdBelief.skewSurvivor
  let := pr
  obtain ⟨_, _, _, ord, goal, std, _⟩ := InvestigatorAssent.tests
  obtain ⟨w, v⟩ := likelihoods trial
  have equal : D = {true} := by
    ext b
    cases b <;> simp [D, pair, positive, denied]
  have cal : skew.real D = (posteriorW trial : ℝ) := by
    rw [equal, heavy]
    norm_num [trial, posteriorW, normalizer]
  have gain : AccuracyGain trial := by
    have test := AncestryEvidence.evidence _ _ _ Unit (model (some true))
      (facts (some true)).holds tag (why (some true)) none (facts none) (model none).concrete
      target panel (fun _ => 1) (fun _ => trial.likelihoodW) (fun _ => trial.likelihoodV)
      trial (positive true) gap (by
        rintro i x (rfl : x = target)
        exact ⟨contingent _, contingent _⟩) (by simp) (fun _ => by norm_num [trial])
      (w true).symm v.symm
    exact test.2.1.mpr ⟨(), by norm_num, rfl, by norm_num [trial]⟩
  obtain ⟨pop, coh, anc, nec, last⟩ := staged pair skew (1/10) trial f () () id false
    accuracyAim (by norm_num) (by norm_num) std ord goal cal
    (by norm_num [trial, posteriorW, normalizer])
  refine ⟨w true, v, gain, cal, pop, coh, anc, nec, last ?_, light, denied, ?_⟩
  · intro i _ b hb
    cases b
    · exact (denied hb).elim
    · exact (rest true i).mpr (Or.inr rfl)
  · change none ∉ C
    rw [question]
    simp

/-- Use stages through necessary concrete existence. For the last step
use the joint bound to allow failure in a row granting ancestry. -/
theorem threeWay : ThreeWay := by
  refine ⟨ancestry, question, contingent, gap, rest, ?_⟩
  intro c t k _ ht ht' hk cap q π μ f
  obtain ⟨p, m, bayes, ph, mh, pc, mc, gain, mf⟩ := update c t ht ht'
  let : IsProbabilityMeasure μ := m
  have std : Standard μ k f () () accuracyAim id (some false) :=
    ⟨rfl, fun _ => ⟨Iff.rfl, trivial, trivial, Iff.rfl⟩⟩
  have ord : OrdinaryDefinition f :=
    fun _ _ _ => ⟨fun h => ⟨trivial, trivial, h⟩, fun h => h.2.2⟩
  have goal : GoalRelativeForce f accuracyAim :=
    fun _ _ _ _ => ⟨fun h => ⟨⟨trivial, trivial, h.1⟩, h.2⟩, fun h => ⟨h.1.2.2, h.2⟩⟩
  have force := forceIff cap std ord goal
  change μ.real C = q*t at mc
  change μ.real H = q at mh
  have yes := force C
  rw [mc] at yes
  refine ⟨p, m, bayes, ph, mh, pc, mc, gain, std, ord, goal, ?_, ?_, yes, ?_, ?_⟩
  · intro high
    obtain ⟨_, _, anc, nec, _⟩ := staged id μ k c f () () id (some false)
      accuracyAim hk cap std ord goal mh high
    exact ⟨anc, nec⟩
  · exact ⟨fun h => yes.mp h.2.2.1, fun high =>
      InvestigatorAssent.assent model (fun _ => none) grades (fun _ => part) name
        μ k H f () () accuracyAim id (some false) (budget μ q t k mh mf hk cap high) std ord goal⟩
  · rw [force, measureReal_compl (Set.toFinite C).measurableSet, probReal_univ, mc]
    constructor <;> intro h <;> linarith
  · rw [mc]
    norm_num [error]
    constructor <;> intro h <;> constructor <;> linarith

/-- Numerical tests of the comparison. None of the allocations is an estimate. -/
theorem trialAnswers (rule : ThreeWay) : TrialAnswers := by
  unfold TrialAnswers
  intro run f common
  have high : (posteriorW trial : ℝ) = 19/20 := by
    norm_num [trial, posteriorW, normalizer]
  have atShare (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      common t (19/20 * t) ∧
      (1-1/10 < (19:ℝ)/20*t → Verdict (run t) (1/10) (f t) () () id (some false) A C) ∧
      (1/10 < (19:ℝ)/20*t ∧ (19:ℝ)/20*t < 1-1/10 →
        1/10 < error ((run t).real C) 1 ∧ 1/10 < error ((run t).real C) 0) ∧
      ((19:ℝ)/20*t < 1/10 → ForBelief (f t) () () id Cᶜ) := by
    obtain ⟨_, _, _, _, mh, _, mc, gain, _, _, _, yes, valid, _, no, abstain⟩ :=
      rule.2.2.2.2.2 trial t (1/10) (by norm_num [trial]) ht ht' (by norm_num) (by norm_num)
    refine ⟨⟨mh.trans high, mc.trans (by rw [high]), gain.mpr (by norm_num [trial]),
      (yes (by rw [high]; norm_num)).1⟩, ?_, ?_, ?_⟩
    · intro h
      exact valid.mpr (by rw [high]; exact h)
    · intro h
      exact abstain.mpr (by rw [high]; exact h)
    · intro h
      exact no.mpr (by rw [high]; exact h)
  obtain ⟨a, y, _⟩ := atShare (99/100) (by norm_num) (by norm_num)
  obtain ⟨b, _, s, _⟩ := atShare (1/2) (by norm_num) (by norm_num)
  obtain ⟨c, _, _, n⟩ := atShare (1/10) (by norm_num) (by norm_num)
  exact ⟨by convert a using 1; norm_num, by convert b using 1; norm_num,
    by convert c using 1; norm_num, y (by norm_num), s (by norm_num), n (by norm_num)⟩

end TruthCore.Results.Logic.AncestryTransfer
