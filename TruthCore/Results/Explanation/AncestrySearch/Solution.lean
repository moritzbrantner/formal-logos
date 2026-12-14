module

public import TruthCore.Explanation.AncestrySearch
public import TruthCore.Results.Explanation.AncestryEvidence.Applications
public import TruthCore.Results.Explanation.InquiryPresence.Solution
public import TruthCore.Results.Logic.DetectorReturn.Solution
public import TruthCore.Results.Logic.InvestigatorAssent.Solution

@[expose] public section
namespace TruthCore.Results.Explanation.AncestrySearch

open MeasureTheory Set Filter
open scoped Topology Classical
open TruthCore.Causality.SupplierAudit
open TruthCore.Causality.SupplierAuditLikelihood
open TruthCore.Explanation.AncestrySearch
open TruthCore.Explanation.AncestryEvidence (OneBrute)
open TruthCore.Explanation.ContributionDescent (graph)
open TruthCore.Explanation.InquiryPresence (AssentRequired)
open TruthCore.Explanation.PSRStrength
open TruthCore.Logic.DetectorReturn (Uniform loss)
open TruthCore.Logic.InvestigatorAssent (Wins)

private theorem mixed {L : Set Reading} {p : Reading → Prop} {s t : Reading}
    (hs : s ∈ L) (yes : p s) (ht : t ∈ L) (no : ¬ p t) : Unsettled L p := by
  refine ⟨InquiryPresence.inquiry.2.1 _ _ _ ⟨_, hs, yes⟩ ⟨_, ht, no⟩, ?_⟩
  rintro (_ | _)
  · exact ⟨s, hs, fun _ _ => by simp [loss, yes]⟩
  · exact ⟨t, ht, fun _ _ => by simp [loss, no]⟩

private theorem persists {x : ℕ} {s : Reading} (hx : 2 ≤ x) (hb : present s .b x) :
    lasts x s := by
  rintro (_ | _ | _) _
  · trivial
  · exact hb
  · exact hx

private theorem absent {x : ℕ} {s : Reading} (h : x ∉ s.2.2) :
    Contingent (facts s) .a x := by
  by_cases hx : x < 2
  · exact ⟨trivial, .c, trivial, Nat.not_le.mpr hx⟩
  · exact ⟨trivial, .b, trivial, fun hf => h (hf.resolve_left hx)⟩

private theorem clash {x : ℕ} {s : Reading} (h : lasts x s)
    (hc : Contingent (facts s) .a x) : False := by
  obtain ⟨_, v, hv, hn⟩ := hc
  exact hn (h v hv)

private theorem noNecessary {s : Reading} (h : ∀ x, Contingent (facts s) .a x) :
    ¬ necessary s := by
  rintro ⟨x, _, _, hx⟩
  exact clash hx (h x)

private theorem fromRoot {s : Reading} (h : root s) : necessary s := by
  obtain ⟨x, _, hx⟩ := h
  exact ⟨x, trivial, trivial, hx⟩

private theorem atRoot {s : Reading} {x : ℕ} (h : lasts x s)
    (empty : ∀ y, ¬ s.2.1 y x) : root s :=
  ⟨x, ⟨⟨trivial, trivial⟩, fun y edge => empty y edge.2.2⟩, h⟩

private theorem source {s : Reading} {x : ℕ} (empty : ∀ y, ¬ s.1 y x) :
    (graph (facts s) .a (model s).concrete).Source x := by
  rintro ⟨_, path, _⟩
  cases path with
  | single e | tail _ e => exact empty _ e

private theorem gap {s : Reading} {x : ℕ} (empty : ∀ y, ¬ s.1 y x)
    (missing : Contingent (facts s) .a x) : ¬ ancestry s :=
  (AncestryEvidence.denial _ _ _ _ _).mpr ⟨x, missing, source empty⟩

/-- Only the prefix and its empty final list are used. Other components
of the graph need not be sourced. -/
private theorem pathToEnd {x : ℕ} {s : Reading} (hx : 2 ≤ x)
    (steps : ∀ i, i < x → s.1 (i+1) i) (empty : ∀ y, ¬ s.1 y x) :
    determined s := by
  intro _
  let rec path (i : ℕ) (hi : i < x) : Relation.TransGen s.1 x i := by
    have e : s.1 (i+1) i := steps i hi
    by_cases last : i + 1 = x
    · exact .single (last ▸ e)
    · exact .tail (path (i+1) (by omega)) e
  termination_by x - i
  refine ⟨0, ⟨trivial, .c, trivial, by change ¬ 2 ≤ (0 : ℕ); decide⟩,
    fun _ _ => trivial, (ContributionDescent.forced_iff_path _ _ _).mpr ?_⟩
  exact ⟨x, .link ⟨path 0 (by omega), Or.inl trivial⟩ (.same x), source empty⟩

private theorem ends {x : ℕ} {s : Reading} (hx : 2 ≤ x) (h : TerminalMatches x s.1) :
    determined s := pathToEnd hx (fun i hi => (h.1 i hi _).mp rfl) h.2

private theorem continued {s : Reading} (h : ∀ i, ∃ y, s.1 y i) :
    ancestry s ∧ ¬ determined s := by
  have ha : ancestry s := by
    intro i _
    obtain ⟨y, edge⟩ := h i
    exact ⟨y, .single edge, Or.inl trivial⟩
  refine ⟨ha, ?_⟩
  intro hd
  obtain ⟨_, x, _, _, _, _, _, hs⟩ := ContributionDescent.sourceOnPath
    (model s) (present s) id (links s.1) .a (fun _ _ => Iff.rfl) hd ha
    ⟨0, trivial, .c, trivial, by change ¬ 2 ≤ (0 : ℕ); decide⟩
  obtain ⟨y, edge⟩ := h x
  exact hs ⟨y, .single edge, Or.inl trivial⟩

private theorem full {s : Reading} (h : ∀ i, s.1 (i+1) i) :
    ancestry s ∧ ¬ determined s :=
  continued fun i => ⟨_, h i⟩

private theorem stop (x : ℕ) : TerminalMatches x (sourced x) :=
  ⟨fun i hi y => (sameLists x i y hi).symm, (oneRoot _ _).mpr rfl⟩

private theorem incoming {x i : ℕ} (ne : i ≠ x) : ∃ y, sourced x y i :=
  Classical.byContradiction fun hn => ne ((oneRoot _ _).mp fun y h => hn ⟨y,h⟩)

private theorem brute (x : ℕ) :
    OneBrute (facts (ending x false)) .a (model (ending x false)).concrete x := by
  refine ⟨⟨absent (by simp [ending]), ?_⟩, ?_⟩
  · rintro ⟨y, h⟩
    exact (stop x).2 y h
  · intro i hi
    obtain ⟨y, h⟩ := incoming hi.1
    exact ⟨y, .single h, Or.inl trivial⟩

private theorem kept {x : ℕ} (hx : 2 ≤ x) :
    lasts x (ending x true) ∧ ancestry (ending x true) ∧ root (ending x true) := by
  have hp : lasts x (ending x true) := persists hx (Or.inr rfl)
  refine ⟨hp, ?_, atRoot hp (stop x).2⟩
  intro i hi
  obtain ⟨y, h⟩ := incoming (show i ≠ x from fun eq => clash hp (eq ▸ hi))
  exact ⟨y, .single h, Or.inl trivial⟩

private theorem common (s : Reading) :
    Coherent (facts s) ∧ Factive (facts s) ∧ Uniform (frame s) ∧
    (facts s).explains .b 1 0 ∧ ¬ Explained (facts s) .b 1 := by
  refine ⟨fun _ _ => Iff.rfl, ?_, ?_, ⟨rfl,rfl⟩, fun ⟨_,h⟩ => Nat.noConfusion h.2⟩
  · rintro (_ | _ | _) y x e
    · exact ⟨trivial, trivial⟩
    · obtain ⟨rfl, rfl⟩ := e
      exact ⟨Or.inl (by decide), Or.inl (by decide)⟩
    · exact e.elim
  · apply (TruthCore.Results.Logic.DetectorReturn.extensions.1 _ _ _ _ _).mpr
    intro v _ _ _
    refine ⟨.a, trivial, fun _ _ => trivial, ?_⟩
    cases v
    · exact ⟨0,trivial,trivial⟩
    · exact ⟨0,Or.inl (by decide),trivial⟩
    · exact ⟨2,le_rfl,trivial⟩

theorem finiteEvidence : FiniteTest := by
  refine ⟨common, ?_⟩
  intro checked fin modal live ray
  have hc : ∀ i, Contingent (facts ray) .a i := fun _ => absent (by simp [ray])
  have hr : ray ∈ live := ⟨fun _ _ _ => Iff.rfl, fun _ i _ => hc i⟩
  have hn := noNecessary hc
  obtain ⟨ha, hd⟩ := full (s := ray) fun _ => rfl
  obtain ⟨x, less, same⟩ := sameFiniteLists (insert 1 checked) (fin.insert 1)
  have hx : 2 ≤ x := less 1 (Or.inl rfl)
  have below (i) (hi : i ∈ checked) := less i (Or.inr hi)
  have fit (b) : ending x b ∈ live := by
    refine ⟨fun i hi => same i (Or.inr hi), fun _ i hi => absent ?_⟩
    cases b <;> simp [ending, (below i hi).ne]
  have det (b) : determined (ending x b) := ends hx (stop x)
  obtain ⟨hp, hy, rootY⟩ := kept hx
  have no : ¬ necessary (ending x false) :=
    noNecessary fun _ => absent (by simp [ending])
  have noR : ¬ root (ending x false) := fun h => no (fromRoot h)
  have noA : ¬ ancestry (ending x false) := gap (stop x).2 (brute x).1.1
  have noP : ¬ lasts x (ending x false) := fun h => clash h (brute x).1.1
  refine ⟨hr, ha, hd, hn, fun h => hn (fromRoot h), x, hx, below, brute x, ?_,
    mixed (fit true) hp (fit false) noP, mixed (fit true) hy (fit false) noA,
    mixed (fit true) (det true) hr hd, mixed (fit true) (fromRoot rootY) hr hn,
    mixed (fit true) rootY (fit false) noR⟩
  intro i s f
  refine ⟨fit i, det i, stop x, ?_, ?_, ?_, ?_, ?_,
    (TruthCore.Results.Logic.FoundationPreference.sensitivity.1 i).2.2.2⟩
  all_goals
    dsimp only [s, f]
    cases i <;> simp [hp, hy, rootY, fromRoot rootY, no, noR, noA, noP,
      TruthCore.Logic.FoundationPreference.Existence.investigator]

theorem terminal : TerminalTest := by
  intro x hx L missing retained
  have yes : ending x true ∈ retained := ⟨stop x, Or.inr rfl⟩
  have no : ending x false ∈ missing := ⟨stop x, fun h =>
    (h.resolve_left (Nat.not_lt.mpr hx)).elim⟩
  obtain ⟨hp, ha, hr⟩ := kept hx
  have hn : ¬ necessary (ending x false) := noNecessary fun _ => absent (by simp [ending])
  have noA (s) (h : s ∈ missing) : ¬ ancestry s :=
    gap (x := x) (show TerminalMatches x s.1 from h.1).2 ⟨trivial, .b, trivial, h.2⟩
  let other : Reading := (sourced x, sourced (x+1), {x+1})
  have ho : other ∈ missing := ⟨stop x, by simp [other, present, Nat.not_lt.mpr hx]⟩
  have ro : root other := atRoot (x := x+1) (persists (by omega) (Or.inr rfl)) (stop _).2
  let short : Reading := (fun y i => i < x ∧ y = i+1, endless, {x})
  have hs : short ∈ retained := by
    refine ⟨⟨?_, fun _ e => lt_irrefl x e.1⟩, Or.inr rfl⟩
    intro i hi _
    exact ⟨fun e => ⟨hi, e⟩, And.right⟩
  have ns : ¬ ancestry short := gap (x := x+1)
    (fun _ e => Nat.not_lt.mpr (Nat.le_succ x) e.1) (absent (by simp [short]))
  have nr : ¬ root short := by
    rintro ⟨i, hi, _⟩
    exact hi.2 (i+1) ⟨trivial,trivial,rfl⟩
  have affirm (S : Set Reading) (p : Reading → Prop) (h : S.Nonempty) :=
    (InquiryPresence.inquiry.1 _ S p h).mpr
  refine ⟨affirm _ _ ⟨_,yes.1⟩ (fun _ h => ends hx h),
    mixed yes.1 hp no.1 (fun h => clash h (brute x).1.1),
    affirm _ _ ⟨_,no⟩ noA, mixed ho ro no (fun h => hn (fromRoot h)),
    affirm _ _ ⟨_,yes⟩ (fun _ h => ⟨x,trivial,trivial,persists hx h.2⟩),
    mixed yes ha hs ns, mixed yes hr hs nr, ?_⟩
  exact affirm _ _ ⟨_,yes,(stop x).2⟩ fun _ h => atRoot (persists hx h.1.2) h.2

private theorem complete {modal : Bool} {s : Reading}
    (h : ∀ n : ℕ, s ∈ compatible modal (Iio n)) : s ∈ answers modal := by
  have e (i : ℕ) : s.1 (i+1) i := ((h (i+1)).1 i (Nat.lt_succ_self i) _).mp rfl
  obtain ⟨ha,hd⟩ := full e
  refine ⟨ha, hd, fun hm => ?_⟩
  have hn := noNecessary (s := s) fun i => (h (i+1)).2 hm i (Nat.lt_succ_self i)
  exact ⟨hn, fun hr => hn (fromRoot hr)⟩

private theorem forceOfWin {Ω : Type} (P : Set Ω) (q k : ℝ) (win : Wins q k) :
    Force P q k := by
  intro Y _ _ _ out A ν _ f a r aims code actual hp hw std ord goal
  refine ⟨TruthCore.Results.Logic.InvestigatorAssent.reason std ord goal A (hw.symm ▸ win), ?_⟩
  rw [← hp]
  exact (std.2 A).1

private theorem concentrate {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : ℕ → Set Ω) (decreasing : Antitone E)
    (measurable : ∀ n, MeasurableSet (E n)) (pos : 0 < μ.real (⋂ n, E n))
    (C : Set Ω) (correct : ∀ᵐ t ∂μ, t ∈ (⋂ i, E i) → t ∈ C)
    (k : ℝ) (hk : 0 < k) (cap : k ≤ 1/2) :
    ∃ start, ∀ n ≥ start, 0 < μ.real (E n) ∧
      ∀ P : Set Ω, MeasurableSet P → C ⊆ P →
        let q := μ.real (P ∩ E n) / μ.real (E n)
        Wins q k ∧ Force P q k := by
  have lim : Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real (⋂ n, E n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop (μ := μ)
        (fun i => (measurable i).nullMeasurableSet) decreasing ⟨0, measure_ne_top _ _⟩)
  have ratio : Tendsto (fun n => μ.real (⋂ i, E i) / μ.real (E n)) atTop (𝓝 1) := by
    simpa only [Pi.div_def, div_self pos.ne'] using
      (tendsto_const_nhds (x := μ.real (⋂ i, E i))).div lim pos.ne'
  obtain ⟨start, good⟩ := eventually_atTop.mp
    (ratio.eventually_const_lt (show 1 - k < 1 by linarith))
  refine ⟨start, fun n hn => ?_⟩
  have hp := pos.trans_le (measureReal_mono (iInter_subset E n))
  refine ⟨hp, ?_⟩
  intro P _ contains q
  have incl : ∀ᵐ t ∂μ, t ∈ (⋂ i, E i) → t ∈ P ∩ E n :=
    correct.mono fun _ h hE => ⟨contains (h hE), mem_iInter.mp hE n⟩
  have lower : μ.real (⋂ i, E i) ≤ μ.real (P ∩ E n) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae incl)
  have bound : 1 - k < q := (good n hn).trans_le
    (div_le_div_of_nonneg_right lower hp.le)
  have win := TruthCore.Results.Logic.InvestigatorAssent.wins cap
    (show 1 - q < k by linarith)
  exact ⟨win, forceOfWin P q k win⟩

theorem learning : LearningTest := by
  constructor
  · let yes : Reading := (endless, sourced 2, {2})
    let no : Reading := (endless, endless, ∅)
    let L := ⋂ n : ℕ, compatible false (Iio n)
    have fits (s : Reading) (h : s.1 = endless) : s ∈ L :=
      mem_iInter.mpr fun _ => ⟨by rw [h]; exact fun _ _ _ => Iff.rfl, Bool.noConfusion⟩
    have hr : root yes := atRoot (x := 2) (persists le_rfl (Or.inr rfl)) (stop 2).2
    have hn : ¬ necessary no := noNecessary fun _ => absent (by simp [no])
    exact ⟨mixed (fits yes rfl) (fromRoot hr) (fits no rfl) hn,
      mixed (fits yes rfl) hr (fits no rfl) (fun h => hn (fromRoot h))⟩
  intro Ω _ μ _ read modal E measurable pos k hk cap
  have decreasing : Antitone E := by
    intro i j le t h
    exact ⟨fun x hx => h.1 x (lt_of_lt_of_le hx le),
      fun hm x hx => h.2 hm x (lt_of_lt_of_le hx le)⟩
  exact concentrate μ E decreasing measurable pos _ (ae_of_all _ fun _ h =>
    complete (fun i => (mem_iInter.mp h) i)) k hk cap

open TruthCore.Logic.ThresholdBelief (skew)

private theorem before (n : ℕ) :
    ending (n+2) true ∈ compatible true (Iio n) := by
  constructor
  · intro i hi y
    exact (sameLists (n+2) i y (Nat.lt_of_lt_of_le hi (by omega))).symm
  · intro _ i hi
    have lt : i < n := hi
    exact absent (by simp [ending]; omega)

private theorem finiteEnd (d : ℕ) : determined (ending (d+2) true) ∧ root (ending (d+2) true) :=
  ⟨ends (by omega) (stop _), (kept (by omega)).2.2⟩

theorem weights : WeightTest := by
  constructor
  · intro n E D R f
    obtain ⟨prob, heavy, light, _⟩ := TruthCore.Results.Logic.ThresholdBelief.skewSurvivor
    let := prob
    have ray (m : ℕ) : false ∈ E m := by
      exact ⟨fun _ _ _ => Iff.rfl, fun _ _ _ => absent (by simp [pair])⟩
    have all : E n = univ := eq_univ_of_forall (by
      rintro (_ | _)
      · exact ray n
      · exact before n)
    have hD : D = {true} := by
      ext b
      cases b
      · exact iff_of_false ((full (s := pair n false) (fun _ => rfl)).2) (by decide)
      · exact iff_of_true (finiteEnd n).1 rfl
    have hR : R = D := by
      rw [hD]
      ext b
      cases b
      · have no : ¬ necessary (pair n false) := noNecessary fun _ => absent (by simp [pair])
        exact iff_of_false (fun h => no (fromRoot h)) (by decide)
      · exact iff_of_true (finiteEnd n).2 rfl
    have forever : (⋂ m, E m) = {false} := by
      ext b
      cases b
      · exact iff_of_true (mem_iInter.mpr ray) rfl
      · exact iff_of_false
          (fun h => (complete (s := pair n true) (modal := true) (fun i => (mem_iInter.mp h) i)).2.1
            (finiteEnd n).1) (by decide)
    have mass : skew.real (⋂ m, E m) = 1/20 := by rw [forever, light]
    refine ⟨prob, all, mass, hD, hR, by rw [hR, hD, heavy], ?_, ?_⟩
    · obtain ⟨_, _, _, ord, goal, std, _⟩ := TruthCore.Results.Logic.InvestigatorAssent.tests
      apply TruthCore.Results.Logic.InvestigatorAssent.reason std ord goal
      exact TruthCore.Results.Logic.InvestigatorAssent.wins (by norm_num)
        (by rw [hR,hD,heavy]; norm_num)
    obtain ⟨start, later⟩ := learning.2 Bool skew (pair n) true
      (fun i => (Set.toFinite (E i)).measurableSet)
      (by change 0 < skew.real (⋂ m, E m); rw [mass]; norm_num)
      (1/10) (by norm_num) (by norm_num)
    refine ⟨start, fun m hm => ?_⟩
    obtain ⟨pos, wins⟩ := later m hm
    exact ⟨pos, (wins Dᶜ (Set.toFinite _).measurableSet (fun _ h => h.2.1)).1,
      (wins Rᶜ (Set.toFinite _).measurableSet (fun _ h => (h.2.2 rfl).2)).1⟩
  intro p nz one μ read E
  have none : read ⁻¹' answers true = ∅ :=
    eq_empty_of_forall_notMem fun d h => h.2.1 (finiteEnd d).1
  have off : (⋂ n, E n) = ∅ := by
    refine eq_empty_of_forall_notMem fun d h => ?_
    exact (complete (s := read d) (modal := true) (fun i => (mem_iInter.mp h) i)).2.1 (finiteEnd d).1
  refine ⟨inferInstance, off, finiteEnd, fun n => ⟨?_, by rw [none]; simp⟩⟩
  have incl : ({n} : Set ℕ) ⊆ E n := singleton_subset_iff.mpr (before n)
  exact (ProbabilityTheory.geometricMeasure_real_singleton_pos nz one n).trans_le
    (measureReal_mono incl)


theorem reports : ReportTest := by
  intro kind Ω _ μ _ read E I C hI hE
  refine ⟨?_, ?_, ?_⟩
  · intro hn t ht
    subst kind
    obtain ⟨ha, hd⟩ := continued (s := read t) fun i => mem_iInter.mp ht i
    exact ⟨ha, hd, Bool.noConfusion⟩
  · intro x hn hx t ht
    subst kind
    have checks (i) : item (some x) i (read t) := mem_iInter.mp ht i
    have empty := (checks x).2 rfl
    exact ⟨pathToEnd hx (fun i => (checks i).1) empty,
      fun hb => gap empty ⟨trivial, .b, trivial, hb⟩⟩
  intro k hk cap
  constructor
  · intro n positive
    have split := measureReal_inter_add_sdiff (μ := μ) (s := E n) (MeasurableSet.iInter hI)
    rw [inter_comm] at split
    have equivalence : Wins (μ.real (C ∩ E n) / μ.real (E n)) k ↔
        1-k < μ.real (C ∩ E n) / μ.real (E n) := by
      constructor
      · intro w
        have h := w.2
        norm_num [TruthCore.Logic.EpistemicAccuracy.error] at h
        linarith
      · intro h
        exact TruthCore.Results.Logic.InvestigatorAssent.wins cap (by linarith)
    rw [equivalence, lt_div_iff₀ positive, ← split]
    constructor <;> intro h <;> linarith
  intro decreasing pos small
  have each (i) : ∀ᵐ t ∂μ, t ∈ (⋂ n, E n) → t ∈ I i := by
    apply ae_iff.mpr
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    by_contra hn
    obtain ⟨n, low⟩ := small i _ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hn))
    apply low.not_ge
    refine measureReal_mono ?_
    intro t h
    obtain ⟨hin, out⟩ := Classical.not_imp.mp h
    exact ⟨mem_iInter.mp hin n, out⟩
  apply concentrate μ E decreasing hE pos C _ k hk cap
  exact (ae_all_iff.mpr each).mono fun _ h all => mem_iInter.mpr fun i => h i all

end TruthCore.Results.Explanation.AncestrySearch
