module

public import TruthCore.Logic.JointAssent
public import TruthCore.Results.Logic.AncestryTransfer.Solution
import Mathlib.Tactic.FinCases

@[expose] public section
namespace TruthCore.Results.Logic.JointAssent
open TruthCore.Logic.JointAssent

open MeasureTheory Set
open TruthCore.Case.Catholicism (GodExists)
open TruthCore.Causality.DirectRootSupply.Control (frame named emptyName part)
open TruthCore.Causality.RetainedGround.Model (Role fork)
open TruthCore.Logic.EpistemicAccuracy (error)
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.EpistemicAuthority
open TruthCore.Logic.InvestigatorAssent

theorem criterion : Criterion := by
  intro Ω W B V T R _ _ _ m w G part name μ prob A J C pair loss missed
  have cover : A 3 ∪ A 10 = univ := by
    apply eq_univ_of_forall
    intro s
    by_cases h : s ∈ A 3
    · exact Or.inl h
    right
    intro x _ all _ _ unique
    apply False.elim
    apply h
    intro y hy
    exact (unique y hy).symm ▸ all
  have reach : J ⊆ C := by
    intro s hs
    have a := mem_iInter.mp hs
    exact TruthCore.Results.Causality.DirectRootSupply.godExists (m s) (w s) (G s)
      (part s) (name s) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10)
  have both : 1 - μ.real (A 3 ∩ A 10) = pair := by
    have add := measureReal_union_add_inter (μ := μ) (s := A 3) (Set.toFinite (A 10)).measurableSet
    rw [cover, probReal_univ] at add
    unfold pair
    linarith only [add]
  have sub : J ⊆ A 3 ∩ A 10 := subset_inter (iInter_subset A 3) (iInter_subset A 10)
  have joint : 1 - μ.real J = loss := by
    unfold loss
    rw [measureReal_sdiff sub (Set.toFinite J).measurableSet, ← both]
    ring
  have result : 1 - μ.real C = missed := by
    unfold missed
    rw [measureReal_sdiff reach (Set.toFinite J).measurableSet, ← joint]
    ring
  refine ⟨cover, reach, both, joint, result, ?_⟩
  intro k f a r aims code here hk cap std ord goal
  have need (E : Set Ω) (h : ForBelief f a r code E) : 1 - μ.real E < k := by
    have e := ((std.2 E).2.2.2.mp h.1.2.2.2).2
    simpa [error] using e
  have enough (h : loss < k) : Verdict μ k f a r code here A C := by
    apply InvestigatorAssent.assent m w G part name μ k J f a r aims code here _ std ord goal
    refine ⟨prob, hk, cap, ?_⟩
    have zero (i) : 1 - μ.real (A i ∪ Jᶜ) = 0 := by
      have full : A i ∪ Jᶜ = univ := by
        apply eq_univ_of_forall
        intro s
        exact or_iff_not_imp_right.mpr fun hn => iInter_subset A i (not_not.mp hn)
      rw [full, probReal_univ, sub_self]
    change 1 - μ.real J + ∑ i, (1 - μ.real (A i ∪ Jᶜ)) < k
    simpa only [zero, Finset.sum_const_zero, add_zero, joint] using h
  have negative : 1 - μ.real Cᶜ = 1 - missed := by
    rw [measureReal_compl (Set.toFinite C).measurableSet, probReal_univ, result]
  refine ⟨⟨fun h => joint ▸ need J h.2.1, enough⟩,
    ⟨fun h => joint ▸ need J h, fun h => (enough h).2.1⟩,
    ⟨fun h => result ▸ need C h, fun h =>
      InvestigatorAssent.reason std ord goal C (InvestigatorAssent.wins cap (result.symm ▸ h))⟩,
    ⟨fun h => negative ▸ need Cᶜ h, fun h =>
      InvestigatorAssent.reason std ord goal Cᶜ (InvestigatorAssent.wins cap (negative.symm ▸ h))⟩, ?_⟩
  rw [← result]
  simp [error]

open TruthCore.Logic.AncestryTransfer (Row subject weights trial)
open scoped TruthCore.Logic.AncestryTransfer
open TruthCore.Logic.ContrastiveWorldview (posteriorW normalizer)

set_option maxHeartbeats 400000 in
private theorem table :
    events false 3 = {some false}ᶜ ∧ events false 10 = {none}ᶜ ∧
    (∀ i, i ≠ 3 → i ≠ 10 → events false i = univ) ∧
    events true = events false ∧ question false = {some true} ∧ question true = {none}ᶜ := by
  obtain ⟨em, root, _, ⟨yes, genus, first, _, _, good⟩, _,
    ⟨no, missing, _, _, _, bad⟩⟩ := TruthCore.Results.Causality.DirectRootSupply.tests
  have other (s : Row) (i : Fin 11) (ne : i ≠ 3) (nn : i ≠ 10) : s ∈ events false i := by
    let b := s.getD true
    have rest : TruthCore.Causality.DirectRootSupply.Control.Other (grades s)
        (TruthCore.Logic.InvestigatorAssent.Control.names b) := by
      change TruthCore.Causality.DirectRootSupply.Control.Other (frame b false)
        (TruthCore.Logic.InvestigatorAssent.Control.names b)
      cases b
      · exact no
      · exact yes
    obtain ⟨existsAct, path, approach, being, transfer, component, _⟩ := rest
    fin_cases i
    · exact root
    · exact em
    · exact first
    · exact (ne rfl).elim
    · exact existsAct
    · exact path
    · exact approach
    · exact being
    · exact transfer
    · exact component
    · exact (nn rfl).elim
  have absent : none ∉ events false 10 := by
    obtain ⟨e, p, a, b, t, n, _⟩ := yes
    intro h
    exact bad (TruthCore.Results.Causality.DirectRootSupply.godExists fork none
      (frame true false) part emptyName root em first genus e p a b t n h)
  have naming := yes.2.2.2.2.2.2
  have vacuous := no.2.2.2.2.2.2
  refine ⟨?_, ?_, fun i ne nn => eq_univ_of_forall (fun s => other s i ne nn), ?_, ?_, ?_⟩
  · ext s
    rcases s with _ | (_ | _)
    · exact iff_of_true genus (by decide)
    · exact iff_of_false missing (by decide)
    · exact iff_of_true genus (by decide)
  · ext s
    rcases s with _ | (_ | _)
    · exact iff_of_false absent (by decide)
    · exact iff_of_true vacuous (by decide)
    · exact iff_of_true naming (by decide)
  · let final := fun b => {s : Row | TruthCore.Case.Catholicism.GodNamesTheFullyDescribedPrinciple
      (grades s).InAct (grades s).MoreIn (grades s).CausesIn (grades s).esse part (names b s)}
    have last : final true = final false := by
      ext s
      simp only [final, mem_ofPred_eq]
      rcases s with _ | (_ | _)
      · exact Iff.rfl
      · exact iff_of_true (fun x hx all each remote unique =>
          (show False from vacuous x hx all each remote unique).elim) vacuous
      · exact Iff.rfl
    unfold events inputs
    unfold final at last
    rw [last]
  · ext s
    rcases s with _ | (_ | _)
    · exact iff_of_false bad (by decide)
    · exact iff_of_false bad (by decide)
    · exact iff_of_true good rfl
  · ext s
    rcases s with _ | (_ | _)
    · exact iff_of_false bad (by decide)
    · exact iff_of_true good (by decide)
    · exact iff_of_true good (by decide)

/-- Transport only the measure, standard and event masses on the three
points. No likelihood claim about the new interpretations enters. -/
private theorem data (k : ℝ) (hk : 0 < k) (cap : k ≤ 1/2) :
    let f := subject sample k
    IsProbabilityMeasure sample ∧ (∀ s, 0 < sample.real {s}) ∧
    sample.real {none}ᶜ = 19/20 ∧ sample.real {some true} = 9/10 ∧
    Standard sample k f () () accuracyAim id (some false) ∧
    OrdinaryDefinition f ∧ GoalRelativeForce f accuracyAim := by
  intro f
  obtain ⟨anc, concl, _, _, _, h⟩ := AncestryTransfer.threeWay
  have high : (posteriorW trial : ℝ) = 19/20 := by
    norm_num [trial, posteriorW, normalizer]
  obtain ⟨_, prob, point, _, mh, _, mc, _, std, ord, goal, _⟩ :=
    h trial (18/19) k (by norm_num [trial]) (by norm_num) (by norm_num) hk cap
  rw [high] at prob point mh mc std ord goal
  rw [anc] at mh
  rw [concl] at mc
  refine ⟨prob, fun s => (point s).1, mh, mc.trans ?_, std, ord, goal⟩
  norm_num

set_option maxHeartbeats 1200000 in
theorem trials : Trials := by
  unfold Trials
  intro A C J k f
  obtain ⟨gen, naming, rest, same, first, second⟩ := table
  change A 3 = _ at gen
  change A 10 = _ at naming
  change ∀ i, i ≠ 3 → i ≠ 10 → A i = univ at rest
  change C = _ at first
  have pair : A 3 ∩ A 10 = C := by
    rw [gen, naming, first]
    ext s
    rcases s with _ | (_ | _) <;> decide
  have joint : J = C := by
    rw [← pair]
    apply Subset.antisymm (subset_inter (iInter_subset A 3) (iInter_subset A 10))
    intro s h
    apply mem_iInter.mpr
    intro i
    by_cases hi : i = 3
    · exact hi.symm ▸ h.1
    by_cases hn : i = 10
    · exact hn.symm ▸ h.2
    exact (rest i hi hn).symm ▸ mem_univ s
  have hk : 0 < k := by norm_num [k]
  have cap : k ≤ 1/2 := by norm_num [k]
  obtain ⟨prob, pos, a, b, std, ord, goal⟩ := data k hk cap
  let := prob
  have a10 : sample.real (A 10) = 19/20 := by rw [naming, a]
  have c : sample.real C = 9/10 := by rw [first, b]
  obtain ⟨_, _, two, risk, miss, rule⟩ := criterion Row _ _ _ _ _ (fun _ => fork)
    (fun _ => none) grades (fun _ => part) (names false) sample
  change 1 - sample.real (A 3 ∩ A 10) = 1 - sample.real (A 3) + (1 - sample.real (A 10)) at two
  rw [pair, c, a10] at two
  have a3 : sample.real (A 3) = 19/20 := by linarith only [two]
  have every (i : Fin 11) : ForBelief f () () id (A i) ∧ Wins (sample.real (A i)) k := by
    suffices h : Wins (sample.real (A i)) k from ⟨InvestigatorAssent.reason std ord goal _ h, h⟩
    apply InvestigatorAssent.wins cap
    by_cases hi : i = 3
    · norm_num [hi, a3, k]
    by_cases hn : i = 10
    · norm_num [hn, a10, k]
    have full : A i = univ := rest i hi hn
    rw [full, probReal_univ, sub_self]
    exact hk
  have sum : 1 - sample.real J = 1/10 := by rw [joint, c]; norm_num
  have total : 1 - sample.real C = 1/10 := by rw [c]; norm_num
  have allK := risk.symm.trans sum
  have endK := miss.symm.trans total
  obtain ⟨v, _, y, n, s⟩ := rule k f () () accuracyAim id (some false) hk cap std ord goal
  have low : ¬ ForBelief f () () id C := y.not.mpr (by rw [endK]; norm_num [k])
  have noJoint : ¬ ForBelief f () () id J := by rw [joint]; exact low
  have restore : question true = A 10 := second.trans naming.symm
  refine ⟨prob, pos, gen, naming, rest, joint, first, a3, a10, c, std, ord, goal, every,
    s.mpr (by rw [endK]; norm_num [k]), noJoint, low, n.not.mpr (by rw [endK]; norm_num [k]),
    v.not.mpr (by rw [allK]; norm_num [k]), ?_, ?_,
    ⟨same, restore, by rw [restore]; exact (every 10).1, ?_⟩,
    ?_, by rw [first]; decide, ?_⟩
  · intro i
    have result := InvestigatorAssent.stableAnswer sample pos (some false) (fun s => s ∈ A i)
    rw [TruthCore.Results.Explanation.InquiryPresence.inquiry.1 Row univ _ Set.univ_nonempty] at result
    simp only [ofPred_mem_eq] at result
    rw [← result]
    constructor
    · intro h
      constructor
      · rintro rfl
        have m := h (some false) (mem_univ _)
        rw [gen] at m
        exact m rfl
      · rintro rfl
        have m := h none (mem_univ _)
        rw [naming] at m
        exact m rfl
    · rintro ⟨h, g⟩ s hs
      exact (rest i h g).symm ▸ hs
  · intro E he
    apply TruthCore.Results.Explanation.InquiryPresence.inquiry.2.1
    · refine ⟨some true, mem_univ _, ?_⟩
      rw [gen, naming, first] at he
      rcases he with rfl | rfl | rfl <;> decide
    · rw [gen, naming, first] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨some false, mem_univ _, by decide⟩
      · exact ⟨none, mem_univ _, by decide⟩
      · exact ⟨none, mem_univ _, by decide⟩
  · rw [same]
    exact fun h => noJoint h.2.1
  · obtain ⟨_, _, _, _, newStd, newOrd, newGoal⟩ := data (1/8) (by norm_num) (by norm_num)
    exact (rule (1/8) (subject sample (1/8)) () () accuracyAim id (some false) (by norm_num) (by norm_num)
      newStd newOrd newGoal).1.mpr (by rw [allK]; norm_num)
  · intro ν p ratio
    have add := (criterion Row _ _ _ _ _ (fun _ => fork)
      (fun _ => none) grades (fun _ => part) (names false) ν).2.2.1
    change 1 - ν.real (A 3 ∩ A 10) = 1 - ν.real (A 3) + (1 - ν.real (A 10)) at add
    rw [pair] at add
    have ratio' : ν.real C = 18 * (1 - ν.real (A 10)) := by
      rw [first, naming, measureReal_compl (measurableSet_singleton _), probReal_univ]
      simpa using ratio
    refine ⟨by linarith only [add, ratio'], ?_, ?_⟩
    · norm_num [k, Wins, error]
      constructor
      · rintro ⟨_, h⟩
        linarith only [h, ratio', add]
      · intro h
        constructor <;> linarith only [h, ratio', add]
    · intro t price win
      have upper := measureReal_mono (μ := ν) (subset_univ (A 3))
      rw [probReal_univ] at upper
      have small := win.2
      norm_num [error] at small
      linarith only [small, price, upper, add, ratio']

end TruthCore.Results.Logic.JointAssent
