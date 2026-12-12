module

public import TruthCore.Logic.NamingAssent
public import TruthCore.Results.Logic.InvestigatorAssent.Applications
public import TruthCore.Results.Causality.RootDescription.Solution
public import TruthCore.Results.Causality.WholeDescription.Solution
import Mathlib.Tactic.FinCases

@[expose] public section

namespace TruthCore.Results.Logic.NamingAssent
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.RootDescription
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic.NamingAssent

theorem naming {W B P R : Type} (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B P R)
    (GoodIn InPotency : B → R → Prop) (MoreIn : R → B → B → Prop)
    (PriorSimply ComponentOf : B → B → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill IsGod : B → Prop)
    (hRich : UniqueDescription m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill)
    (hRule : Recognize m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill IsGod) :
    GodNamesTheFullyDescribedPrinciple p.InAct MoreIn p.CausesIn p.esse ComponentOf IsGod := by
  obtain ⟨x, hx, _⟩ := hRich
  intro n _ _ _ _ unique
  exact (unique x hx.1.2.2.2.1) ▸ hRule x hx

open MeasureTheory Set
open TruthCore.Causality.RootPositiveIntellectWillControl
  (model profile prior component composite matterForm)
open TruthCore.Causality.NecessaryClassicalGodRootControl (infinite potency eternal)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.TermSenseForks (NominalGod)
open TruthCore.Logic.EpistemicAccuracy (error)
open TruthCore.Logic.InvestigatorAssent (Wins Budget)
open TruthCore.Logic.NamingAssent.Control
open TruthCore.Results.Causality

private abbrev described (I D : TransferRole → Prop) :=
  Described model false profile transferAct potency (transferMore true) prior component
    composite matterForm infinite eternal I D

/-- Use the description itself as one possible extension. The uniqueness
claim below is proved for arbitrary predicates passing all three tests. -/
private theorem possible (I D : TransferRole → Prop) : admissible I D (described I D) := by
  refine ⟨fun _ h => h, fun _ h => h.1.2.2.2.1, ?_⟩
  rintro _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩
  exact h

theorem test : Control.Test := by
  obtain ⟨_, retained, source, _, _, _, causes, _⟩ :=
    RootPositiveIntellectWillControl.checks Classical.em
  obtain ⟨_, _, _, genus, existing, direct, approach, being, _, _, transfer, _, _, first,
    noPart, _⟩ := retained
  obtain ⟨hp, good, same, simple, priorRoot, immaterial, remote, _⟩ := source
  have root : NecessaryActualRootAt model false := ⟨.source, hp.1, hp.2.1⟩
  have path := DirectRootSupply.path model false grades direct
  obtain ⟨x, hx, _, nominal, names, _⟩ := WholeDescription.boundary model false grades
    component root Classical.em first genus existing path approach being transfer noPart
  obtain rfl := hp.2.2.1 x hx
  have richIff (I D : TransferRole → Prop) (will : WillFollowsIntellectReading I D) :
      rich I D ↔ I .source := by
    constructor
    · rintro ⟨y, ⟨hy, _, _, _, _, _, _, _, _, _, hi, _⟩, _⟩
      exact (hp.2.2.1 y hy.1) ▸ hi
    · intro hi
      exact RootDescription.describe model false profile transferAct potency (transferMore true)
        prior component composite matterForm infinite eternal I D
        ⟨.source, hp, good, same, simple, priorRoot, immaterial, remote, hi, will _ hi⟩
        (fun _ _ h => h.elim) (fun _ _ h => h.2) (fun _ h => h) (fun _ _ => trivial)
  have exactName (I D : TransferRole → Prop) (will : WillFollowsIntellectReading I D)
      (N : TransferRole → Prop) (ok : admissible I D N) (y : TransferRole) :
      N y ↔ y = .source ∧ I .source := by
    constructor
    · intro h
      have eq := nominal.2.2.2.2 y (ok.2.1 y h)
      exact ⟨eq, eq ▸ ok.2.2 y h⟩
    · rintro ⟨rfl, hi⟩
      exact (names N).mp (naming model false profile transferAct potency (transferMore true)
        prior component composite matterForm infinite eternal I D N
        ((richIff I D will).mpr hi) ok.1)
  refine ⟨nominal, ?_, ?_, fun I D hw => ⟨richIff I D hw, ⟨_, possible I D⟩, exactName I D hw⟩,
    ⟨fun b => described (mind b) (mind b), fun _ => possible _ _⟩, ?_⟩
  · intro b
    refine ⟨Or.inl rfl, causes, ?_⟩
    intro uniform
    have h := uniform .recipient (by unfold matterForm; decide)
      (fun _ h => TransferRole.noConfusion h.1)
    exact h.elim (fun h => TransferRole.noConfusion h) (fun h => TransferRole.noConfusion h.2)
  · refine ⟨?_, .source, immaterial, remote⟩
    rintro _ (eq | ⟨bad, _⟩)
    · exact eq
    · cases bad
  · intro N ok
    have named (b : Bool) (x : TransferRole) : N b x ↔ x = .source ∧ b = true := by
      rw [exactName _ _ (fun _ h => h) _ (ok b)]
      simp [mind]
    constructor
    · intro i
      ext b
      by_cases last : i = 10
      · subst i
        rw [ite_eq_left rfl]
        exact (names (N b)).trans ((named b .source).trans (and_iff_right rfl))
      rw [ite_eq_right last]
      refine iff_of_true ?_ (mem_univ _)
      fin_cases i
      · exact root
      · exact Classical.em
      · exact first
      · exact genus
      · exact existing
      · exact path
      · exact approach
      · exact being
      · exact transfer
      · exact noPart
      · exact (last rfl).elim
    · ext b
      exact ⟨fun ⟨x, h⟩ => ((named b x).mp h).2, fun hb =>
        ⟨.source, (named b .source).mpr ⟨rfl, hb⟩⟩⟩

theorem answers (h : Control.Test) : Control.Answers := by
  intro N ok μ prob weight C
  obtain ⟨ev, eq⟩ := h.2.2.2.2.2 N ok
  have yes : true ∈ C := by unfold C; rw [eq]; exact mem_singleton true
  have no : false ∉ C := by unfold C; rw [eq]; decide
  refine ⟨?_, (InvestigatorAssent.cheapSuspension μ (fun b => b ∈ C) true false yes no
    (weight true) (weight false)).2, ?_⟩
  · intro i
    have stable := InvestigatorAssent.stableAnswer μ weight true (fun s => s ∈ events N i)
    rw [TruthCore.Results.Explanation.InquiryPresence.inquiry.1 Bool univ _ Set.univ_nonempty]
      at stable
    simp only [ofPred_mem_eq] at stable
    rw [← stable, ev i]
    by_cases h : i = 10 <;> simp [h]
  · intro k f a r aims code actual hk cap std ord goal
    have mass : μ.real C = μ.real {true} := congrArg μ.real eq
    have other := measureReal_compl (μ := μ) (Set.toFinite C).measurableSet
    rw [probReal_univ, mass] at other
    constructor
    · constructor
      · intro verdict
        have small := verdict.2.2.2.1.2
        rw [mass] at small
        norm_num [error] at small
        linarith
      · intro high
        have bound : Budget μ k univ (events N) := by
          refine ⟨prob, hk, cap, ?_⟩
          have loss (i : Fin 11) : 1 - μ.real (events N i ∪ univᶜ) =
              if i = 10 then 1 - μ.real {true} else 0 := by
            rw [ev, compl_univ, union_empty]
            split
            · rfl
            · rw [probReal_univ, sub_self]
          simp_rw [loss]
          rw [probReal_univ]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          linarith
        exact InvestigatorAssent.assent (fun _ => model) (fun _ => false) (fun _ => grades)
          (fun _ => component) N μ k univ f a r aims code actual bound std ord goal
    · constructor
      · intro denied
        have small := ((std.2 Cᶜ).2.2.2.mp denied.1.2.2.2).2
        rw [other] at small
        norm_num [error] at small
        linarith
      · intro low
        exact InvestigatorAssent.reason std ord goal Cᶜ
          (InvestigatorAssent.wins cap (by rw [other]; linarith))

end TruthCore.Results.Logic.NamingAssent
