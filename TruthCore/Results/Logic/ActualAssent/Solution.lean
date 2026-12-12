module

public import TruthCore.Logic.ActualAssent
public import TruthCore.Results.Logic.JointAssent.Solution
import Mathlib.Tactic.FinCases

@[expose] public section
namespace TruthCore.Results.Logic.ActualAssent
open TruthCore.Logic.ActualAssent
open TruthCore.Logic.InvestigatorAssent
open TruthCore.Case.Catholicism (GodExists)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Results.Explanation.RootAlternation.Coverage.Naming (godExists named)
open MeasureTheory Set

/-- Auxiliary profile for applying the previous criterion. Only the first
input reads accessibility. Reading it with identity accessibility gives
exactly actual roothood. The modal rival still uses the original profile. -/
private def localOnly {W B : Type} (m : Profile W B) : Profile W B :=
  {m with ontic := {m.ontic with frame := ⟨Eq⟩}}

private theorem adapt {Ω W B V T R : Type} (m : Ω → Profile W B) (w : Ω → W)
    (G : Ω → GradesFrame V B T R) (part : Ω → B → B → Prop) (name : Ω → B → Prop) :
    inputs (fun s => localOnly (m s)) w G part name = actualInputs m w G part name := by
  funext i
  fin_cases i
  · ext s
    constructor
    · rintro ⟨x, h, _⟩
      exact ⟨x, h⟩
    · rintro ⟨x, h⟩
      exact ⟨x, h, fun _ hv => (show w s = _ from hv) ▸ h.1.2⟩
  all_goals rfl

theorem comparison : Comparison := by
  intro Ω W B V T R _ _ _ m w G part name μ prob N A K J C D L extra
  have split : K = J ∩ N 0 := by
    ext s
    constructor
    · intro h
      have all := mem_iInter.mp h
      refine ⟨mem_iInter.mpr fun i => ?_, all 0⟩
      by_cases hi : i = 0
      · subst i
        obtain ⟨x, hr, _⟩ := all 0
        exact ⟨x, hr⟩
      · simpa only [A, actualInputs, Function.update_of_ne hi] using all i
    · rintro ⟨j, n⟩
      apply mem_iInter.mpr
      intro i
      by_cases hi : i = 0
      · exact hi.symm ▸ n
      · simpa only [A, actualInputs, Function.update_of_ne hi] using mem_iInter.mp j i
  have sub : K ⊆ J := split.symm ▸ inter_subset_left
  have reach : J ⊆ C := by
    intro s h
    have e := mem_iInter.mp h
    exact godExists (m s) (w s) (G s) (part s) (name s)
      (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) (e 9) (e 10)
  have identify (s) (j : s ∈ J) (x) (hx : ActualRoot (m s) (w s) x) : name s x := by
    have e := mem_iInter.mp j
    exact named (m s) (w s) (G s) (part s) (name s) x hx
      (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) (e 9) (e 10)
  have restore : J ∩ D ⊆ K := by
    rintro s ⟨j, d⟩
    obtain ⟨x, hx⟩ := mem_iInter.mp j 0
    rw [split]
    exact ⟨j, x, hx, d x (identify s j x hx)⟩
  have price : 1 - μ.real K = L + extra := by
    unfold L extra
    rw [measureReal_sdiff sub (Set.toFinite K).measurableSet]
    ring
  have bound : extra ≤ 1 - μ.real D := by
    have disjoint : J \ K ⊆ Dᶜ := fun _ h d => h.2 (restore ⟨h.1, d⟩)
    simpa only [measureReal_compl (Set.toFinite D).measurableSet, probReal_univ] using
      measureReal_mono (μ := μ) disjoint
  have result : 1 - μ.real C = L - μ.real (C \ J) := by
    unfold L
    rw [measureReal_sdiff reach (Set.toFinite J).measurableSet]
    ring
  refine ⟨split, reach, Subset.antisymm (subset_inter restore inter_subset_right)
    (fun _ h => ⟨sub h.1, h.2⟩), ?_, price, bound, result, ?_⟩
  · intro one
    apply Subset.antisymm restore
    intro s h
    obtain ⟨x, hx, hn⟩ := mem_iInter.mp h 0
    exact ⟨sub h, fun y hy => (one s h x (identify s (sub h) x hx) y hy).symm ▸ hn⟩
  intro k f a r aims code here hk cap std ord goal
  obtain ⟨_, _, _, strong, _, ruleN⟩ := JointAssent.criterion Ω W B V T R m w G part name μ
  have alt := JointAssent.criterion Ω W B V T R (fun s => localOnly (m s)) w G part name μ
  dsimp only at alt
  rw [adapt] at alt
  obtain ⟨_, _, _, weak, endLoss, ruleA⟩ := alt
  obtain ⟨vA, _, c, _⟩ := ruleA k f a r aims code here hk cap std ord goal
  have vN := (ruleN k f a r aims code here hk cap std ord goal).1
  rw [← weak] at vA
  rw [← strong, price] at vN
  rw [← endLoss, result] at c
  refine ⟨vA, vN, c, fun full => ?_⟩
  have zero : extra = 0 := le_antisymm (by simpa [full] using bound) measureReal_nonneg
  rw [vA, vN, zero, add_zero]

end TruthCore.Results.Logic.ActualAssent
