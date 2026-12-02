module

public import TruthCore.Logic.StoppingRuleDominance

@[expose] public section

namespace TruthCore.Results.Logic.StoppingRuleDominance

open TruthCore.Logic.ParetoDominance (StrictlyDominates coverage unsupported WarrantedExplains CopyOf)
open TruthCore.Logic.StoppingRuleDominance

namespace Detail

open Foundations Foundations.Item TruthCore.Explanation.PSRStrength

set_option synthInstance.maxSize 4096

private theorem le_iff {stop : StopRule Item} {T U : Set Item} :
    prof stop T ≤ prof stop U ↔
      coverage arena 0 anyFact Q T ⊆ coverage arena 0 anyFact Q U ∧
        unresolvedBy arena 0 anyFact stop U ⊆ unresolvedBy arena 0 anyFact stop T ∧
          unsupported anyFact U ⊆ unsupported anyFact T :=
  Iff.rfl

private theorem eq_iff {stop : StopRule Item} {T U : Set Item} :
    prof stop T = prof stop U ↔
      coverage arena 0 anyFact Q T = coverage arena 0 anyFact Q U ∧
        unresolvedBy arena 0 anyFact stop T = unresolvedBy arena 0 anyFact stop U ∧
          unsupported anyFact T = unsupported anyFact U := by
  simp [prof, profileBy, Prod.ext_iff]

macro "settle" : tactic => `(tactic| (
  all_goals try simp only [StrictlyDominates, le_iff, eq_iff]
  all_goals simp only [coverage, unresolvedBy, unsupported, WarrantedExplains, CopyOf,
    Contingent, Access, arena, anyFact, Q, rule1, rule2none, rule2nec, rule3, contingentOnly,
    intrinsicOnly, ownCriterion, noIntrinsic, necessaryIntrinsic, statedCriterion,
    necessaryCriterion, rule3mismatch, TruthCore.Explanation.StoppingPoints.NecessaryFact,
    TruthCore.Explanation.StoppingPoints.Terminal,
    Set.subset_def, Set.ext_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_empty_iff_false, ne_eq]
  all_goals decide))

theorem part1 : StrictlyDominates (prof rule1 {np}) (prof rule1 {b}) ∧
    StrictlyDominates (prof rule1 {np}) (prof rule1 ∅) ∧
    ¬ prof rule1 {b} ≤ prof rule1 ∅ ∧ ¬ prof rule1 ∅ ≤ prof rule1 {b} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> settle

theorem part2 : ¬ prof rule2none {np} ≤ prof rule2none {b} ∧
    ¬ prof rule2none {b} ≤ prof rule2none {np} ∧
    ¬ prof rule2none {np} ≤ prof rule2none ∅ ∧ ¬ prof rule2none ∅ ≤ prof rule2none {np} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> settle

theorem part3 : StrictlyDominates (prof rule2nec {np}) (prof rule2nec {b}) ∧
    StrictlyDominates (prof rule2nec {np}) (prof rule2nec ∅) := by
  refine ⟨?_, ?_⟩ <;> settle

theorem part4 : prof rule3 {np} = prof rule3 {b} ∧ prof rule3 {ni} = prof rule3 {b} ∧
    StrictlyDominates (prof rule3 {np}) (prof rule3 ∅) ∧
    StrictlyDominates (prof rule3 {b}) (prof rule3 ∅) ∧
    StrictlyDominates (prof rule3mismatch {np}) (prof rule3mismatch {b}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> settle

theorem part4b : ∀ T r, rule2nec T r ↔ rule1 T r := by
  intro T r
  cases r <;> settle

theorem part4c : ¬ prof rule2none {b} ≤ prof rule2none ∅ ∧
    ¬ prof rule2none ∅ ≤ prof rule2none {b} ∧
    ¬ prof rule2nec {b} ≤ prof rule2nec ∅ ∧ ¬ prof rule2nec ∅ ≤ prof rule2nec {b} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> settle

theorem part5 : prof rule1 {np} = prof rule1 {ni} ∧ prof rule2nec {np} = prof rule2nec {ni} ∧
    prof rule3 {np} = prof rule3 {ni} ∧
    ¬ prof rule2none {np} ≤ prof rule2none {ni} ∧ ¬ prof rule2none {ni} ≤ prof rule2none {np} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> settle

theorem part6 : DominatesUnderAll arena 0 anyFact anyFact familyNec Q {np} ∅ ∧
    ¬ DominatesUnderAll arena 0 anyFact anyFact familyNone Q {np} ∅ ∧
    ¬ DominatesUnderAll arena 0 anyFact anyFact familyNec Q {np} {b} ∧
    ¬ DominatesUnderAll arena 0 anyFact anyFact familyNone Q {np} {b} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro stop (rfl | rfl | rfl)
    · exact part1.2.1
    · exact part3.2
    · exact part4.2.2.1
  · intro h
    exact part2.2.2.2 (h rule2none (Or.inr (Or.inl rfl))).1
  · intro h
    exact (h rule3 (Or.inr (Or.inr rfl))).2 (le_of_eq part4.1)
  · intro h
    exact (h rule3 (Or.inr (Or.inr rfl))).2 (le_of_eq part4.1)

end Detail

/-- Pareto dominance of foundations under three declared stopping rules (#2315,
slice 2): general laws (slice 1 is rule 1, monotone rules preserve the matched
extension, rule 3 raises no question for declared stops) and the side-by-side
comparison of foundations for one contingent explanandum. -/
theorem certificate : TruthCore.Logic.StoppingRuleDominance.Certificate := by
  refine ⟨fun _ _ _ A a W S Q T => profileBy_contingentOnly A a W S Q T,
    fun _ _ _ A a => stopMonotone_contingentOnly A a,
    fun _ I => stopMonotone_intrinsicOnly I,
    fun _ _ _ _ _ _ _ _ _ _ _ hmono hsub hs hr hg => extension_dominatesBy hmono hsub hs hr hg,
    ownCriterion_notMonotone,
    ⟨Detail.part1, Detail.part2, Detail.part3, Detail.part4, Detail.part4b, Detail.part4c,
      Detail.part5, Detail.part6⟩⟩

end TruthCore.Results.Logic.StoppingRuleDominance
