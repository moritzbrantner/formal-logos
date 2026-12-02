import TruthCore.Logic.StoppingRuleDominance

namespace TruthCore.Results.Logic.StoppingRuleDominance

open TruthCore.Logic.ParetoDominance (StrictlyDominates coverage unsupported WarrantedExplains CopyOf)
open TruthCore.Logic.StoppingRuleDominance

namespace Detail

open Foundations Foundations.Item TruthCore.Explanation.PSRStrength

set_option synthInstance.maxSize 4096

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

end Detail

/-- Pareto dominance of foundations under three declared stopping rules (#2315,
slice 2): general laws (slice 1 is rule 1, monotone rules preserve the matched
extension, rule 3 raises no question for declared stops) and the side-by-side
comparison of foundations for one contingent explanandum. -/
theorem certificate : TruthCore.Logic.StoppingRuleDominance.Certificate := by
  sorry

end TruthCore.Results.Logic.StoppingRuleDominance
