module

public import TruthCore.Causality.LearningOrigin

@[expose] public section

namespace TruthCore.Results.Causality.LearningOrigin
open TruthCore.Causality.LearningOrigin
open TruthCore.Causality.JointGroups (Exercise)
open TruthCore.Causality.ExerciseContribution (Step)
open TruthCore.Causality.AcquiredHistoryTransfer (CoveredAncestry)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Logic (ExcludedMiddle)

theorem origin {W B T R E I S : Type} (m : Exercise B E I S) (sel : B → E → Prop)
    (F : GradesFrame W B T R) (em : ExcludedMiddle) (ends : Terminating m sel)
    (sit : Situated m sel F) :
    OriginAlternative m sel F := by
  intro a v hv
  rcases em (∃ u, m.bearer u = a ∧ Relation.TransGen (Step m) u v) with path | no
  · exact Or.inl path
  obtain ⟨all, other, actual⟩ := sit a v hv
  obtain ⟨u, past, start⟩ := TruthCore.Logic.RootDescent.acc_exists_minimal
    (P := fun z => Relation.ReflTransGen (Step m) z v)
    (fun _ _ => em _) (ends a v hv) .refl
  refine Or.inr ⟨⟨u, past, fun z edge => start z edge (.head edge past)⟩, ?_⟩
  intro t ht
  have ne : m.bearer t ≠ a := by
    intro eq
    rcases ht.1.cases_head with rfl | ⟨w, step, rest⟩
    · exact other eq
    · exact no ⟨t, eq, .head' step rest⟩
  exact ⟨ne, all _ ne (actual t ht.1)⟩

theorem ancestry {W B T R E I S : Type} (m : Exercise B E I S) (sel : B → E → Prop)
    (F : GradesFrame W B T R) (split : OriginAlternative m sel F)
    (indep : IndependentStarts m sel F) :
    CoveredAncestry m sel := by
  intro a v hv
  rcases split a v hv with path | ⟨⟨u, hu⟩, cost⟩
  · exact path
  obtain ⟨ne, edge⟩ := cost u hu
  exact (indep a v hv u hu ⟨a, Ne.symm ne, edge⟩).elim

end TruthCore.Results.Causality.LearningOrigin
