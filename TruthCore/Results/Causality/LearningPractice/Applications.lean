module

public import TruthCore.Results.Causality.LearningPractice.Solution
public import TruthCore.Results.Causality.ComponentDependence.Solution
public import TruthCore.Results.Causality.RootAccuracy.Solution

/-! Worked applications. The two live histories disagree on sufficiency
for arbitrary names, even though a fixed nonempty name can fit both. -/
@[expose] public section

namespace TruthCore.Results.Causality.LearningPractice.Applications
open TruthCore.Causality.LearningPractice
open TruthCore.Causality.LearningOrigin
open TruthCore.Causality.RootPositiveIntellectWillControl (component)
open TruthCore.Causality.RootAccuracy
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.FoundationPreference
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Case.Catholicism
open TruthCore.Case.Catholicism.TransferRole
open TruthCore.Explanation.InquiryPresence
open TruthCore.Results.Explanation.InquiryPresence (criterion)

theorem route (em : ExcludedMiddle) (b : Bool) (n : TransferRole → Prop)
    (name : names b n) (h : IndependentStarts (run b) selected (frame b)) :
    GodExists n ∧ OverSuspension n ∧ ∀ f : Frame, Licensed f → BeliefComparison n f := by
  obtain ⟨_,_,ends,sit,targets,warrant,pop,roster,genus,existsAct,ground,grades,being,dep,_⟩ :=
    comparison.2.2.2 b
  have paths := LearningOrigin.ancestry _ _ _ (LearningOrigin.origin _ _ _ em ends sit) h
  have tr := AcquiredHistoryTransfer.transferFromCoveredHistories (run b) selected skill
    (frame b).InAct (frame b).CausesIn (frame b).esse paths targets warrant
  have yes := ComponentDependence.godExists scene () (frame b) component n pop roster em
    genus existsAct ground grades being tr dep name
  exact ⟨yes, RootAccuracy.affirmative n yes, fun f standard =>
    RootAccuracy.comparative n f (RootAccuracy.againstDenial n (RootJudgment.positive n yes))
      standard⟩

theorem namingScope :
    (∀ b, names b (· = source) ∧ GodExists (· = source)) ∧
    names false (fun _ => False) ∧ ¬ GodExists (fun _ : TransferRole => False) := by
  have rule (b : Bool) : ∀ n, names b n ↔ (b = true → n source) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,naming,_⟩ := comparison.2.2.2 b
    exact naming
  exact ⟨fun b => ⟨(rule b _).mpr (fun _ => rfl), source,rfl⟩,
    (rule false _).mpr (fun e => Bool.noConfusion e), fun ⟨_,h⟩ => h⟩

theorem required (live : Set Bool) (hne : live.Nonempty) :
    (AssentRequired live transfer ↔ ∀ b ∈ live, IndependentStarts (run b) selected (frame b)) ∧
    (AssentRequired live sufficient ↔ ∀ b ∈ live, IndependentStarts (run b) selected (frame b)) := by
  have same (b : Bool) :
      (transfer b ↔ IndependentStarts (run b) selected (frame b)) ∧
      (sufficient b ↔ IndependentStarts (run b) selected (frame b)) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,starts,_,tr,_,_,suff⟩ :=
      comparison.2.2.2 b
    exact ⟨tr.trans starts.symm, suff.trans starts.symm⟩
  rw [criterion _ _ _ hne, criterion _ _ _ hne]
  exact ⟨⟨fun h b hb => (same b).1.mp (h b hb), fun h b hb => (same b).1.mpr (h b hb)⟩,
    ⟨fun h b hb => (same b).2.mp (h b hb), fun h b hb => (same b).2.mpr (h b hb)⟩⟩

end TruthCore.Results.Causality.LearningPractice.Applications
