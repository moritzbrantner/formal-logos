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

open TruthCore.Causality.AcquiredHistoryTransfer (CoveredAncestry)
open TruthCore.Causality.ExerciseContribution (Step)
open TruthCore.Causality.LearningPractice.Event

/-- Restrict attention to the coach's later improvement. One productive
branch comes from the source and another starts in the dependent coach. -/
theorem oneBranch :
    let sel := fun (a : TransferRole) (v : Event) => a = source ∧ v = improvement
    CoveredAncestry (run false) sel ∧ ¬ IndependentStarts (run false) sel (frame false) := by
  have edge {u v : Event} (ne : v ≠ drive) (h : contributes false u v) : Step (run false) u v :=
    ⟨rfl,rfl,v,⟨ne,ne⟩,rfl,h⟩
  have a : Step (run false) coach practice := edge (by decide) rfl
  have b : Step (run false) practice mastery := edge (by decide) rfl
  have c : Step (run false) mastery improvement := edge (by decide) (.inl rfl)
  have first : FirstInput (run false) improvement coach := by
    refine ⟨((Relation.ReflTransGen.single a).tail b).tail c, ?_⟩
    rintro z ⟨_,_,g,_,eq,h⟩
    change g = coach at eq
    subst g
    exact Bool.noConfusion (show false = true from h.2)
  obtain ⟨_,_,_,sit,_⟩ := comparison.2.2.2 false
  have all := (sit source improvement ⟨rfl,.inr (.inl rfl)⟩).1
  constructor
  · rintro a v ⟨rfl,rfl⟩
    exact ⟨drive,rfl,.single (edge (by decide) (.inr rfl))⟩
  · intro h
    exact h source improvement ⟨rfl,rfl⟩ coach first
      ⟨source,by decide,all supporter (by decide) trivial⟩

open TruthCore.Causality.JointGroups (Exercise)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Mereology.UniversalFusionBoundary (DistinctCause)

/-- Cost of the proposed bridge. The conclusion about the source is
indexed by starts, so it adds nothing when there is no such event. -/
theorem startsAtSource {W B T R E I S : Type} (m : Exercise B E I S)
    (sel : B → E → Prop) (F : GradesFrame W B T R)
    (em : ExcludedMiddle) (sit : Situated m sel F) :
    IndependentStarts m sel F ↔
      ∀ a v, sel a v → ∀ u, FirstInput m v u →
        m.bearer u = a ∧ ¬ DistinctCause (fun c x => F.CausesIn c x F.esse) a := by
  constructor
  · intro h a v hv u first
    have free := h a v hv u first
    obtain ⟨all, _, actual⟩ := sit a v hv
    rcases em (m.bearer u = a) with eq | ne
    · exact ⟨eq, eq ▸ free⟩
    · exact (free ⟨a,Ne.symm ne,all _ ne (actual u first.1)⟩).elim
  · intro h a v hv u first
    obtain ⟨eq,free⟩ := h a v hv u first
    rw [eq]
    exact free

end TruthCore.Results.Causality.LearningPractice.Applications
