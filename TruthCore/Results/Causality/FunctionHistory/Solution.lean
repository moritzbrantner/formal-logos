module

public import TruthCore.Causality.FunctionHistoryControls
public import TruthCore.Results.Causality.FunctionHistory.ControlProofs

/-! Checked history and coverage diagnostics; analyst formulations. -/

@[expose] public section
namespace TruthCore.Results.Causality.FunctionHistory

open TruthCore.Causality.FunctionHistory
open TruthCore.Explanation.PSRStrength (Arena)
open TruthCore.Logic.RootDescent

theorem retentionLaws (h : History) : RetentionLaws h := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨n, v⟩
    cases n <;> simp [Selected, present, selection]
  · rintro ⟨n, v⟩ ⟨m, u⟩
    simp [RetentionLink, selection, TruthCore.Teleonomy.retained, benefit,
      Prod.mk.injEq, and_assoc]
  · intro n v
    simp [retentionProbe, selection, TruthCore.Teleonomy.retained]

private theorem selectedPredecessor (h : History) (t : Token) (hs : Selected h t) :
    ∃ parent, RetentionLink h parent t := by
  rcases t with ⟨n, v⟩
  cases n with
  | zero => exact False.elim hs
  | succ n => exact ⟨(n, v), rfl, rfl, hs⟩

private theorem retentionAccessible (h : History) : WellFounded (RetentionLink h) :=
  wellFounded_of_map Prod.fst
    (fun _ _ hp => by rw [hp.1]; exact Nat.lt_succ_self _) Nat.lt_wfRel.wf

theorem acquisitionBoundary (h : History) (hSome : SomeSelected h) :
    AcquisitionConsequence h := by
  classical
  obtain ⟨t, hs⟩ := hSome
  let mark := fun child => ∀ parent, RetentionLink h parent child → Selected h parent
  obtain ⟨child, hChild, hStop⟩ := acc_exists_unmarked
    (P := Selected h) (Mark := mark)
    (fun child _ => Classical.em (mark child))
    (fun child hc hm => by
      obtain ⟨parent, hp⟩ := selectedPredecessor h child hc
      exact ⟨parent, hp, hm parent hp⟩)
    ((retentionAccessible h).apply t) hs
  change ¬ (∀ parent, RetentionLink h parent child → Selected h parent) at hStop
  simp only [not_forall] at hStop
  obtain ⟨parent, hLink, hParent⟩ := hStop
  exact ⟨⟨parent, child, hLink, hChild, hParent⟩,
    fun hp => hParent (hp parent child hLink hChild)⟩

theorem preservationAudit (h : History) : PreservationAudit h := by
  constructor
  · intro hp hs
    exact (acquisitionBoundary h hs).2 hp
  · intro hn parent child _ hChild
    exact False.elim (hn ⟨child, hChild⟩)

theorem coverageFork {W B F : Type} (A : Arena W B F) (w : W)
    (Eligible Output : F → Prop)
    (hAccessible : AccessibleFunction A w Eligible Output) :
    CoverageFork A w Eligible Output := by
  classical
  by_cases hHistory : HistoricalCoverage A w Eligible Output
  · right
    intro hActivity
    obtain ⟨f, hf, hAcc⟩ := hAccessible
    exact acc_not_of_inherited
      (fun f hf => by
        obtain ⟨e, he, hef⟩ := hHistory f hf
        obtain ⟨g, hg, hge⟩ := hActivity f e hf he hef
        exact ⟨g, ⟨e, he, hge, hef⟩, hg⟩) hAcc hf
  · exact Or.inl hHistory

theorem historyAdapter (h : History) : HistoryAdapter.Certificate h := by
  have hHistory : HistoricalCoverage (HistoryAdapter.arena h) ()
      (HistoryAdapter.eligible h) (HistoryAdapter.output h) := by
    rintro ⟨t, phase⟩ ⟨rfl, hs⟩
    obtain ⟨parent, hp⟩ := selectedPredecessor h t hs
    obtain ⟨_, hPresent, _, hBenefit⟩ := (retentionLaws h).2.1 parent t |>.mp hp
    exact ⟨(parent, .output), ⟨rfl, hPresent, by simpa [benefit] using hBenefit⟩, hp⟩
  have hRank : ∀ g f,
      FunctionAncestry (HistoryAdapter.arena h) () (HistoryAdapter.output h) g f →
        g.1.1 < f.1.1 := by
    rintro ⟨g, gp⟩ ⟨f, fp⟩ ⟨⟨e, ep⟩, ⟨rfl, _, _⟩, hge, hef⟩
    cases gp <;> cases fp <;> simp only [HistoryAdapter.arena] at hge hef
    rcases hge with ⟨rfl, _, _, _⟩
    rw [hef.1]
    exact Nat.lt_succ_self _
  have hWF := wellFounded_of_map (fun f : HistoryAdapter.Fact => f.1.1)
    hRank Nat.lt_wfRel.wf
  refine ⟨hHistory, hRank, ?_⟩
  rintro ⟨t, hs⟩
  have hAccessible : AccessibleFunction (HistoryAdapter.arena h) ()
      (HistoryAdapter.eligible h) (HistoryAdapter.output h) :=
    ⟨(t, .function), ⟨rfl, hs⟩, hWF.apply _⟩
  exact ⟨hAccessible, (coverageFork _ _ _ _ hAccessible).resolve_left
    (fun hn => hn hHistory)⟩

theorem mechanismCalibration : MechanismControl.Certificate := by
  apply ControlProofs.mechanismCalibration
  · apply acquisitionBoundary
    exact ⟨(1, true), by unfold Selected; decide +kernel⟩
  · exact historyAdapter _

theorem coverageControls : CoverageControl.Certificate := by
  exact ControlProofs.coverageControls

end TruthCore.Results.Causality.FunctionHistory
