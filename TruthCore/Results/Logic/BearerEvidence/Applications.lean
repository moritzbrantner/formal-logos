module

public import TruthCore.Results.Logic.BearerEvidence.Solution
public import TruthCore.Results.Explanation.InquiryPresence.Solution
public import TruthCore.Causality.ActualityImportControls

/-! Analyst applications. No probabilities are assigned. -/

@[expose] public section

namespace TruthCore.Results.Logic.BearerEvidence

open Set
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.Round2ExistenceAct (ActOfEsseSufficesForExistenceAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.AssertionRetorsion (OccurringThoughtIsRepresentedAsExisting)
open TruthCore.Logic.BearerEvidence
open TruthCore.Logic.InvestigatorAssent (inputs)
open TruthCore.Explanation.InquiryPresence (AssentRequired Permitted)
open TruthCore.Results.Explanation.InquiryPresence (inquiry)

/-- An actual performance is a direct local reason. Use the same episode in
each interpretation. Its representation may differ. Suppressing that event
removes this performance even if another episode repeats its content.
The ontic calibration of the performance is still an explicit premise. -/
theorem performance {Ω W B V T R E : Type} (live : Set Ω) (ne : live.Nonempty)
    (m : Ω → Profile W B) (w : Ω → W) (G : Ω → GradesFrame V B T R)
    (performs occurs : Ω → E → Prop) (rep : Ω → E → B) (e : E)
    (done : ∀ s ∈ live, performs s e)
    (counts : ∀ s i, performs s i → occurs s i)
    (represented : ∀ s ∈ live, OccurringThoughtIsRepresentedAsExisting (occurs s)
      ((m s).ontic.ExistsAt (w s)) (rep s))
    (contract : ∀ s ∈ live, ExistingInActAt (m s).ontic (G s).InAct (G s).esse (w s)) :
    let test := fun s (_ : B) (mask : B → Bool) =>
      performs s e ∧ mask (rep s e) = true
    (∀ s ∈ live, Local (m s) (w s) (test s) ∧ Detected (test s) (rep s e)) ∧
    AssentRequired live (fun s => (G s).InAct (rep s e) (G s).esse) := by
  classical
  intro test
  have seen (s : Ω) (hs : s ∈ live) : (m s).ontic.ExistsAt (w s) (rep s e) :=
    represented s hs e (counts s e (done s hs))
  refine ⟨?_, (inquiry.1 _ _ _ ne).mpr (fun s hs => contract s hs _ (seen s hs))⟩
  intro s hs
  constructor
  · intro _ a b same
    exact congrArg (fun v => performs s e ∧ v = true) (same _ (seen s hs))
  · exact ⟨⟨done s hs, rfl⟩, fun y => decide (y ≠ rep s e), by simp,
      fun y h => by simp [h], fun h => by simpa using h.2⟩

theorem general {Ω W B V T R : Type} (live : Set Ω) (ne : live.Nonempty)
    (m : Ω → Profile W B) (w : Ω → W) (G : Ω → GradesFrame V B T R)
    (part : Ω → B → B → Prop) (name : Ω → B → Prop)
    (report : Ω → B → (B → Bool) → Prop)
    (em : live ⊆ inputs m w G part name 1) (contract : live ⊆ inputs m w G part name 4)
    (fixed : ∀ s ∈ live, Local (m s) (w s) (report s))
    (coverage : ∀ s ∈ live, Coverage (G s) (report s)) :
    AssentRequired live (fun s => s ∈ inputs m w G part name 7) :=
  (inquiry.1 _ _ _ ne).mpr fun s hs =>
    being (m s) (w s) (G s) (report s) (em hs) (contract hs) (fixed s hs) (coverage s hs)

theorem bothReadings : ∀ a, Permitted univ (fun b => b ∈ Control.events 7) a := by
  have ev : Control.events 7 = {true} := tests.2.2.2.2.2.2.2.1 7
  rw [ev]
  exact inquiry.2.1 _ _ _ ⟨true, mem_univ _, rfl⟩ ⟨false, mem_univ _, by decide⟩

/-- A warning against fabricating a test. With both esse calibrations,
the mere existence of *some* such table is equivalent to the target.
Independent warrant must concern a specific realization and table. -/
theorem synthetic {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (em : ExcludedMiddle) (ex : ExistingInActAt m.ontic G.InAct G.esse w)
    (back : ActOfEsseSufficesForExistenceAt m.ontic G.InAct G.esse w) :
    (∃ report, Local m w report ∧ Coverage G report) ↔
      ActualityOnlyInsofarAsBeingReading G.InAct G.esse := by
  classical
  refine ⟨fun ⟨t, h, c⟩ => being m w G t em ex h c, ?_⟩
  intro h
  have existing := TruthCore.Causality.ActualityImportControls.existentialImportFromBeing back h
  refine ⟨fun x mask => m.ontic.ExistsAt w x ∧ mask x = true, ?_, ?_⟩
  · intro x a b same
    by_cases hx : m.ontic.ExistsAt w x
    · exact congrArg (fun v => m.ontic.ExistsAt w x ∧ v = true) (same _ hx)
    · simp [hx]
  · intro x r hr _
    exact ⟨⟨existing x r hr, rfl⟩, fun y => decide (y ≠ x), by simp,
      fun y h => by simp [h], fun h => by simpa using h.2⟩

/-- If the retained inputs are mere labels, even the absent referent passes.
The report disagrees on masks that agree throughout the actual inventory. -/
theorem labels :
    let t := fun (x : TruthCore.Causality.CalibratedCoverage.Controls.Bearer)
      (mask : _ → Bool) => mask x = true
    Coverage (Control.grades false) t ∧ ¬ Local Control.base () t ∧
      false ∉ Control.events 7 := by
  intro t
  have found (x) : Detected t x :=
    ⟨rfl, fun y => decide (y ≠ x), by simp, fun y h => by simp [h], by simp [t]⟩
  exact ⟨fun x _ _ _ => found x, fun fixed =>
    present Classical.em fixed .characterized (found .characterized),
    TruthCore.Causality.CalibratedCoverage.Controls.beingFails true false⟩

end TruthCore.Results.Logic.BearerEvidence
