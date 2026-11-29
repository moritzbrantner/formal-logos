module

public import TruthCore.Causality.FunctionHistoryControls

@[expose] public section

namespace TruthCore.Results.Causality.FunctionHistory.ControlProofs

open TruthCore.Causality.FunctionHistory

theorem mechanismCalibration
    (hAcq : AcquisitionConsequence MechanismControl.history)
    (hAdapter : HistoryAdapter.Certificate MechanismControl.history) :
    MechanismControl.Certificate := by
  refine ⟨by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by unfold RetentionLink; decide +kernel,
    by unfold Selected; decide +kernel,
    by unfold Selected; decide +kernel,
    by unfold Selected; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by change Selected MechanismControl.history (2, true); unfold Selected; decide +kernel,
    by change ¬(0 < challengeReserve (MechanismControl.history.input 2 true)); decide +kernel,
    hAcq, hAdapter⟩
  intro i
  rfl

open CoverageControl

theorem coverageControls : CoverageControl.Certificate := by
  have finiteAccessible : ∀ f : Fin 3,
      Acc (FunctionAncestry finite () finiteOutput) f := by
    intro f
    refine TruthCore.Logic.RootDescent.acc_of_map (fun n : Fin 3 => n.val) ?_
      (Nat.lt_wfRel.wf.apply f.val)
    intro a b hab
    obtain ⟨e, _, hae, heb⟩ := hab
    exact Nat.lt_trans hae heb
  have infiniteHistorical : HistoricalCoverage infinite () infiniteFunction infiniteOutput := by
    intro f hf
    refine ⟨f + 1, ?_, ?_⟩
    · change f % 2 = 0 at hf
      change (f + 1) % 2 = 1
      omega
    · change f < f + 1
      omega
  have infiniteCovered : GroundingActivityCovered infinite ()
      infiniteFunction infiniteOutput := by
    intro f e _ he _
    refine ⟨e + 1, ?_, ?_⟩
    · change e % 2 = 1 at he
      change (e + 1) % 2 = 0
      omega
    · change e < e + 1
      omega
  refine ⟨by unfold HistoricalCoverage finite narrow finiteOutput; decide +kernel,
    ⟨2, rfl, finiteAccessible 2⟩,
    by unfold GroundingActivityCovered finite narrow finiteOutput; decide +kernel,
    by unfold GroundingActivityCovered finite broad finiteOutput; decide +kernel,
    ⟨0, Or.inl rfl, finiteAccessible 0⟩,
    by unfold HistoricalCoverage finite broad finiteOutput; decide +kernel,
    infiniteHistorical, infiniteCovered, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · intro p q hpq
    exact Nat.lt_asymm hpq
  · intro p q r hpq hqr
    exact Nat.lt_trans hqr hpq
  · rintro ⟨f, hf, hAcc⟩
    apply (TruthCore.Logic.RootDescent.acc_not_of_inherited
      (P := CoverageControl.infiniteFunction) ?_ hAcc) hf
    intro x hx
    obtain ⟨e, he, hex⟩ := infiniteHistorical x hx
    obtain ⟨g, hg, hge⟩ := infiniteCovered x e hx he hex
    exact ⟨g, ⟨e, he, hge, hex⟩, hg⟩

end TruthCore.Results.Causality.FunctionHistory.ControlProofs
