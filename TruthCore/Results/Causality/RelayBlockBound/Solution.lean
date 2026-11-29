module

public import TruthCore.Causality.RelayBlockBound
public import TruthCore.Results.Causality.QuantitativeTransferPaths.Solution

/-! #2103 slice 1: the #1908 relay calculation. The uniqueness clause reuses
`QuantitativeTransferPaths.vanishingTail` for the difference of two bounded
balancing flows. -/

@[expose] public section
noncomputable section

namespace TruthCore.Results.Causality.RelayBlockBound

open TruthCore.Causality.RelayBlockBound

private theorem block_eq (P : Outputs) :
    ∀ k, PassiveBlock P k → P 0 = P k / 2^k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    have hk : P 0 = P k / 2^k := ih (fun i hi => h i (by omega))
    rw [hk, h k (by omega), pow_succ]
    field_simp

theorem block_bound (P : Outputs) (M : ℝ) (k : ℕ) (cap : Capped P M)
    (passive : PassiveBlock P k) : P 0 ≤ M / 2^k := by
  rw [block_eq P k passive]
  exact div_le_div_of_nonneg_right (cap k) (by positivity)

private def twoBlock : Outputs := fun i => if i = 0 then 1 else if i = 1 then 2 else 4

private theorem cell_balance : CellBalance cellFlow cells := by
  intro i
  simp only [cellFlow, cells, pow_succ]
  ring

private theorem cell_unique (P : Outputs) (M : ℝ) (hb : ∀ i, |P i| ≤ M)
    (hP : CellBalance P cells) : P = cellFlow := by
  let d : Outputs := fun i => P i - cellFlow i
  have hd : ∀ i, d i = (fun _ => (1/2 : ℝ)) i * d (i+1) := by
    intro i
    simp only [d]
    rw [hP i, cell_balance i]
    ring
  have hdb : ∀ i, |d i| ≤ M + 1 := by
    intro i
    have h1 : |cellFlow i| ≤ 1 := by
      simp only [cellFlow, abs_pow]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    calc |d i| = |P i - cellFlow i| := rfl
      _ ≤ |P i| + |cellFlow i| := abs_sub _ _
      _ ≤ M + 1 := add_le_add (hb i) h1
  have htail : ∀ n, Filter.Tendsto
      (fun k => ∏ j ∈ Finset.range k, (fun _ => (1/2 : ℝ)) (n+j))
      Filter.atTop (nhds 0) := by
    intro n
    simp only [Finset.prod_const, Finset.card_range]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have zero := TruthCore.Results.Causality.QuantitativeTransferPaths.vanishingTail
    d (fun _ => 1/2) (M + 1) (fun _ => by norm_num) hdb hd htail
  funext i
  have := zero i
  simp only [d] at this
  linarith

theorem relayCertificate : RelayCertificate := by
  refine ⟨block_bound, ?_, ?_, ?_, ?_⟩
  · intro P cap passive h
    have := block_bound P 4 3 cap passive
    rw [h] at this
    norm_num at this
  · refine ⟨twoBlock, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [twoBlock]
      split_ifs <;> norm_num
    · intro i
      simp only [twoBlock]
      split_ifs <;> norm_num
    · intro i hi
      interval_cases i <;> norm_num [twoBlock]
    · simp [twoBlock]
    · intro h
      have := h 2 (by omega)
      norm_num [twoBlock] at this
  · refine ⟨fun _ => rfl, fun _ => rfl, fun _ => by norm_num, fun _ => by norm_num⟩
  · refine ⟨cell_balance, by simp [cellFlow], by simp [cells], cell_unique⟩

end TruthCore.Results.Causality.RelayBlockBound
