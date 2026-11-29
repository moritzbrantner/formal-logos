module

public import TruthCore.Causality.QuantitativeTransferPaths

/-! The #1908 relay calculation (`docs/notes/contingency-receptivity-c2.md`,
"When additional links make a proposal worse"), typed for #2103 slice 1.

Relays are numbered from the meter (`i = 0`); `P i` is the steady output of
relay `i` over the stated interval. The calculation compares three ways an
endless line can bear on a terminal reading: a bound crossed by a finite
inspected block of purely passive half-loss relays, a lossless rule that
leaves the amount open, and half-loss relays with operating cells whose
balance and boundedness fix the terminal output. These are real-valued
surrogates for power transfer. Nothing here is existential giving, actuality
or causation of esse; the application to C2 (`6508c239`) is an open analogy. -/

@[expose] public section
noncomputable section

namespace TruthCore.Causality.RelayBlockBound

/-- Steady outputs of relays numbered from the meter (`i = 0`). -/
abbrev Outputs := ℕ → ℝ

/-- Every relay's output is at most the independently known cap `M`. -/
def Capped (P : Outputs) (M : ℝ) : Prop := ∀ i, P i ≤ M

/-- Relays `0, …, k-1` were inspected and are purely passive: each passes on
half the power it receives from the next relay upstream and adds nothing. -/
def PassiveBlock (P : Outputs) (k : ℕ) : Prop :=
  ∀ i, i < k → P i = (1/2) * P (i+1)

/-- Lossless relaying: each relay passes on exactly what it receives. -/
def Lossless (P : Outputs) : Prop := ∀ i, P i = P (i+1)

/-- Half-loss relays, each with an operating cell adding `c i` after the
incoming power is halved. -/
def CellBalance (P c : Outputs) : Prop :=
  ∀ i, P i = (1/2) * P (i+1) + c i

/-- The note's cells: relay `i` adds `(3/4)·2⁻ⁱ`. -/
def cells : Outputs := fun i => (3/4) * (1/2)^i

/-- The note's flow: relay `i` outputs `2⁻ⁱ`. -/
def cellFlow : Outputs := fun i => (1/2)^i

/-- The relay calculation of #1908, exactly as the note states it.

1. Block bound: with cap `M` and `k` inspected passive relays, the meter
   reads at most `M / 2ᵏ`, whatever lies beyond the block.
2. With cap 4, three passive relays exclude a meter reading of 1.
3. Two passive relays leave a reading of 1 open: an active relay just beyond
   the block supplies it.
4. Lossless relaying with cap 4 admits both the flow 1 and the flow 0: the
   rule leaves the amount open.
5. With the operating cells, the flow `2⁻ⁱ` balances, the meter reads 1 with
   the local cell supplying 3/4, and it is the only bounded balancing flow. -/
def RelayCertificate : Prop :=
  (∀ (P : Outputs) (M : ℝ) (k : ℕ), Capped P M → PassiveBlock P k →
    P 0 ≤ M / 2^k) ∧
  (∀ P : Outputs, Capped P 4 → PassiveBlock P 3 → P 0 ≠ 1) ∧
  (∃ P : Outputs, (∀ i, 0 ≤ P i) ∧ Capped P 4 ∧ PassiveBlock P 2 ∧
    P 0 = 1 ∧ ¬ PassiveBlock P 3) ∧
  (Lossless (fun _ => 1) ∧ Lossless (fun _ => 0) ∧
    Capped (fun _ => 1) 4 ∧ Capped (fun _ => 0) 4) ∧
  (CellBalance cellFlow cells ∧ cellFlow 0 = 1 ∧ cells 0 = 3/4 ∧
    ∀ (P : Outputs) (M : ℝ), (∀ i, |P i| ≤ M) → CellBalance P cells →
      P = cellFlow)

end TruthCore.Causality.RelayBlockBound
