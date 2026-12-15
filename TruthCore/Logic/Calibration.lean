module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-!
# Calibration set for the method of investigation

Questions whose answers are known by proof. `docs/calibration.json` records, for
each, the check results that a correct application of `docs/method.md` gives; a
test compares the verdict those results yield with the answer proved here.

Each item gives the known answer as a theorem. Where a familiar fallacy argues
for the other answer, the further premise the fallacy needs is stated as a
definition (its bridge) and refuted. Where a theorem or its model takes more
than the question states (constant speeds, the host's rule, two horses and two
colours, the two premises about belief), the record lists that as a bridge of
the failure it supports.

Analyst formulations. The module serves the method and no argument of the case:
its theorems are deliberately not registered as results, and no argument uses
them.
-/

namespace TruthCore.Logic.Calibration

/-! ## Largest prime -/

/-- Above every number there is a prime. -/
def NoLargestPrime : Prop := ∀ n : ℕ, ∃ p, n ≤ p ∧ p.Prime
/-- Some number is at least as large as every prime. -/
def SomeLargestPrime : Prop := ∃ n : ℕ, ∀ p, p.Prime → p ≤ n

theorem noLargestPrime : NoLargestPrime := Nat.exists_infinite_primes

theorem someLargestPrime_false : ¬ SomeLargestPrime := fun ⟨n, h⟩ =>
  let ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (n + 1)
  absurd (h p hp) (by omega)

/-! ## Barber -/

/-- Some person shaves exactly those who do not shave themselves. -/
def SomeBarber {Person : Type} (shaves : Person → Person → Prop) : Prop :=
  ∃ b, ∀ x, shaves b x ↔ ¬ shaves x x

theorem no_barber {Person : Type} (shaves : Person → Person → Prop) : ¬ SomeBarber shaves :=
  fun ⟨b, h⟩ => have hn : ¬ shaves b b := fun hb => (h b).mp hb hb
  hn ((h b).mpr hn)

/-! ## Achilles -/

/-- Achilles runs at speed `va` from 0, the tortoise at speed `vt` from a head start `d`. -/
def Overtakes (va vt d : ℝ) : Prop := ∃ t : ℝ, 0 ≤ t ∧ ∀ s, t < s → vt * s + d < va * s

theorem achilles_overtakes (va vt d : ℝ) (hv : vt < va) (hd : 0 ≤ d) : Overtakes va vt d := by
  refine ⟨d / (va - vt), div_nonneg hd (sub_pos.mpr hv).le, fun s hs => ?_⟩
  have hpos : 0 < va - vt := sub_pos.mpr hv
  have : d < (va - vt) * s := by
    have := (div_lt_iff₀ hpos).mp hs
    linarith [mul_comm s (va - vt)]
  linarith

/-- The bridge of Zeno's argument: infinitely many positive durations never add up to a finite one. -/
def InfinitelyManyStagesTakeForever : Prop :=
  ∀ f : ℕ → ℝ, (∀ n, 0 < f n) → ¬ Summable f

theorem stages_bridge_false : ¬ InfinitelyManyStagesTakeForever := fun h =>
  h (fun n => (1 / 2 : ℝ) ^ n) (fun n => by positivity) summable_geometric_two

/-! ## Three doors -/

/-- The car is behind one of three doors, each equally likely; the player picks door 0. The
host then opens a door that is neither the player's nor the car's. Switching wins exactly
when the car is not behind door 0. -/
def switchingWins (car : Fin 3) : Bool := car != 0

theorem switching_wins_two_of_three :
    (Finset.univ.filter fun car : Fin 3 => switchingWins car = true).card = 2 := by decide

/-- The bridge of the tempting answer: after the host opens a door, staying and switching win
in equally many of the equally likely cases. -/
def StayAndSwitchEquallyOften : Prop :=
  (Finset.univ.filter fun car : Fin 3 => switchingWins car = true).card =
    (Finset.univ.filter fun car : Fin 3 => switchingWins car = false).card

theorem equally_often_false : ¬ StayAndSwitchEquallyOften := by
  unfold StayAndSwitchEquallyOften
  decide

/-! ## Same colour -/

/-- Under every colouring of two things with two colours, both have one colour. -/
def AllSameColour : Prop := ∀ colour : Bool → Bool, colour true = colour false

theorem allSameColour_false : ¬ AllSameColour := fun h => absurd (h id) (by decide)

/-- The bridge of the induction: if every group of `n` horses has one colour, so has every
group of `n + 1`. It is needed at `n = 1`. -/
def StepFromOneToTwo : Prop :=
  (∀ colour : Unit → Bool, ∀ x y, colour x = colour y) → AllSameColour

theorem step_from_one_to_two_false : ¬ StepFromOneToTwo := fun h =>
  allSameColour_false (h fun _ _ _ => rfl)

/-! ## One and two -/

/-- The bridge of the false proof: a common factor may always be cancelled. -/
def CancelAnyFactor : Prop := ∀ x y c : ℤ, x * c = y * c → x = y

theorem cancelAnyFactor_false : ¬ CancelAnyFactor := fun h => absurd (h 1 2 0 (by decide)) (by decide)

theorem one_ne_two : (1 : ℤ) ≠ 2 := by decide

/-! ## A truth nobody believes -/

/-- Some content is true and believed by no one. -/
def SomeUnbelievedTruth {Agent Content : Type} (isTrue : Content → Prop)
    (believes : Agent → Content → Prop) : Prop := ∃ p, isTrue p ∧ ∀ a, ¬ believes a p

/-- Every truth is believed by someone. -/
def EveryTruthBelieved {Agent Content : Type} (isTrue : Content → Prop)
    (believes : Agent → Content → Prop) : Prop := ∀ p, isTrue p → ∃ a, believes a p

/-- With infinitely many truths and finitely many believed contents, some truth is believed
by no one. Both hypotheses are bridges. -/
theorem someUnbelievedTruth {Agent Content : Type} (isTrue : Content → Prop)
    (believes : Agent → Content → Prop) (hinf : {p | isTrue p}.Infinite)
    (hfin : {p | ∃ a, believes a p}.Finite) : SomeUnbelievedTruth isTrue believes := by
  obtain ⟨p, hp, hnot⟩ := hinf.exists_notMem_finite hfin
  exact ⟨p, hp, fun a ha => hnot ⟨a, ha⟩⟩

theorem everyTruthBelieved_false {Agent Content : Type} (isTrue : Content → Prop)
    (believes : Agent → Content → Prop) (hinf : {p | isTrue p}.Infinite)
    (hfin : {p | ∃ a, believes a p}.Finite) : ¬ EveryTruthBelieved isTrue believes := fun h =>
  let ⟨p, hp, hnot⟩ := someUnbelievedTruth isTrue believes hinf hfin
  let ⟨a, ha⟩ := h p hp
  hnot a ha

/-! ## A question the stated axioms leave open -/

/-- The group axioms leave commutativity open: one group is commutative and one is not. -/
theorem commutativity_open :
    (∃ (G : Type) (_ : Group G), ∀ a b : G, a * b = b * a) ∧
      ∃ (G : Type) (_ : Group G), ¬ ∀ a b : G, a * b = b * a :=
  ⟨⟨Multiplicative ℤ, inferInstance, mul_comm⟩,
    ⟨Equiv.Perm (Fin 3), inferInstance, fun h =>
      absurd (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) (h (Equiv.swap 0 1) (Equiv.swap 1 2)))
        (by decide)⟩⟩

end TruthCore.Logic.Calibration
