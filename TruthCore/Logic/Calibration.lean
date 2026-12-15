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

Questions settled by proof. `docs/calibration.json` records, for each, the
check results that its author takes a correct application of `docs/method.md`
to give, and a key. A test computes the verdict those results yield, compares
it with the key, and checks that each theorem the record cites is declared
here. Nothing computed ties a key to the hypotheses of a theorem.

Each item states its answers and proves what decides between them. A premise
that a theorem takes and the question does not state is a hypothesis of the
theorem, and the record lists it as a bridge of the failure it supports. Where
a familiar fallacy argues for the other answer, the step it needs is stated and
refuted, or the case in which it would hold is shown beside the case asked
about. Two items are open: each answer has a model, so nothing stated refutes
either; the record gives the six checks.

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

/-- Both start at the same moment and run along one line at constant speeds: Achilles at
`va` from 0, the tortoise at `vt` from a head start `d`. From some time on Achilles is ahead. -/
def Overtakes (va vt d : ℝ) : Prop := ∃ t : ℝ, 0 ≤ t ∧ ∀ s, t < s → vt * s + d < va * s

theorem achilles_overtakes (va vt d : ℝ) (hv : vt < va) (hd : 0 ≤ d) : Overtakes va vt d := by
  refine ⟨d / (va - vt), div_nonneg hd (sub_pos.mpr hv).le, fun s hs => ?_⟩
  have hpos : 0 < va - vt := sub_pos.mpr hv
  have : d < (va - vt) * s := by
    have := (div_lt_iff₀ hpos).mp hs
    linarith [mul_comm s (va - vt)]
  linarith

/-- The durations of Zeno's stages: Achilles needs `d / va` to reach the tortoise's starting
place, and each later stage is shorter by the factor `vt / va`. -/
noncomputable def stage (va vt d : ℝ) (n : ℕ) : ℝ := d / va * (vt / va) ^ n

/-- What Zeno's argument needs, in its arithmetical form: the stages of this race have no
finite sum. They have one. The form of the argument that takes a sequence of stages without
a last member to be impossible to complete, whatever its sum, is not stated here. -/
theorem stages_summable (va vt d : ℝ) (h0 : 0 ≤ vt) (hv : vt < va) : Summable (stage va vt d) := by
  have hva : 0 < va := lt_of_le_of_lt h0 hv
  exact (summable_geometric_of_lt_one (div_nonneg h0 hva.le) ((div_lt_one hva).mpr hv)).mul_left _

/-! ## Three doors -/

/-- The door left closed when the player picked `pick` and the host opened `opened`. -/
def remaining (pick opened : Fin 3) : Fin 3 := 3 - pick - opened

/-- A host who knows where the car is: wherever it is and whatever the player picked, he
opens a door that is neither the player's nor the car's. -/
def KnowingHost (host : Fin 3 → Fin 3 → Fin 3) : Prop :=
  ∀ car pick, host car pick ≠ pick ∧ host car pick ≠ car

/-- After such an opening, the remaining door has the car exactly when the first pick was wrong. -/
theorem switching_wins_iff : ∀ car pick opened : Fin 3, opened ≠ pick → opened ≠ car →
    (remaining pick opened = car ↔ car ≠ pick) := by decide

/-- With a knowing host, switching wins in two of the three equally likely places of the
car, whatever the player picked. The pick is a parameter: it does not depend on the car. -/
theorem switching_wins_two_of_three (host : Fin 3 → Fin 3 → Fin 3) (rule : KnowingHost host)
    (pick : Fin 3) :
    (Finset.univ.filter fun car : Fin 3 => remaining pick (host car pick) = car).card = 2 := by
  have h : (Finset.univ.filter fun car : Fin 3 => remaining pick (host car pick) = car) =
      Finset.univ.filter fun car : Fin 3 => car ≠ pick :=
    Finset.filter_congr fun car _ =>
      switching_wins_iff car pick _ (rule car pick).1 (rule car pick).2
  rw [h]
  clear h rule
  revert pick
  decide

/-- Staying wins in one of the three. -/
theorem staying_wins_one_of_three (pick : Fin 3) :
    (Finset.univ.filter fun car : Fin 3 => car = pick).card = 1 := by
  revert pick
  decide

/-- With a knowing host, switching and staying do not win equally often. -/
theorem equally_often_false (host : Fin 3 → Fin 3 → Fin 3) (rule : KnowingHost host)
    (pick : Fin 3) :
    (Finset.univ.filter fun car : Fin 3 => remaining pick (host car pick) = car).card ≠
      (Finset.univ.filter fun car : Fin 3 => car = pick).card := by
  rw [switching_wins_two_of_three host rule pick, staying_wins_one_of_three pick]
  decide

/-- Where the tempting count is right: a host who opens one of the two other doors at random.
The player picked door 0. Among the equally likely pairs of the car's place and the opened
door in which no car is shown, switching wins in two and staying in two. -/
theorem random_host_equally_often :
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun x =>
        x.2 ≠ 0 ∧ x.2 ≠ x.1 ∧ remaining 0 x.2 = x.1).card = 2 ∧
      ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun x =>
        x.2 ≠ 0 ∧ x.2 ≠ x.1 ∧ x.1 = 0).card = 2 := by decide

/-! ## Same colour -/

/-- Under every way of colouring the horses, any two have the same colour. -/
def AllSameColour (Horse Colour : Type) : Prop :=
  ∀ colour : Horse → Colour, ∀ a b, colour a = colour b

/-- With two horses and two colours it is false: give one horse its own colour. -/
theorem allSameColour_false {Horse Colour : Type} (x y : Horse) (hxy : x ≠ y)
    (c d : Colour) (hcd : c ≠ d) : ¬ AllSameColour Horse Colour := by
  classical
  intro h
  have hsame := h (fun a => if a = x then c else d) x y
  simp only [↓reduceIte, hxy.symm] at hsame
  exact hcd hsame

/-- With one horse it is true. -/
theorem allSameColour_of_one_horse (Colour : Type) : AllSameColour Unit Colour := fun _ _ _ => rfl

/-- With one colour it is true. -/
theorem allSameColour_of_one_colour (Horse : Type) : AllSameColour Horse Unit := fun _ _ _ => rfl

/-- The step of the induction at one: if every group of one horse has one colour, so has
every group of two. A group of one is taken as a herd of one horse. The argument for the
step, that the two groups of `n` overlap, is not stated here; at `n = 1` they share no
horse. -/
def StepFromOneToTwo : Prop := AllSameColour Unit Bool → AllSameColour Bool Bool

theorem step_from_one_to_two_false : ¬ StepFromOneToTwo := fun h =>
  allSameColour_false true false (by decide) true false (by decide)
    (h (allSameColour_of_one_horse Bool))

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

/-- If some agent believes every truth, no truth is believed by no one. The hypothesis is a
bridge, the mirror of the two above. -/
theorem noUnbelievedTruth_of_believer_of_all {Agent Content : Type} (isTrue : Content → Prop)
    (believes : Agent → Content → Prop) (h : ∃ a, ∀ p, isTrue p → believes a p) :
    ¬ SomeUnbelievedTruth isTrue believes :=
  fun ⟨p, hp, hn⟩ => let ⟨a, ha⟩ := h; hn a (ha p hp)

/-- From infinitely many truths alone neither answer follows: in one model every truth is
believed, and in one some truth is believed by no one. Each model satisfies the bridge of one
side. -/
theorem unbelievedTruth_open :
    (∃ (isTrue : ℕ → Prop) (believes : Unit → ℕ → Prop),
        {p | isTrue p}.Infinite ∧ EveryTruthBelieved isTrue believes) ∧
      ∃ (isTrue : ℕ → Prop) (believes : Unit → ℕ → Prop),
        {p | isTrue p}.Infinite ∧ SomeUnbelievedTruth isTrue believes :=
  ⟨⟨fun _ => True, fun _ _ => True, by simpa using Set.infinite_univ, fun _ _ => ⟨(), trivial⟩⟩,
    ⟨fun _ => True, fun _ _ => False, by simpa using Set.infinite_univ, 0, trivial, fun _ h => h⟩⟩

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
