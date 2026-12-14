module

public import TruthCore.Explanation.ValueSelection.Inputs

/-!
# A signal recorded separately from a selected population (#2145, X1)

Analyst formulations. The signal is a function on worlds. Access to it
independently of the outcome, its production and its interpretation as a
decision or draw all remain open. The probability laws below are mathematical
distributions on input pairs. They confer no modal or causal status.
-/

@[expose] public section

namespace TruthCore.Explanation.ValueSelection.Signal

open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ValueSelection.Inputs.Pair (Datum)
open TruthCore.Explanation.ValueSelection.Inputs.Pair (table)
open TruthCore.Explanation.ObjectiveProbability (uniformLaw)
open TruthCore.Causality.SelectionScope (Outcome)
open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)

variable {W B X S : Type}

/-- OPEN. For each accessible world v, the selected signal value occurs
here or within reach with only candidates also realized at v. Equality of
the two sets of realized candidates is sufficient. -/
def SignalCoverageAt (V : ValueAccount W B X) (signal : W → S) (w : W) : Prop :=
  ∀ v, V.ontic.frame.access w v → ∃ u,
    (u = w ∨ V.ontic.frame.access w u) ∧ signal u = signal w ∧
    ∀ x, V.realized u x → V.realized v x

/-- OPEN. One concrete individual is present here and at each accessible
world matching the signal here. This asserts neither that the individual
carries the signal nor that it produces the population. -/
def SharedPresenceAt (V : ValueAccount W B X) (concrete : B → Prop)
    (signal : W → S) (w : W) : Prop :=
  ∃ b, concrete b ∧ V.ontic.ExistsAt w b ∧
    ∀ u, V.ontic.frame.access w u → signal u = signal w → V.ontic.ExistsAt u b

open TruthCore.Explanation.ValueSelection.Inputs

/-- Direct selection ignores the code. -/
def direct (d : Datum) : Outcome := Pair.read (false, d.2)

def directTable : ValueAccount Datum Bool Outcome where
  ontic := ⟨table.ontic.frame, fun d b => d.2 = b, table.ontic.Causes⟩
  better := table.better
  realized d x := x = direct d
  inhabits := table.inhabits

/-- A control with individual false included in both populations. -/
def overlap : ValueAccount Datum Bool Outcome :=
  { table with
    ontic := { table.ontic with ExistsAt := fun d b => table.ontic.ExistsAt d b ∨ b = false }
    inhabits := fun x b => table.inhabits x b ∨ b = false }

/-- The direct existence table paired with the other selector. -/
def mismatch : ValueAccount Datum Bool Outcome := { table with ontic := directTable.ontic }

/-- On code true the two rules assign opposite meanings to the signal. -/
def change : Equiv.Perm Datum where
  toFun d := (d.1, d.1.xor d.2)
  invFun d := (d.1, d.1.xor d.2)
  left_inv := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl
  right_inv := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl

/-- Public code, selected population and an auxiliary report. -/
def observe {R : Type} (pick : Datum → Outcome) (report : Datum → R) (d : Datum) :=
  ((d.1, pick d), report d)

/-- A criterion for any two input distributions and report functions, then
the uniform case with an outcome-based report and with a fixed reading of
the signal. Each of the final three negative cases drops one premise of
the shared presence argument. -/
def SignalCertificate : Prop :=
  (∀ (R : Type) (μ ν : PMF Datum) (p q : Datum → R),
    μ.map (observe Pair.read p) = ν.map (observe direct q) ↔
      (∀ d, μ d = ν (change d)) ∧ ∀ d, μ d ≠ 0 → p d = q (change d)) ∧
  (let μ := uniformLaw Datum
   (∀ (R : Type) (r : Bool → Outcome → R),
      μ.map (observe Pair.read (fun d => r d.1 (Pair.read d))) =
      μ.map (observe direct (fun d => r d.1 (direct d)))) ∧
   μ.map (observe Pair.read Prod.snd) ≠ μ.map (observe direct Prod.snd)) ∧
  (let w : Datum := (false,false)
   let allB : Bool → Prop := fun _ => True
   (BareValueFoundationAt table allB w ∧ SignalCoverageAt table Prod.snd w ∧
    ¬ SharedPresenceAt table allB Prod.snd w ∧
    (∀ d : Datum, ∃ b, table.ontic.ExistsAt d b) ∧
    ¬ NecessaryConcreteAt ⟨table.ontic, allB, fun _ _ _ => False⟩ w) ∧
   (BareValueFoundationAt directTable allB w ∧ ¬ SignalCoverageAt directTable Prod.snd w ∧
    SharedPresenceAt directTable allB Prod.snd w ∧
    ¬ NecessaryConcreteAt ⟨directTable.ontic, allB, fun _ _ _ => False⟩ w) ∧
   (¬ ExistenceThroughRealization mismatch ∧ SignalCoverageAt mismatch Prod.snd w ∧
    SharedPresenceAt mismatch allB Prod.snd w ∧
    ¬ NecessaryConcreteAt ⟨mismatch.ontic, allB, fun _ _ _ => False⟩ w) ∧
   (PermissiveLaw overlap ∧ ExistenceThroughRealization overlap ∧
    SignalCoverageAt overlap Prod.snd w ∧ SharedPresenceAt overlap allB Prod.snd w ∧
    NecessaryConcreteAt ⟨overlap.ontic, allB, fun _ _ _ => False⟩ w))

end TruthCore.Explanation.ValueSelection.Signal
