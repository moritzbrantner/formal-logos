module

public import TruthCore.Explanation.ValueCompanion

/-!
# A reason for a contingent signal (#2145, X1)

Analyst tests. Attribution deferred. Hold the value ranking, worlds and
existence facts fixed. Compare an extra consideration with a fixed signal
preference. Neither supplies a theory of agency. See docs/notes/signal-reason.md.
-/

@[expose] public section

namespace TruthCore.Explanation.SignalReason

open TruthCore.Causality.GoodFavouring
open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.SelectionScope (Outcome SelectsActual)
open TruthCore.Explanation.AbstractValueFoundation (arenaOn)
open TruthCore.Explanation.ContributionDescent (DeterminationAt)
open TruthCore.Explanation.ExistentialInheritance (ActualResources RulesPreserveTruth)
open TruthCore.Explanation.JointExistence
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ValueCompanion
open TruthCore.Explanation.ValueIndependence.Control (account)
open TruthCore.Explanation.ValueSelection.Inputs
open TruthCore.Explanation.ValueSelection.Inputs.Pair (Datum)
open TruthCore.Explanation.ValueSelection.Signal (direct)

abbrev Rank := Outcome → Outcome → Prop

/-- A further consideration, stipulated separately from the tied ranking.
Candidate x includes the companion and candidate y does not. -/
def inclusion (x y : Outcome) : Prop :=
  account.inhabits x false ∧ ¬ account.inhabits y false

def pick (coded : Bool) (d : Datum) := if coded then Pair.read d else direct d

def history (d : Datum) : Pair.frame.Through () := ⟨d, trivial⟩

def signal (h : Pair.frame.Through ()) := h.val.2

/-- Compare the two signal values by what they would select under a given
code. The supplied comparison is held fixed across histories. -/
def compareAt (coded code : Bool) (p : Rank) (x y : Bool) :=
  p (pick coded (code, x)) (pick coded (code, y))

def favoured (coded : Bool) (p : Rank) (d : Datum) :=
  FavouringSelects (compareAt coded d.1) (fun _ => p) (history d) signal

/-- Which signal favours the inclusion of the companion? Can a fixed
asymmetric preference on signal values have the same verdicts? -/
def Response : Prop :=
  ∀ coded,
    (∀ d, account.realized (world coded d) (pick coded d)) ∧
    (∀ (p : Rank) (d : Datum),
      favoured coded p d ↔ p (pick coded d) (pick coded (d.1, !d.2))) ∧
    (∀ d, ¬ SelectsActual (true, false) (history d) signal) ∧
    (∀ d, ∀ p : Rank, (∀ x y, p x y → account.better x y) → ¬ favoured coded p d) ∧
    (∀ d, favoured coded inclusion d ↔ atInput coded d (.inl (.ex false))) ∧
    ((∃ r : Bool → Bool → Prop, Std.Asymm r ∧
      ∀ d : Datum, favoured coded inclusion d ↔ r d.2 (!d.2)) ↔ coded = false)

/-- Retain all the old facts. The new fact reports that c is favoured
over d under the additional comparison. -/
abbrev Item := Option Token

def truth (coded : Bool) (p : Rank) (d : Datum) : Item → Prop
  | none => p .c .d
  | some t => atInput coded d t

/-- A proposed admission of a reason for the report of zero. It requires
both the truth of that report and the favouring test for the actual code.
All older assignments remain. OPEN whether favouring explains production. -/
def proposed (coded : Bool) (p : Rank) : Arena Datum Bool Item :=
  arenaOn (profile coded) (truth coded p) (fun b => some (.inl (.ex b))) fun d r t =>
    match r, t with
    | some x, some y => (refined coded).explains d x y
    | none, some (.inr true) => p .c .d ∧ d.2 = false ∧ favoured coded p d
    | _, _ => False

/-- The extra consideration and the earlier inputs. Allow the code only
when required. The report of the signal is never an input. -/
def inputs (coded : Bool) : Item → Prop
  | none => True
  | some t => allowed (coded, false) t

/-- Row false lifts the earlier record for the companion. Row true lists
the consideration for the signal, with the code when relevant. -/
def rows (coded : Bool) : Groups Item Bool where
  admitted _ := True
  effect
    | false => some ((reports coded true).effect ())
    | true => some (.inr true)
  contributors
    | false => some '' (reports coded true).contributors ()
    | true => {none}
  enablers
    | false => some '' (reports coded true).enablers ()
    | true => {s | coded = true ∧ s = some (.inr false)}

/-- Supply with the new reason, then test the stronger requirement for
arbitrary records, keeping the allowed inputs and the arena fixed. -/
def SupplyTest : Prop :=
  ∀ coded, let A := proposed coded inclusion
    let h := rows coded
    let sig : Item := some (.inr true)
    (∀ d, A.explains d none sig ↔ d.2 = false ∧ (coded = true → d.1 = false)) ∧
    ¬ Explained (refined coded) here (.inr true) ∧
    ¬ Explained (proposed coded account.better) here sig ∧
    Contingent A here sig ∧ (∀ d, A.holds d none) ∧
    ActualResources A here h ∧ EligibleContributor A here (profile coded).concrete h ∧
    SourceStops A here (profile coded).concrete (inputs coded) ∧
    JointAt A here h (inputs coded) ∧ DeterminationAt A here (profile coded).concrete ∧
    NecessaryActualRootAt (profile coded) here ∧
    (∀ d, (∀ s ∈ h.members false, A.holds d s) → A.holds d (h.effect false)) ∧
    ¬ RulesPreserveTruth A here h ∧
    ∀ (G : Type) (k : Groups Item G), ActualResources A here k →
      RulesPreserveTruth A here k → ¬ JointAt A here k (inputs coded)

end TruthCore.Explanation.SignalReason
