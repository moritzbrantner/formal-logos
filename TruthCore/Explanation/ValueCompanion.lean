module

public import TruthCore.Explanation.JointExistence
public import TruthCore.Explanation.ValueIndependence
public import TruthCore.Explanation.ValueSelection.Signal

/-!
# Which population includes the companion?

Analyst tests for #2145, X1. Attribution deferred. The contribution
assignment and the interpretation of a signal as a decision or a draw
remain open. See docs/notes/value-companion.md.
-/

@[expose] public section

namespace TruthCore.Explanation.ValueCompanion

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ContributionDescent (DeterminationAt)
open TruthCore.Explanation.ExistentialInheritance (ActualResources RulesPreserveTruth)
open TruthCore.Explanation.ExplanatoryClosure (FullSupply)
open TruthCore.Explanation.JointExistence
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ValueIndependence.Control
open TruthCore.Explanation.ValueSelection.Inputs.Pair (Datum read)
open TruthCore.Explanation.ValueSelection.Signal (direct)

/-- Credit the common member. The permissive law and realization of c
are enablers. This is a proposed record, not a list of direct reasons. -/
def row : Groups Fact Unit where
  admitted _ := True
  effect _ := .ex false
  contributors _ := {f | f = .ex true}
  enablers _ := {f | f = .law ∨ f = .act}

def base (f : Fact) := f = .ex true ∨ f = .law

/-- At the original resolution, realization of c is the only possible
missing input outside the designated existence facts. -/
def Original : Prop :=
  (∀ w, holds w .act ↔ holds w (.ex false)) ∧
  ∀ e f, let A := arena e f
    ActualResources A false row ∧ RulesPreserveTruth A false row ∧
    EligibleContributor A false frame.concrete row ∧
    SourceStops A false frame.concrete base ∧
    ContributorsAt A false row base ∧ DeterminationAt A false frame.concrete ∧
    NecessaryActualRootAt frame false ∧ ¬ JointAt A false row base ∧
    (∀ (G : Type) (h : Groups Fact G) (stop : Fact → Prop),
      ActualResources A false h → RulesPreserveTruth A false h →
      SourceStops A false frame.concrete stop → FullSupply h stop (.ex false) → stop .act) ∧
    FullSupply row (fun s => base s ∨ s = .act) (.ex false)

/-- Refine each world into two inputs. The first coordinate is the code.
The second is a signal with no interpretation as an act of will built in. -/
def world (coded : Bool) (d : Datum) : Bool :=
  if coded then d.1.xor d.2 else d.2

abbrev Token := Fact ⊕ Bool

def here : Datum := (false, false)

def profile (coded : Bool) : Profile Datum Bool where
  ontic := ⟨⟨fun _ _ => True⟩, fun d => frame.ontic.ExistsAt (world coded d),
    fun d => frame.ontic.Causes (world coded d)⟩
  grounds d := frame.grounds (world coded d)
  concrete := frame.concrete

/-- The extra facts report code 0 and signal 0 respectively. -/
def atInput (coded : Bool) (d : Datum) : Token → Prop
  | .inl f => holds (world coded d) f
  | .inr false => d.1 = false
  | .inr true => d.2 = false

/-- Retain the reasons of the row with both switches off on the old facts.
Do not assign reasons to the readings. -/
def refined (coded : Bool) : Arena Datum Bool Token :=
  arenaOn (profile coded) (atInput coded) (fun b => .inl (.ex b)) fun d r t =>
    match r, t with
    | .inl s, .inl u => (arena false false).explains (world coded d) s u
    | _, _ => False

/-- Keep the common existence fact and law. The mask permits the two
additional reports independently. Realization is never itself an input. -/
def allowed (mask : Datum) : Token → Prop
  | .inl f => base f
  | .inr false => mask.1 = true
  | .inr true => mask.2 = true

/-- A record with the common member and law retained, or a record
listing only the reports required by the selected rule. -/
def reports (coded retain : Bool) : Groups Token Unit where
  admitted _ := True
  effect _ := .inl (.ex false)
  contributors _ := {s | if retain then s = .inl (.ex true) else s = .inr true}
  enablers _ := {s | (retain = true ∧ (s = .inl .law ∨ s = .inr true)) ∨
    (coded = true ∧ s = .inr false)}

/-- Both rules on the same population comparison. The lower bound
quantifies over arbitrary records on this vocabulary. The upper bound
exhibits records with and without the constant background. -/
def RefinedInputs : Prop :=
  ∀ coded, let A := refined coded
    (∀ d x, account.realized (world coded d) x ↔ x = if coded then read d else direct d) ∧
    Coherent A ∧ Contingent A here (.inl (.ex false)) ∧
    ∀ mask, SourceStops A here frame.concrete (allowed mask) ∧
      (∀ (G : Type) (h : Groups Token G),
        ActualResources A here h → RulesPreserveTruth A here h →
        FullSupply h (allowed mask) (.inl (.ex false)) →
        mask.2 = true ∧ (coded = true → mask.1 = true)) ∧
      ∀ retain, let h := reports coded retain
        ActualResources A here h ∧ RulesPreserveTruth A here h ∧
        (EligibleContributor A here frame.concrete h ↔ retain = true) ∧
        (FullSupply h (allowed mask) (.inl (.ex false)) ↔
          mask.2 = true ∧ (coded = true → mask.1 = true))

end TruthCore.Explanation.ValueCompanion
