module

public import Mathlib.Order.RelIso.Basic
public import TruthCore.Explanation.AbstractValueFoundation
public import TruthCore.Causality.ImitabilityPlurality

/-!
# What can the value relation fix about a population? (#2145, X1)

Analyst formulations. The extra constraint concerns the realized outcome itself.
A permutation preserving all comparisons can change membership. Thus the
constraint is appropriate to a unique outcome specified using those comparisons
alone. A rule for eligibility, a lottery or an exercise that settles a tie need
not satisfy it. Whether any account owes it is OPEN. See
`docs/notes/value-selection.md`.
-/

@[expose] public section

namespace TruthCore.Explanation.ValueSelection

open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)

variable {W B X : Type}

/-- Every permutation preserving and reflecting value comparisons at fixed
world and fixed ranking carries realized candidates to realized candidates.
No assumption of exclusivity is built in. -/
def InvariantRealization (V : ValueAccount W B X) : Prop :=
  ∀ w (σ : V.better ≃r V.better) x, V.realized w x → V.realized w (σ x)

/-- A maximal candidate fixed by every symmetry of the value relation. -/
def FixedMaximum (V : ValueAccount W B X) (x : X) : Prop :=
  Undominated V x ∧ ∀ σ : V.better ≃r V.better, σ x = x

/-- A common concrete member just of these maxima. No existence at any
world is assumed and the universal clause can be vacuous. -/
def SharedMember (V : ValueAccount W B X) (concrete : B → Prop) : Prop :=
  ∃ b, concrete b ∧ ∀ x, FixedMaximum V x → V.inhabits x b

namespace Example

open TruthCore.Causality.SelectionScope (Outcome)
open TruthCore.Causality.GoodFavouring.Model (better rational goodGeneral)
open TruthCore.Explanation.AbstractValueFoundation.Control (prof bareE)

/-- The populations for c and d differ. z has both members and omission
has neither. The imported table ranks outcomes, not the size of populations. -/
def members : Outcome → Bool → Prop
  | .c => (· = false)
  | .d => (· = true)
  | .z => fun _ => True
  | .none => fun _ => False

def changing (rank : Outcome → Outcome → Prop) : ValueAccount Bool Bool Outcome :=
  ⟨(prof bareE fun _ => True).ontic, rank,
    fun w x => x = if w then .d else .c, members⟩

def constantC (rank : Outcome → Outcome → Prop) : ValueAccount Bool Bool Outcome :=
  ⟨(prof (fun _ b => b = false) fun _ => True).ontic, rank, fun _ x => x = .c, members⟩

/-- c and d rank above omission alone, z is isolated. -/
def isolatedZ (x y : Outcome) : Prop := (x = .c ∨ x = .d) ∧ y = .none

def constantZ : ValueAccount Bool Bool Outcome :=
  ⟨(prof (fun _ _ => True) fun _ => True).ontic, isolatedZ, fun _ x => x = .z, members⟩

/-- c ranks above z and omission, d is isolated. -/
def isolatedD (x y : Outcome) : Prop := x = .c ∧ (y = .z ∨ y = .none)

/-- Both profiles assess the same pair by the same comparison. A personal
interpretation adds no further input to the selection test. -/
def SelectionControls : Prop :=
  (rational .actual = better .actual ∧ goodGeneral .actual = better .actual) ∧
  (∀ V : ValueAccount Bool Bool Outcome, V.better = better .actual →
    PermissiveLaw V → ExclusiveRealization V → ¬ InvariantRealization V) ∧
  (∀ r : Outcome → Outcome → Prop, (r = better .actual ∨ r = isolatedD) →
    let A := changing r
    let C := constantC r
    A.better = C.better ∧ A.inhabits = C.inhabits ∧ A.ontic.frame = C.ontic.frame ∧
    A.realized false = C.realized false ∧
    (∀ b, A.ontic.ExistsAt false b ↔ C.ontic.ExistsAt false b) ∧
    ExclusiveRealization A ∧ BareValueFoundationAt A (fun _ => True) false ∧
    ¬ NecessaryConcreteAt (prof bareE fun _ => True) false ∧
    ExclusiveRealization C ∧ PermissiveLaw C ∧ ExistenceThroughRealization C ∧
    NecessaryConcreteAt ⟨C.ontic, fun _ => True, fun _ _ _ => False⟩ false) ∧
  (InvariantRealization (changing isolatedD) ∧ InvariantRealization (constantC isolatedD) ∧
    ¬ SharedMember (changing isolatedD) (fun _ => True)) ∧
  (PermissiveLaw constantZ ∧ ExclusiveRealization constantZ ∧
    ExistenceThroughRealization constantZ ∧ InvariantRealization constantZ ∧
    SharedMember constantZ (fun _ => True) ∧
    ¬ DerivedRootValueFoundation constantZ (fun _ => True) ∧
    NecessaryConcreteAt ⟨constantZ.ontic, fun _ => True, fun _ _ _ => False⟩ false)

end Example

/-- General obstruction, then the matched tests of exclusivity and invariance. -/
def SelectionCertificate : Prop :=
  (∀ (W B X : Type) (V : ValueAccount W B X), PermissiveLaw V →
    ExclusiveRealization V → InvariantRealization V →
    (∀ w x, V.realized w x → FixedMaximum V x) ∧
    ((∀ x, Undominated V x → ∃ σ : V.better ≃r V.better, σ x ≠ x) → W → False)) ∧
  Example.SelectionControls

end TruthCore.Explanation.ValueSelection
