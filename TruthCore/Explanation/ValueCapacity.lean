module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import TruthCore.Explanation.ValueOverlap
public import TruthCore.Explanation.ValueSelection.Maxima

/-!
# When the available populations have limited size (#2145 X1)

Analyst formulations, attribution deferred. Every population with at most k members
is available. Whether such a restriction applies to anything beyond a particular
task is OPEN. See docs/notes/value-capacity.md.
-/

@[expose] public section
namespace TruthCore.Explanation.ValueCapacity
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ValueOverlap (Gains)
open TruthCore.Explanation.ValueSelection (InvariantRealization)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt ContingentAt)
open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)

abbrev Population (B : Type) (k : Nat) := {s : Finset B // s.card ≤ k}

variable {W B : Type} {k : Nat} (V : ValueAccount W B (Population B k))

/-- OPEN. Every candidate has exactly the members indicated by its finite set. -/
def Members : Prop := ∀ x b, V.inhabits x b ↔ b ∈ x.val

/-- Count everyone at least as highly ranked as b, including b. The roster
itself need not be finite. -/
def Fits (k : Nat) (rank : B → Nat) (b : B) : Prop :=
  ∀ s : Finset B, (∀ a ∈ s, rank b ≤ rank a) → s.card ≤ k

/-- OPEN. The bound holds at the rank of some concrete individual. -/
def Room (k : Nat) (rank : B → Nat) (concrete : B → Prop) : Prop :=
  ∃ b, concrete b ∧ Fits k rank b

variable [DecidableEq B]

def add (x : Population B k) (b : B) (h : x.val.card < k) : Population B k :=
  ⟨insert b x.val, (Finset.card_insert_le _ _).trans h⟩

def replaceOne (x : Population B k) (a b : B) (h : a ∈ x.val) : Population B k :=
  ⟨insert b (x.val.erase a), (Finset.card_insert_le _ _).trans
    ((Finset.card_erase_add_one h).le.trans x.property)⟩

/-- OPEN. Adding any missing member strictly improves a population with room. -/
def Positive : Prop :=
  ∀ x b, b ∉ x.val → ∀ h : x.val.card < k, V.better (add x b h) x

/-- OPEN. Replacing a member by a higher ranked outsider improves the whole. -/
def Priority (rank : B → Nat) : Prop :=
  ∀ x a b (ha : a ∈ x.val), b ∉ x.val → rank a < rank b →
    V.better (replaceOne x a b ha) x

/-- Interchanging equals leaves comparisons against challengers unchanged. -/
def Neutral (rank : B → Nat) : Prop :=
  ∀ x a b (ha : a ∈ x.val), b ∉ x.val → rank a = rank b →
    ∀ y, V.better y (replaceOne x a b ha) ↔ V.better y x

/-- OPEN. At w, each single exchange of equals from a realized population
is realized somewhere accessible. No distant alternative is required. -/
def Exchanges (rank : B → Nat) (w : W) : Prop :=
  ∀ x, V.realized w x → ∀ a b (ha : a ∈ x.val), b ∉ x.val → rank a = rank b →
    ∃ v, V.ontic.frame.access w v ∧ V.realized v (replaceOne x a b ha)

/-- A positive contribution even at the lowest rank. -/
def total (rank : B → Nat) (x : Population B k) : Nat :=
  ∑ b ∈ x.val, (rank b + 1)

/-- The ranking test uses equality of comparisons. The modal converse
instead requires an accessible exchange, without a neutrality axiom. -/
def Criteria : Prop :=
  ∀ (W B : Type) [DecidableEq B] (k : Nat) (V : ValueAccount W B (Population B k))
    (rank : B → Nat),
    ((∀ x y, V.better x y ↔ total rank y < total rank x) →
      Positive V ∧ Priority V rank ∧ Neutral V rank) ∧
    (PermissiveLaw V → Members V → Positive V → Priority V rank → ∀ (w : W) (b : B),
      (Neutral V rank → (Fits k rank b ↔ ∀ x, Undominated V x → V.inhabits x b)) ∧
      (ExclusiveRealization V → ExistenceThroughRealization V → Exchanges V rank w →
        (Fits k rank b ↔ V.ontic.ExistsAt w b ∧ NecessaryAt V.ontic w b))) ∧
    (Members V → Positive V → 0 < k → Gains V →
      ∀ x, Undominated V x → ∀ b, V.inhabits x b)

namespace Test
abbrev P := Population (Fin 3) 2

def equal : Fin 3 → Nat := fun _ => 0
def lead (b : Fin 3) : Nat := if b = 0 then 1 else 0

/-- One additional good achieved jointly by the other two. -/
def joint (x : P) := total lead x + if 1 ∈ x.val ∧ 2 ∈ x.val then 1 else 0

def table (score : P → Nat) (missing : Fin 3 → Fin 3) : ValueAccount (Fin 3) (Fin 3) P :=
  ⟨⟨Modal.FiniteHitting.component _, fun w b => b ≠ missing w, fun _ _ _ => False⟩,
    fun x y => score y < score x,
    fun w x => ∀ b, b ∈ x.val ↔ b ≠ missing w,
    fun x b => b ∈ x.val⟩

def exceptFirst (w : Fin 3) : Fin 3 := if w = 1 then 1 else 2

def Conditions (A : ValueAccount (Fin 3) (Fin 3) P) : Prop :=
  Members A ∧ PermissiveLaw A ∧ ExclusiveRealization A ∧ ExistenceThroughRealization A ∧
  Positive A ∧ ¬ Gains A ∧ ¬ InvariantRealization A

def Comparison : Prop :=
  let fixed := table (total lead) exceptFirst
  let varying := table (total equal) id
  let repeatPair := table (total equal) (fun _ => 2)
  let synergy := table joint id
  (Conditions fixed ∧ Priority fixed lead ∧ Room 2 lead (fun _ => True) ∧
    Exchanges fixed lead 2 ∧ DerivedRootValueFoundation fixed (fun _ => True) ∧
    NecessaryAt fixed.ontic 2 0 ∧ ContingentAt fixed.ontic 2 1 ∧ ContingentAt fixed.ontic 1 2) ∧
  (Conditions varying ∧ Exchanges varying equal 2 ∧
    BareValueFoundationAt varying (fun _ => True) 2 ∧
    (∀ b, ∃ v, varying.ontic.ExistsAt v b) ∧
    ¬ NecessaryConcreteAt ⟨varying.ontic, fun _ => True, fun _ _ _ => False⟩ 2) ∧
  (varying.better = repeatPair.better ∧ varying.realized 2 = repeatPair.realized 2 ∧
    varying.ontic.ExistsAt 2 = repeatPair.ontic.ExistsAt 2 ∧ Conditions repeatPair ∧
    ¬ Exchanges repeatPair equal 2 ∧ ¬ DerivedRootValueFoundation repeatPair (fun _ => True) ∧
    NecessaryConcreteAt ⟨repeatPair.ontic, fun _ => True, fun _ _ _ => False⟩ 2) ∧
  (Conditions synergy ∧ (∀ x : P, x.val.card ≤ 1 → joint x = total lead x) ∧
    ¬ Priority synergy lead ∧ BareValueFoundationAt synergy (fun _ => True) 2)

end Test

def Certificate : Prop := Criteria ∧ Test.Comparison

end TruthCore.Explanation.ValueCapacity
