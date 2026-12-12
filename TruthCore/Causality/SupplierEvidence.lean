module

public import TruthCore.Causality.JointSuppliers
public import TruthCore.Science.Identifiability

/-! Analyst test of evidence for common ancestry at esse. Attribution deferred.
A setting is an input to a test of exercise, never removal of a bearer.
The outputs may describe modes of contribution even when both bearers exist
throughout. No probability or permission to vary is inferred from actuality. -/

@[expose] public section
namespace TruthCore.Causality.SupplierEvidence
open TruthCore.Causality.JointSuppliers (Node)
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.HeadlessCausalAncestry (AncestorCone)
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)

variable {B P R I V : Type} (p : Profile B P R)

/-- Inputs at the supplier and its upstream bearers fix its output.
Whether control of an exercise is confined to this cone at esse is open. -/
def Local (y : Node p) (f : (Node p → I) → V) : Prop :=
  ∀ s t, Set.EqOn s t (AncestorCone (graph p) y) → f s = f t

/-- All assignments of settings are used. F specifies which output pairs
would be reported. The set records attainable values, without frequencies. -/
def visible {N : Type} (F : Set (V × V)) (f g : (N → I) → V) : Set (V × V) :=
  Set.range (fun s => (f s, g s)) ∩ F

/-- Two reported pairs yield a recombination which would be reported
if attained, but is missing. -/
def Gap (F S : Set (V × V)) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, (u.1, v.2) ∈ F ∧ (u.1, v.2) ∉ S

abbrev Readout (I V : Type) := Node p → Node p → (Node p → I) → V
abbrev Register (V : Type) := Node p → Node p → Node p → Set (V × V)

/-- For each recipient, read the output of each supplier in the same test. -/
def LocalOutputs (read : Readout p I V) : Prop :=
  ∀ x y, (graph p).edge y x → Local p y (read x y)

/-- The report is exact for each distinct supplier pair. In particular
no restriction on the settings removes a pair from the retained range. -/
def Coverage (read : Readout p I V) (keep seen : Register p V) : Prop :=
  ∀ x y z, (graph p).edge y x → (graph p).edge z x → y ≠ z →
    visible (keep x y z) (read x y) (read x z) = seen x y z

def MissingPairs (keep seen : Register p V) : Prop :=
  ∀ x y z, (graph p).edge y x → (graph p).edge z x → y ≠ z →
    Gap (keep x y z) (seen x y z)

namespace Control
open TruthCore.Causality.JointSuppliers.Control (a b r)
open TruthCore.Causality.MaximumCausation.Control (plural failure)
open TruthCore.Causality.RootPositiveIntellectWillControl (profile)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Science.Identifiability (identifiedSet)

/-- Two readings at a fixed pair. All input types and all functions
satisfying the same locality restriction are admitted. -/
structure Pair (p : Profile B P R) (y z : Node p) (V : Type) where
  Input : Type
  left : (Node p → Input) → V
  right : (Node p → Input) → V
  first : Local p y left
  second : Local p z right

abbrev Candidates (V : Type) := Pair profile a b V ⊕ Pair plural a b V

def report (F : Set (V × V)) : Candidates V → Set (V × V)
  | .inl m => visible F m.left m.right
  | .inr m => visible F m.left m.right

/-- True selects the standing table. False selects the plural table.
Both assignments use the same actual roles and named recipient. -/
def possible (F S : Set (V × V)) : Set Bool :=
  identifiedSet (report F) Sum.isLeft S

/-- The two tables differ on joining. A report in the admitted class
retains the standing table and rules out the plural table exactly for a
gap. One invariant coordinate blocks that inference. -/
def Comparison : Prop :=
  ((graph profile).edge a r ∧ (graph profile).edge b r ∧ LocalForksJoin (graph profile)) ∧
  ((graph plural).edge a r ∧ (graph plural).edge b r ∧ ¬ LocalForksJoin (graph plural) ∧
    failure plural) ∧
  ∀ (V : Type) (F S : Set (V × V)), S.Nonempty → S ⊆ F →
    true ∈ possible F S ∧
    (false ∈ possible F S ↔ ¬ Gap F S) ∧
    (((Prod.fst '' S).Subsingleton ∨ (Prod.snd '' S).Subsingleton) → false ∈ possible F S)

def diagonal : Set (Bool × Bool) := {u | u.1 = u.2}

/-- Same two matched pairs. Account for a protocol keeping only matches
or require that the protocol would report even mismatches. -/
def Shift : Prop :=
  possible diagonal diagonal = Set.univ ∧ possible Set.univ diagonal = {true}

end Control
end TruthCore.Causality.SupplierEvidence
