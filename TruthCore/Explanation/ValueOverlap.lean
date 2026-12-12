module

public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Set.Finite.Powerset
public import TruthCore.Explanation.ValueIndependence
public import TruthCore.Modal.FiniteHitting.Vocabulary

/-!
# Can tied populations share an individual without a selector?

Analyst tests of X1 (#2145), attribution deferred. The auxiliary universal
frame ranges over candidates, then over maximal candidates. It expresses set
membership, never accessibility in the supplied ontic frame. No candidate
need be realized just because it is available. See docs/notes/value-overlap.md.
-/

@[expose] public section
namespace TruthCore.Explanation.ValueOverlap
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual
open TruthCore.Modal.FiniteHitting (OneFinite component)
open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)

variable {W B X : Type} (V : ValueAccount W B X)

/-- OPEN. A maximal candidate beats every candidate beaten by anything.
No comparison among lower candidates is required. -/
def TopDominance : Prop :=
  ∀ x y z, Undominated V x → V.better y z → V.better x z

/-- OPEN. Some candidate represents the exact intersection, possibly empty.
Use the full candidate table here, including dominated candidates. -/
def Intersections : Prop :=
  ∀ x, ExactMeetClosure (component X) (fun b y => V.inhabits y b) x

/-- OPEN. If adding the members unique to x to an intersection candidate
strictly improves it, adding those members to y is feasible and can strictly
improve y. This tests each representative of the intersection. -/
def Gains : Prop :=
  ∀ x y i, (∀ b, V.inhabits i b ↔ V.inhabits x b ∧ V.inhabits y b) →
    V.better x i → ∃ j, (∀ b, V.inhabits j b ↔ V.inhabits x b ∨ V.inhabits y b) ∧
      V.better j y

def member (concrete : B → Prop) (b : B) (x : {x // Undominated V x}) : Prop :=
  concrete b ∧ V.inhabits x.val b

/-- OPEN. Includes maxima that are never realized. -/
def Populated (concrete : B → Prop) : Prop :=
  ∀ x, Undominated V x → ∃ b, concrete b ∧ V.inhabits x b

/-- OPEN. Only one maximum needs a finite set of concrete members. -/
def FiniteTop (concrete : B → Prop) : Prop :=
  OneFinite (member V concrete)

/-- Sufficient cardinal model. Each pair admits representatives of the
intersection and union. The inequality must hold for each intersection
representative with some union representative. -/
def Supermodular (score : X → Int) : Prop :=
  (∀ x y, V.better x y ↔ score y < score x) ∧ Intersections V ∧
  ∀ x y i, (∀ b, V.inhabits i b ↔ V.inhabits x b ∧ V.inhabits y b) →
    ∃ j, (∀ b, V.inhabits j b ↔ V.inhabits x b ∨ V.inhabits y b) ∧
      score x + score y ≤ score i + score j

namespace Test
open TruthCore.German.Kant.CosmologicalInference (ContingentAt)
open TruthCore.Causality.GoodFavouring.Model (better rational goodGeneral)
open TruthCore.Explanation.ValueIndependence.Control (account)
open TruthCore.Explanation.ValueSelection.Example (changing)
open TruthCore.Explanation.AbstractValueFoundation.Control (prof bareE)

/-- The full power set with one success condition. The selected sets and
the ontic frame are parameters independent of that condition. -/
def binary (o : German.Kant.CosmologicalInference.Ontic W B)
    (out : W → Set B) (P : Set B → Prop) : ValueAccount W B (Set B) :=
  ⟨o, fun x y => P x ∧ ¬ P y, fun w x => x = out w, fun x b => b ∈ x⟩

/-- A monotone success test with a finite successful set and no success
on the empty set. Strict gains hold exactly when success requires and
suffices for including a particular nonempty finite set. -/
def SuccessTest : Prop :=
  ∀ (W B : Type) (o : German.Kant.CosmologicalInference.Ontic W B)
    (out : W → Set B) (P : Set B → Prop), Monotone P → ¬ P ∅ →
    (∃ x : Set B, x.Finite ∧ P x) →
    (Gains (binary o out P) ↔ ∃ s : Set B, s.Finite ∧ s.Nonempty ∧ ∀ x, P x ↔ s ⊆ x)

def table (P : Set Bool → Prop) :=
  binary (prof bareE fun _ => True).ontic (fun w => {w}) P

/-- Same singletons and joint population as in table, without omission. -/
def restricted : ValueAccount Bool Bool {x : Set Bool // x.Nonempty} :=
  ⟨(prof bareE fun _ => True).ontic, fun _ _ => False,
    fun w x => x.val = {w}, fun x b => b ∈ x.val⟩

/-- Success requires an entire tail, allowing a different starting point
in each candidate. The selected populations are the earlier tail example. -/
def tails :=
  binary (W := Nat) (B := Nat)
    ⟨finiteCoverTailFrame, fun n b => finiteCoverTailPresent b n, fun _ _ _ => False⟩
    (fun n => {b | finiteCoverTailPresent b n})
    (fun x => ∃ n, ∀ b, finiteCoverTailPresent b n → b ∈ x)

def Bare (V : ValueAccount W B X) (w : W) : Prop :=
  BareValueFoundationAt V (fun _ => True) w ∧
  ¬ NecessaryConcreteAt ⟨V.ontic, fun _ => True, fun _ _ _ => False⟩ w

def Comparison : Prop :=
  (rational .actual = better .actual ∧ goodGeneral .actual = better .actual) ∧
  (account.better = (changing (better .actual)).better ∧
    account.realized = (changing (better .actual)).realized ∧
    PermissiveLaw account ∧ ExistenceThroughRealization account ∧
    TopDominance account ∧ Intersections account ∧ Gains account ∧
    Populated account (fun _ => True) ∧ FiniteTop account (fun _ => True) ∧
    DerivedRootValueFoundation account (fun _ => True) ∧ ContingentAt account.ontic false false ∧
    ¬ ValueSelection.InvariantRealization account ∧
    Bare (changing (better .actual)) false ∧ ¬ Gains (changing (better .actual))) ∧
  (let A := table Set.Nonempty
   Bare A false ∧ TopDominance A ∧ Intersections A ∧ ¬ Gains A ∧
    Populated A (fun _ => True) ∧ FiniteTop A (fun _ => True)) ∧
  (let A := table (fun _ => True)
   Bare A false ∧ TopDominance A ∧ Intersections A ∧ Gains A ∧
    ¬ Populated A (fun _ => True) ∧ FiniteTop A (fun _ => True)) ∧
  (Bare restricted false ∧ TopDominance restricted ∧ ¬ Intersections restricted ∧
    Gains restricted ∧ Populated restricted (fun _ => True) ∧
    FiniteTop restricted (fun _ => True)) ∧
  (Bare tails 0 ∧ TopDominance tails ∧ Intersections tails ∧ Gains tails ∧
    Populated tails (fun _ => True) ∧ ¬ FiniteTop tails (fun _ => True))

end Test

def Certificate : Prop :=
  (∀ (W B X : Type) (V : ValueAccount W B X) score, Supermodular V score →
    TopDominance V ∧ Intersections V ∧ Gains V) ∧
  Test.SuccessTest ∧ Test.Comparison
end TruthCore.Explanation.ValueOverlap
