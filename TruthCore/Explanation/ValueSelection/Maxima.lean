module

public import TruthCore.Explanation.ValueSelection

/-!
# When the value order cannot distinguish maximal candidates (#2145)

Analyst formulations. The lower set of x is the set of candidates below x
according to the strict comparison supplied in the account. No totality or
transitivity is built into agreement of the maximal candidates on that set.
-/

@[expose] public section

namespace TruthCore.Explanation.ValueSelection.Maxima

open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.German.Kant.CosmologicalInference (ContingentAt)
open TruthCore.Causality.GoodFavouring.Model (better)
open TruthCore.Explanation.ValueSelection.Example (changing isolatedD constantC)

/-- OPEN. The undominated candidates rank above exactly the same candidates.
This concerns the value relation alone. No agreement on membership is required. -/
def EqualLowerSets {W B X : Type} (V : ValueAccount W B X) : Prop :=
  ∀ x y, Undominated V x → Undominated V y → ∀ z, V.better x z ↔ V.better y z

/-- The order condition holds for a ranking given by a single
linearly ordered score, and more generally under negative transitivity.
Every realized candidate then coincides with every maximal candidate, given
the earlier premises. Existence through realization propagates the consequence
to each individual. The two controls isolate the order condition and show
joint satisfiability in a case with a top candidate. -/
def MaximaCertificate : Prop :=
  (∀ (W B X : Type) (V : ValueAccount W B X),
    (∀ x y z, V.better x z → V.better x y ∨ V.better y z) → EqualLowerSets V) ∧
  (∀ (W B X R : Type) [LinearOrder R] (V : ValueAccount W B X) (score : X → R),
    (∀ x y, V.better x y ↔ score y < score x) → EqualLowerSets V) ∧
  (∀ (W B X : Type) (V : ValueAccount W B X),
    EqualLowerSets V → PermissiveLaw V → ExclusiveRealization V → InvariantRealization V →
    (∀ w x y, V.realized w x → Undominated V y → x = y) ∧
    (ExistenceThroughRealization V →
      (∀ w v b, V.ontic.ExistsAt w b → V.ontic.ExistsAt v b) ∧
      (∀ w b, ¬ ContingentAt V.ontic w b) ∧
      (∀ concrete w, ¬ BareValueFoundationAt V concrete w))) ∧
  (¬ EqualLowerSets (changing isolatedD) ∧
    BareValueFoundationAt (changing isolatedD) (fun _ => True) false ∧
    ExclusiveRealization (changing isolatedD) ∧ InvariantRealization (changing isolatedD)) ∧
  (let V := constantC (better .cBetter)
   EqualLowerSets V ∧ PermissiveLaw V ∧ ExclusiveRealization V ∧ InvariantRealization V ∧
   ExistenceThroughRealization V ∧ V.ontic.ExistsAt false false ∧
   ¬ V.ontic.ExistsAt false true)

end TruthCore.Explanation.ValueSelection.Maxima
