module

public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.AdoptedPotency

/-!
# Explicit relations between independent and adopted potency

The Metaphysics IX.6 analysis (`PotencyIsUnactualizedCapacityReading`) and its
moved-tuple weakening (`AnalysisOnMoved`) are the sense bridges between the
independent potency binder `InPotency` (POTENCY_2) and adopted potency
`AdoptedPotency.InPotency InAct CanBe` (POTENCY_1) in the #2350 arguments. Their
types state the adopted definiens `CanBe x r ∧ ¬ InAct x r` inline. These two
propositions name the adopted declaration, so that the relation each bridge
carries is explicit (docs/corpus-model.md, "What a premise bridge must say").
Neither holds without its analysis: `PotencySenseBridges` controls in the
results module falsify both where something is in independent potency while
in act. Analyst formulations; attribution deferred.
-/

@[expose] public section

namespace TruthCore.Causality.PotencySenseBridges

open TruthCore.Latin.Aquinas.SummaTheologiae

/-- POTENCY_2 and POTENCY_1 coincide: at every being and respect, the supplied
independent potency predicate holds exactly where adopted potency (capacity
without act) holds. Both directions; no restriction to moved things. -/
def IndependentPotencyIsAdopted {Being Respect : Type}
    (InAct InPotency CanBe : Being → Respect → Prop) : Prop :=
  ∀ x r, InPotency x r ↔ AdoptedPotency.InPotency InAct CanBe x r

/-- POTENCY_2 implies POTENCY_1 on moved things: whatever is being moved in a
respect and is in independent potency in it is in adopted potency in it. One
direction only, and only for moved tuples. -/
def MovedIndependentPotencyIsAdopted {Being Respect : Type}
    (MovedIn InAct InPotency CanBe : Being → Respect → Prop) : Prop :=
  ∀ x r, MovedIn x r → InPotency x r → AdoptedPotency.InPotency InAct CanBe x r

end TruthCore.Causality.PotencySenseBridges
