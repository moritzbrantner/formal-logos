module

public import TruthCore.Causality.NecessaryRootFork

/-!
# Whole-carrier well-foundedness of the selected relation (#2266)

Source-free and stipulative: an analyst's name for a condition that
`BRUTE-ROOT-DISJUNCTION` and `RestrictedWeakerControl` already state inline as
`WellFounded (m.grounds w)`.

`DISAMB-ACTUAL-VS-WHOLE-CARRIER-WF` contrasts two meanings of "the selected
relation is well-founded": restricted to the actual concreta at `w`
(`NecessaryRootFork.ActualGroundingWF`) and over the whole candidate carrier,
absent and non-concrete candidates included (`WholeCarrierGroundingWF` here).
This declaration is its sense _3, the meaning the resolution names. Sense _2
named `NecessaryRootFork.ActualRoot`, a root predicate and no well-foundedness
condition, and is retired as misregistered.

* `actualGroundingWF_of_wholeCarrier`: the whole-carrier sense implies the
  restricted one (the first conjunct of `restrictedWeakerControl`).
* `wholeCarrier_strictly_stronger`: not conversely. In `strictProfile` at world
  `false` (inhabited) the restricted sense holds and the whole-carrier sense
  fails.

Neither sense is asserted of any real relation.
-/

@[expose] public section

namespace TruthCore.Causality.SelectedRelationWF

open TruthCore.Causality.BruteFoundationBoundary
open TruthCore.Causality.CogitoNecessaryConcrete (strictProfile)
open TruthCore.Causality.NecessaryRootFork

variable {W B : Type}

/-- The profile's selected relation `grounds w` is well-founded over the whole
candidate carrier: every nonempty set of candidates, whether or not they are
concrete or exist at `w`, has a member with no `grounds w`-predecessor in the
set. Cycles and infinite descents through absent or non-concrete candidates are
excluded, unlike in `ActualGroundingWF`. -/
def WholeCarrierGroundingWF (m : Profile W B) (w : W) : Prop :=
  WellFounded (m.grounds w)

/-- The name unfolds to the inline condition of `BRUTE-ROOT-DISJUNCTION`. -/
theorem wholeCarrierGroundingWF_iff (m : Profile W B) (w : W) :
    WholeCarrierGroundingWF m w ↔ WellFounded (m.grounds w) :=
  Iff.rfl

/-- Whole-carrier well-foundedness implies the restricted sense. -/
theorem actualGroundingWF_of_wholeCarrier (m : Profile W B) (w : W)
    (h : WholeCarrierGroundingWF m w) : ActualGroundingWF m w :=
  restrictedWeakerControl.1 W B m w h

/-- The restricted sense does not imply the whole-carrier sense: at world
`false` of `strictProfile`, which is inhabited, the restricted sense holds and
the whole-carrier sense fails. -/
theorem wholeCarrier_strictly_stronger :
    InhabitedAt strictProfile false ∧ ActualGroundingWF strictProfile false ∧
      ¬ WholeCarrierGroundingWF strictProfile false :=
  restrictedWeakerControl.2

end TruthCore.Causality.SelectedRelationWF
