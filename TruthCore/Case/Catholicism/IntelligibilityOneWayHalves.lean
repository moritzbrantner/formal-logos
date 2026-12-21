module

public import TruthCore.Case.Catholicism.MostTrueOneWayBridge

/-!
# The one-way comparison from being to truth, through intelligibility (#1840)

Next test 1 of `docs/notes/most-true-one-way-bridge-1840.md`. The one-way
comparison `MoreInBeingIsMoreTrueReading` (whatever is more a being than another
is more true than it) suffices, with q.4 a.1 ad 3, for the Fourth Way's step from
maximal truth to maximal being. The existing intelligibility route (argument
`2db4a37a`) derives the full truth/being agreement `AsToBeingSoToTruthReading`
from two biconditionals over the distinct respect of intelligibility:

* `Round3FourthWay.TruthOfThingsIsIntelligibility` (q.16 a.1, a.3): having truth
  iff being intelligible, more true iff more intelligible;
* `Round3FourthWay.IntelligibilityProportionedToBeing` (q.16 a.3): being
  intelligible iff having being, more intelligible iff more a being.

The one-way comparison needs only one direction of each comparative clause. This
module names those two directions as their own premises:

* `MoreInBeingIsMoreIntelligibleReading`: whatever is more a being than another is
  more intelligible than it (the comparative that a monotone grounding of
  intelligibility by being would give; no grounding relation is formalized);
* `MoreIntelligibleIsMoreTrueReading`: whatever is more intelligible than another
  is more true than it.

Neither converse is asserted, nor any clause about which things have truth,
intelligibility or being. Both have the same comparative-inclusion form as
`MoreInBeingIsMoreTrueReading` at other respects; they are kept as distinct
declarations because each binds a different pair of senses (intelligibility,
DEF `347a22c0`, with being or with truth).

`MoreIn` is the primitive comparative MORE_1 of the grades frame, with no order
laws; `verum` and `intel` are supplied respects, as in `Round3FourthWay`.
Every premise is OPEN. Analyst formulations, attribution deferred: no claim
states either one-way half.
-/

@[expose] public section

namespace TruthCore.Case.Catholicism.IntelligibilityOneWayHalves

open TruthCore.Case.Catholicism.MostTrueOneWayBridge (MoreInBeingIsMoreTrueReading)
open TruthCore.Causality.Round3FourthWay
  (TruthOfThingsIsIntelligibility IntelligibilityProportionedToBeing)
open TruthCore.Greek.Aristotle.Metaphysics (AsToBeingSoToTruthReading)

universe u v

/-- Being to intelligibility, one way: whatever is more a being than another is
more intelligible than it (`MoreIn esse x y → MoreIn intel x y`). The comparative
clause of `IntelligibilityProportionedToBeing` read from being to
intelligibility, without its converse and without the presence clause. -/
def MoreInBeingIsMoreIntelligibleReading {Being : Sort u} {Respect : Sort v}
    (MoreIn : Respect → Being → Being → Prop) (intel esse : Respect) : Prop :=
  ∀ x y, MoreIn esse x y → MoreIn intel x y

/-- Intelligibility to truth, one way: whatever is more intelligible than another
is more true than it (`MoreIn intel x y → MoreIn verum x y`). The comparative
clause of `TruthOfThingsIsIntelligibility` read from intelligibility to truth,
without its converse and without the presence clause. -/
def MoreIntelligibleIsMoreTrueReading {Being : Sort u} {Respect : Sort v}
    (MoreIn : Respect → Being → Being → Prop) (verum intel : Respect) : Prop :=
  ∀ x y, MoreIn intel x y → MoreIn verum x y

/-! ## Controls

Finite interpretations whose respects are the three-element
`Round3FourthWay.Control.Trio` (reused for its axiom-free quantifier instances):
`a` is truth, `top` intelligibility and `b` being. Beings are `Trio` or `Bool`;
in every fixture everything has every perfection, so the presence clauses hold
and only the comparatives vary. Satisfiability and omission only: a model shows
that a premise is needed in that interpretation, not that it is false, and no
model is claimed to describe reality. -/

namespace Control

open TruthCore.Causality.Round3FourthWay.Control (Trio)

/-- The respect of truth in the fixtures. -/
abbrev tru : Trio := .a
/-- The respect of intelligibility in the fixtures. -/
abbrev itl : Trio := .top
/-- The respect of being in the fixtures. -/
abbrev ess : Trio := .b

/-- Everything has every perfection. -/
def allIn {Being : Type} (_ : Being) (_ : Trio) : Prop := True

/-- Strictness fixture for the being-to-intelligibility half, beings `Trio`. In
every respect `top` exceeds `a` and `b`; in intelligibility and in truth `a` also
exceeds `b`, a comparison with no counterpart in being. Every comparative is a
strict partial order. -/
def iMoreIn (r : Trio) (x y : Trio) : Prop :=
  (x = .top ∧ y ≠ .top) ∨ (r ≠ ess ∧ x = .a ∧ y = .b)

/-- Strictness fixture for the intelligibility-to-truth half, beings `Trio`. As
`iMoreIn`, but only truth has the extra comparison of `a` over `b`. -/
def tMoreIn (r : Trio) (x y : Trio) : Prop :=
  (x = .top ∧ y ≠ .top) ∨ (r = tru ∧ x = .a ∧ y = .b)

/-- Omission of the being-to-intelligibility half: `true` is more a being than
`false`, nothing is compared in intelligibility or truth. -/
def oiMoreIn (r : Trio) (x y : Bool) : Prop := r = ess ∧ x = true ∧ y = false

/-- Omission of the intelligibility-to-truth half: `true` is more a being and
more intelligible than `false`, nothing is compared in truth. -/
def otMoreIn (r : Trio) (x y : Bool) : Prop := r ≠ tru ∧ x = true ∧ y = false

/-- Probe fixture (#2190): `true` is more a being and more true than `false`,
nothing is compared in intelligibility. -/
def piMoreIn (r : Trio) (x y : Bool) : Prop := r ≠ itl ∧ x = true ∧ y = false

/-- Probe fixture (#2190), beings `Trio`: `top` is more than `a` in every
respect; in intelligibility `a` is also more than `b`, with no counterpart in
truth. -/
def ptMoreIn (r : Trio) (x y : Trio) : Prop :=
  (x = .top ∧ y = .a) ∨ (r = itl ∧ x = .a ∧ y = .b)

/-- The controls, one conjunct per numbered item. `C` abbreviates the conclusion
`MoreInBeingIsMoreTrueReading` (more a being, therefore more true).

1. Strictness of the being-to-intelligibility half: both halves
   and `C` hold, the intelligibility-to-truth biconditional of `1568610e` holds,
   the proportion of intelligibility to being (`2a0e7f12`) fails, and so does the
   full truth/being agreement (`5a948c37`); every comparative is irreflexive and
   transitive.
2. Strictness of the intelligibility-to-truth half: both halves and `C` hold,
   `2a0e7f12` holds, `1568610e` fails, and so does `5a948c37`; every comparative
   is irreflexive and transitive.
3. Omission of the being-to-intelligibility half: the other half holds and `C`
   fails.
4. Omission of the intelligibility-to-truth half: the other half holds and `C`
   fails.
5. #2190 probe: `C` and the intelligibility-to-truth half hold, the
   being-to-intelligibility half fails, with something more a being than
   something.
6. #2190 probe: `C` and the being-to-intelligibility half hold, the
   intelligibility-to-truth half fails, with something more a being than
   something. -/
def Controls : Prop :=
  (MoreInBeingIsMoreIntelligibleReading iMoreIn itl ess ∧
    MoreIntelligibleIsMoreTrueReading iMoreIn tru itl ∧
    MoreInBeingIsMoreTrueReading iMoreIn tru ess ∧
    TruthOfThingsIsIntelligibility allIn iMoreIn tru itl ∧
    ¬ IntelligibilityProportionedToBeing allIn iMoreIn itl ess ∧
    ¬ AsToBeingSoToTruthReading allIn iMoreIn tru ess ∧
    (∀ r x, ¬ iMoreIn r x x) ∧
    (∀ r x y z, iMoreIn r x y → iMoreIn r y z → iMoreIn r x z)) ∧
  (MoreInBeingIsMoreIntelligibleReading tMoreIn itl ess ∧
    MoreIntelligibleIsMoreTrueReading tMoreIn tru itl ∧
    MoreInBeingIsMoreTrueReading tMoreIn tru ess ∧
    ¬ TruthOfThingsIsIntelligibility allIn tMoreIn tru itl ∧
    IntelligibilityProportionedToBeing allIn tMoreIn itl ess ∧
    ¬ AsToBeingSoToTruthReading allIn tMoreIn tru ess ∧
    (∀ r x, ¬ tMoreIn r x x) ∧
    (∀ r x y z, tMoreIn r x y → tMoreIn r y z → tMoreIn r x z)) ∧
  (MoreIntelligibleIsMoreTrueReading oiMoreIn tru itl ∧
    ¬ MoreInBeingIsMoreIntelligibleReading oiMoreIn itl ess ∧
    ¬ MoreInBeingIsMoreTrueReading oiMoreIn tru ess) ∧
  (MoreInBeingIsMoreIntelligibleReading otMoreIn itl ess ∧
    ¬ MoreIntelligibleIsMoreTrueReading otMoreIn tru itl ∧
    ¬ MoreInBeingIsMoreTrueReading otMoreIn tru ess) ∧
  (MoreInBeingIsMoreTrueReading piMoreIn tru ess ∧
    MoreIntelligibleIsMoreTrueReading piMoreIn tru itl ∧
    ¬ MoreInBeingIsMoreIntelligibleReading piMoreIn itl ess ∧
    piMoreIn ess true false) ∧
  (MoreInBeingIsMoreTrueReading ptMoreIn tru ess ∧
    MoreInBeingIsMoreIntelligibleReading ptMoreIn itl ess ∧
    ¬ MoreIntelligibleIsMoreTrueReading ptMoreIn tru itl ∧
    ptMoreIn ess .top .a)

end Control

end TruthCore.Case.Catholicism.IntelligibilityOneWayHalves
