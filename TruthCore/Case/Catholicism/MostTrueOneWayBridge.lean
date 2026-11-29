module

public import TruthCore.Causality.GradesFrame
public import TruthCore.Greek.Aristotle.Metaphysics
public import TruthCore.Models.QuartaViaMaximumControls
public import TruthCore.Causality.Round3FourthWay

/-!
# Maximal truth to maximal being from a one-way comparison (#1840)

Lemma DAG Graph 4 of the blueprint pilot #1832. The Fourth Way's step *quae sunt
maxime vera, sunt maxime entia* (`MostTrueIsMostBeingReading`) has one verified
derivation, `Results.Aristotle.Metaphysics.MostTrueIsMostBeing.mostTrueIsMostBeing`,
from the full truth/being agreement `AsToBeingSoToTruthReading`: having truth iff
having being, and more true iff more a being. That proof uses only two of the four
directions. This module names the comparative direction it uses as its own premise:

* `MoreInBeingIsMoreTrueReading MoreIn verum esse`: whatever is more a being than
  another is more true than it. Only the order from being to truth is asserted;
  the converse (more true, therefore more a being) is not, nor any identity of
  the two comparatives.

With the existing q.4 a.1 ad 3 premise `ActualityOnlyInsofarAsBeingReading`
(whatever is in act in some respect has being), which supplies that a maximum in
truth has being, the one-way comparison gives the target. The proof factors
through `TruthOnlyWithBeing`, the instance of that premise at the respect of
truth, which is all it uses.

`InAct`, `MoreIn` and `esse` are the grades frame's fields
(`TruthCore.Causality.Grades.GradesFrame`; IN_ACT_4, MORE_1, DEF-ESSE). `verum` is
a supplied respect, as in `Grades.MostTrueIsMostBeing`: the respect of truth said of
things (DISAMB-TRUE), with the same thin parameter and open TRUE_3 interpretation
bridge as `AsToBeingSoToTruthReading` (docs/notes/source-fidelity-1849.md). No
relation between the fields is assumed; every premise below is OPEN.

Analyst formulation, attribution deferred: no claim states the one-way comparison.
-/

@[expose] public section

namespace TruthCore.Case.Catholicism.MostTrueOneWayBridge

open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (AsToBeingSoToTruthReading)

universe u v

/-- One-way order reflection from being to truth: whatever is more a being than
another is more true than it (`MoreIn esse x y → MoreIn verum x y`). The
comparative half of `AsToBeingSoToTruthReading` read from right to left, without
its converse and without the presence clause. -/
def MoreInBeingIsMoreTrueReading {Being : Sort u} {Respect : Sort v}
    (MoreIn : Respect → Being → Being → Prop) (verum esse : Respect) : Prop :=
  ∀ x y, MoreIn esse x y → MoreIn verum x y

/-- Truth only with being: whatever has truth has being. The instance of
`ActualityOnlyInsofarAsBeingReading` at the respect of truth, and the left-to-right
presence half of `AsToBeingSoToTruthReading`. Not a corpus statement; it isolates
what the derivation uses of the actuality premise. -/
def TruthOnlyWithBeing {Being : Sort u} {Respect : Sort v}
    (InAct : Being → Respect → Prop) (verum esse : Respect) : Prop :=
  ∀ x, InAct x verum → InAct x esse

/-- The converse comparative direction, from truth to being (Graph 1 of #1832
conjectures it as an input elsewhere). Used here only in a control. -/
def MoreTrueIsMoreInBeing {Being : Sort u} {Respect : Sort v}
    (MoreIn : Respect → Being → Being → Prop) (verum esse : Respect) : Prop :=
  ∀ x y, MoreIn verum x y → MoreIn esse x y

/-! ## Controls

Finite interpretations over `Bool` and the three-element carrier
`Round3FourthWay.Control.Trio` (reused for its axiom-free quantifier instances). Respects in the Boolean fixtures are
`QuartaViaMaximumControls.verum = false` and `esse = true`. Satisfiability and
omission only: a model shows that a premise is needed in that interpretation, not
that it is false, and no model is claimed to describe reality. -/

namespace Control

open TruthCore.Models.QuartaViaMaximumControls (verum esse)
open TruthCore.Causality.Round3FourthWay.Control (Trio)

/-- Strictness fixture, beings `Trio`, every being having every perfection. In
both respects `top` exceeds `a` and `b`; in truth `a` also exceeds `b`, a comparison
with no counterpart in being. Both comparatives are strict partial orders
(irreflexive and transitive), so the separation does not trade on a degenerate
comparative. The one-way comparison, actuality and the target hold, `top` is a
maximum in truth, and the full agreement fails. -/
def sInAct (_ : Trio) (_ : Bool) : Prop := True
def sMoreIn (r : Bool) (x y : Trio) : Prop :=
  (x = .top ∧ y ≠ .top) ∨ (r = verum ∧ x = .a ∧ y = .b)

/-- Omission of the actuality premise: everything has truth, nothing has being,
nothing is compared. -/
def nInAct (_ : Bool) (r : Bool) : Prop := r = verum
def nMoreIn (_ _ _ : Bool) : Prop := False

/-- Converse-direction fixture: everything has every perfection; `false` is more a
being than `true`, nothing is more true than anything. -/
def cInAct (_ _ : Bool) : Prop := True
def cMoreIn (r x y : Bool) : Prop := r = esse ∧ x = false ∧ y = true

/-- Three respects (`a` truth, `b` being, `top` another perfection). `true` has
truth and being and not the third; `false` has only the third perfection and no
being. Truth only with being holds (with something true), the full agreement
holds with nothing compared, and actuality fails at `false`. -/
def tInAct (x : Bool) (r : Trio) : Prop :=
  (x = true ∧ r ≠ .top) ∨ (x = false ∧ r = .top)

/-- Probe fixture of control 7 (#2190): `false` has truth only, `true` has every
perfection and is more true than `false`; nothing is compared in being. -/
def pInAct (x r : Bool) : Prop := x = true ∨ r = verum
def pMoreIn (r x y : Bool) : Prop := r = verum ∧ x = true ∧ y = false

/-- Probe fixture of control 6 (#2190), beings `Trio`: `top` is more true than `a` and
`b`; `b` is more a being than `a` without being more true than it. -/
def qInAct (_ : Trio) (_ : Bool) : Prop := True
def qMoreIn (r : Bool) (x y : Trio) : Prop :=
  (r = verum ∧ x = .top ∧ (y = .a ∨ y = .b)) ∨ (r = esse ∧ x = .b ∧ y = .a)

/-- The controls, one conjunct per numbered item.

1. Strictness and nonvacuity: actuality, the one-way comparison and the target
   hold, a maximum in truth exists (`top`), and the full agreement fails; both
   comparatives of the fixture are irreflexive and transitive in every respect.
2. Omission of the one-way comparison (`CrossedTops`, reused): actuality holds,
   the comparison fails, the target fails.
3. Omission of actuality: the one-way comparison holds, truth-only-with-being
   fails, the target fails.
4. The converse direction does not suffice: actuality and the truth-to-being
   comparison hold, the target fails.
5. Truth only with being and the full agreement hold, with something true, and
   actuality fails: neither entails actuality.
6. #2190 probe: the target and actuality hold, the one-way comparison fails.
7. #2190 probe: the target and the one-way comparison hold, actuality fails, with
   a maximum in truth (`true`). -/
def Controls : Prop :=
  (ActualityOnlyInsofarAsBeingReading sInAct esse ∧
    MoreInBeingIsMoreTrueReading sMoreIn verum esse ∧
    MostTrueIsMostBeingReading sInAct sMoreIn verum esse ∧
    IsMaximumIn sInAct sMoreIn verum .top ∧
    ¬ AsToBeingSoToTruthReading sInAct sMoreIn verum esse ∧
    (∀ r x, ¬ sMoreIn r x x) ∧
    (∀ r x y z, sMoreIn r x y → sMoreIn r y z → sMoreIn r x z)) ∧
  (ActualityOnlyInsofarAsBeingReading
      TruthCore.Models.QuartaViaMaximumControls.CrossedTops.inAct esse ∧
    ¬ MoreInBeingIsMoreTrueReading
      TruthCore.Models.QuartaViaMaximumControls.CrossedTops.moreIn verum esse ∧
    ¬ MostTrueIsMostBeingReading TruthCore.Models.QuartaViaMaximumControls.CrossedTops.inAct
      TruthCore.Models.QuartaViaMaximumControls.CrossedTops.moreIn verum esse) ∧
  (MoreInBeingIsMoreTrueReading nMoreIn verum esse ∧
    ¬ TruthOnlyWithBeing nInAct verum esse ∧
    ¬ MostTrueIsMostBeingReading nInAct nMoreIn verum esse) ∧
  (ActualityOnlyInsofarAsBeingReading cInAct esse ∧
    MoreTrueIsMoreInBeing cMoreIn verum esse ∧
    ¬ MostTrueIsMostBeingReading cInAct cMoreIn verum esse) ∧
  (TruthOnlyWithBeing tInAct Trio.a Trio.b ∧ tInAct true Trio.a ∧
    AsToBeingSoToTruthReading tInAct (fun _ _ _ => False) Trio.a Trio.b ∧
    ¬ ActualityOnlyInsofarAsBeingReading tInAct Trio.b) ∧
  (MostTrueIsMostBeingReading qInAct qMoreIn verum esse ∧
    ActualityOnlyInsofarAsBeingReading qInAct esse ∧
    ¬ MoreInBeingIsMoreTrueReading qMoreIn verum esse) ∧
  (MostTrueIsMostBeingReading pInAct pMoreIn verum esse ∧
    MoreInBeingIsMoreTrueReading pMoreIn verum esse ∧
    IsMaximumIn pInAct pMoreIn verum true ∧
    ¬ ActualityOnlyInsofarAsBeingReading pInAct esse)

end Control

end TruthCore.Case.Catholicism.MostTrueOneWayBridge
