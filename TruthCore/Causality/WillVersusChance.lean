module

public import TruthCore.Modal.PrussPowerPremises
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.IntellectWill

/-!
# Choice versus chance at a necessary, patientless source (stage two, `66aecdd7`)

Analyst formulations, attribution deferred (logic first). Merged #1897
(`TruthCore.Modal.PrussPowerPremises`) showed that, granting P1′ and P2δ on one
of its warrants, the holder of the power for the joint absence of the actual
contingent concreta is a necessary being whose giving of being varies across
worlds where it exists, in the withholding form (`TwoWayGiverAt`). Its planned
step to will (the "Θ.5 bridge") is blocked by the **chance rival**: an
indeterministic non-rational power has the same two-way profile without choice.
This module asks what discriminates choice from chance at such a source.

**What is new.** One overlay of agency primitives on the shared
`CausalityFrame` (`AgencyFrame`): intrinsic states, external conditions of a
giving, powers, a classification of powers as rational, and the exercise of a
power in a giving. With them:

- three senses of *chance* (incidental coincidence, variation of the set-up,
  indeterministic propensity) and a willed two-way profile, each typed on the
  same giving relation `GivesTo` (#1897, frame primitive `GivesAt`);
- the variation-ground principle (VG): a difference in giving needs a
  difference in set-up;
- the Θ.5 principle restricted to non-rational powers (DNP′): a power
  exercised in a giving that is withheld under the same set-up is rational.

**Relation to existing work.** #742 (`ExplanatorySymmetry`, note
`explanatory-symmetry-742.md`) found that four structural marks do not
separate personal choice from an indeterministic set-up and that a personal
flag would be circular. `Rational` here is a primitive classification of
powers, not a discharge of that finding: the results below locate *which
premises* mention it, and the flip law shows that nothing else in the overlay
separates a willed from a chancy two-way giver. #1737 (`OptimalCreationChoice`)
found that extensional output tracking is not an intentional explanation; no
tracking relation is used here.

`Rational p` has a stated meaning (an inclination following intellectual
apprehension of the good; Θ.5's "desire or will"), but Lean gives it no content
beyond the premises that mention it. HAS_WILL_1 (`HasWill`, DEF `7c64b499`)
stays the existing primitive predicate; its passage to and from having a
rational power is an explicit bridge premise in each direction.

Every model in the Solution is a finite structural surrogate on #1897's
two-world frames, never a certificate of metaphysical possibility.
See `docs/notes/will-versus-chance.md`.
-/

@[expose] public section

namespace TruthCore.Causality.WillVersusChance

open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Modal.PrussPowerPremises (GivesTo GivingSameIn TwoWayGiverAt)
open TruthCore.Modal.ModalGrounding (NoActualContingentConcreteIn)
open TruthCore.Latin.Aquinas.SummaTheologiae (WillFollowsIntellectReading)

variable {W B T R S P : Type}

/-! ## The agency overlay -/

/-- Agency primitives over worlds `W`, beings `B`, intrinsic states `S` and
powers `P`. Every field is a primitive; no relation between fields, or between
a field and the `CausalityFrame`, is assumed. Bridges are explicit premises. -/
structure AgencyFrame (W B S P : Type) where
  /-- `StateAt v y s`: in world `v`, `y` has the intrinsic (non-relational)
  state `s`: a quality, a disposition, a propensity value or a mental state.
  Example: a coin's bias; an agent's present intention. Non-example: a relation
  to what `y` gives being (an extrinsic denomination). -/
  StateAt : W → B → S → Prop
  /-- `ConditionOf v y z`: in world `v`, the being `z` is an external condition
  of `y`'s giving: a patient, an occasion, a concurring cause. Example: the
  fuel on which fire acts. Non-example: what `y` gives being (the effect). -/
  ConditionOf : W → B → B → Prop
  /-- `PowerOf y p`: `p` is an active power of `y`, a principle of its
  operation. World-independent. -/
  PowerOf : B → P → Prop
  /-- `Rational p`: `p` is a rational power, an inclination that follows
  intellectual apprehension of the good (Met. Θ.5's "desire or will"; HAS_WILL_1's
  "inclination of an intellectual nature toward the good apprehended"). A
  classification of powers with no further content in Lean. Example: a
  craftsman's will to build. Non-examples: fire's heating; a radioactive
  nucleus's propensity to decay. -/
  Rational : P → Prop
  /-- `Exercises v y x p`: in world `v`, `y`'s giving `x` being is an exercise
  of the power `p`. -/
  Exercises : W → B → B → P → Prop

/-- The same overlay with powers reclassified by `Q`: every other field is
unchanged. Used by the flip law. -/
def AgencyFrame.reclassify (A : AgencyFrame W B S P) (Q : P → Prop) : AgencyFrame W B S P :=
  { A with Rational := Q }

/-! ## Set-up, exercise and one power -/

/-- The SET-UP of `y`'s giving is the same in worlds `u` and `v`: the same
intrinsic states of `y`, and the same external conditions of its giving. -/
def SetupSameIn (A : AgencyFrame W B S P) (y : B) (u v : W) : Prop :=
  (∀ s, A.StateAt u y s ↔ A.StateAt v y s) ∧ (∀ z, A.ConditionOf u y z ↔ A.ConditionOf v y z)

/-- INVARIANT SET-UP at `w`: at every world accessible from `w` where `y`
exists, the set-up of its giving is the same as at `w`. The frame surrogate for
a simple (no varying intrinsic state) and patientless (no varying external
condition) source. Example: an immutable being with no patient. Non-examples: a
die (its initial conditions vary); an agent who changes its mind. -/
def SetupInvariantAt (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W) (y : B) :
    Prop :=
  ∀ v, F.history.ontic.frame.access w v → F.history.ontic.ExistsAt v y → SetupSameIn A y w v

/-- `GivesBy F A v y x p`: in world `v`, `y` gives `x` being (`GivesTo`, DEF
`62dfa893`) by exercising its power `p`. -/
def GivesBy (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (v : W) (y x : B) (p : P) :
    Prop :=
  GivesTo F v y x ∧ A.Exercises v y x p

/-- ONE POWER: all powers of `y` are one. The power-level aspect of simplicity
(ST I q.19 a.4 ad 4: knowledge directing, will commanding and power executing,
"Sed haec omnia in Deo unum sunt"; navigation). Example: on Aquinas's account,
God. Non-example: a human, whose intellect, will and nutritive powers differ. -/
def OnePower (A : AgencyFrame W B S P) (y : B) : Prop :=
  ∀ p q, A.PowerOf y p → A.PowerOf y q → p = q

/-! ## Three senses of chance, and willed two-way giving

All four are refinements of the two-way or varying profile of #1897. -/

/-- CHANCE_1, INCIDENTAL (surrogate for Aristotle's chance, *Physics* II.5–6,
navigation): `y`'s giving differs between `w` and an accessible world where it
exists, and some other being is an external condition of the giving at one of
the two worlds and not at the other. It types only a necessary condition of
incidental causation (a concurring cause that varies); "for the sake of
something" and "not always or for the most part" are not typed. Example: a
debt repaid because the creditor happened to go to the market. -/
def IncidentalVariationAt (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W)
    (y : B) : Prop :=
  F.history.ontic.ExistsAt w y ∧ ∃ v, F.history.ontic.frame.access w v ∧
    F.history.ontic.ExistsAt v y ∧ ¬ GivingSameIn F y w v ∧
    ∃ z, z ≠ y ∧ ¬ (A.ConditionOf w y z ↔ A.ConditionOf v y z)

/-- CHANCE_2, VARYING SET-UP (deterministic or statistical chance): `y`'s
giving differs between `w` and an accessible world where it exists, and the
set-up differs there too. Example: a coin toss, whose outcome tracks varying
initial conditions. It does not require that the difference in set-up
determines the outcome. -/
def SetupVariationAt (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W) (y : B) :
    Prop :=
  F.history.ontic.ExistsAt w y ∧ ∃ v, F.history.ontic.frame.access w v ∧
    F.history.ontic.ExistsAt v y ∧ ¬ GivingSameIn F y w v ∧ ¬ SetupSameIn A y w v

/-- CHANCE_3, INDETERMINISTIC PROPENSITY: `y` exists at `w` and gives some `x`
being at `w` by a non-rational power `p`, and at an accessible world where `y`
exists with the same set-up, `y` does not give `x` being. Example (on
indeterministic readings of quantum mechanics): a nucleus that decays in one
course of events and not in another from the same state. Pruss's "perhaps
non-deterministic" first cause, read impersonally. No probability measure is
typed: only the same-set-up, different-outcome profile of a non-rational
power. -/
def PropensityChanceAt (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W) (y : B) :
    Prop :=
  F.history.ontic.ExistsAt w y ∧ ∃ p x v, A.PowerOf y p ∧ ¬ A.Rational p ∧
    F.history.ontic.frame.access w v ∧ F.history.ontic.ExistsAt v y ∧ SetupSameIn A y w v ∧
    GivesBy F A w y x p ∧ ¬ GivesTo F v y x

/-- WILLED TWO-WAY GIVING (choice): as `PropensityChanceAt`, with a rational
power. Example: on Aquinas's account, God giving a creature being by his will,
which "determinat seipsam" to an object to which it has a non-necessary
relation (ST I q.19 a.3 ad 5; navigation). It differs from CHANCE_3 only in
`Rational` (flip law). -/
def WilledTwoWayAt (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W) (y : B) :
    Prop :=
  F.history.ontic.ExistsAt w y ∧ ∃ p x v, A.PowerOf y p ∧ A.Rational p ∧
    F.history.ontic.frame.access w v ∧ F.history.ontic.ExistsAt v y ∧ SetupSameIn A y w v ∧
    GivesBy F A w y x p ∧ ¬ GivesTo F v y x

/-! ## Premises (all OPEN) -/

/-- OPEN (VG, variation needs a varying set-up): if `y` exists at `w` and at an
accessible world `v` and gives being otherwise there, the set-up of its giving
differs between `w` and `v`. The frame analogue of the difference-making demand
in ST I q.19 a.3 obj. 5 ("ab eo quod est ad utrumlibet, non sequitur aliqua
actio, nisi ab aliquo alio inclinetur ad unum"); the objection names an
external determiner, VG also accepts an intrinsic difference. Not attributed.
It applies to every power alike, rational or not. -/
def VariationNeedsVaryingSetup (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W) :
    Prop :=
  ∀ y v, F.history.ontic.frame.access w v → F.history.ontic.ExistsAt w y →
    F.history.ontic.ExistsAt v y → ¬ GivingSameIn F y w v → ¬ SetupSameIn A y w v

/-- OPEN (DNP′, Θ.5 restricted to non-rational powers, contrapositive form): if
`y` exists at `w` and gives `x` being there by its power `p`, and at an
accessible world where `y` exists with the same set-up it does not give `x`
being, then `p` is rational. Met. Θ.5 (1048a, Ross, navigation): for
non-rational potencies, "when the agent and the patient meet ... the one must
act", for rational ones "something else ... decides; I mean by this, desire or
will"; ST I q.19 a.4 co. (read): "natura uno et eodem modo operatur, nisi
impediatur". The exact denial of indeterministic non-rational powers at `w`
(law 4). -/
def SameSetupVariationIsRational (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W) :
    Prop :=
  ∀ y p x v, F.history.ontic.ExistsAt w y → F.history.ontic.frame.access w v →
    F.history.ontic.ExistsAt v y → A.PowerOf y p → SetupSameIn A y w v →
    GivesBy F A w y x p → ¬ GivesTo F v y x → A.Rational p

/-- OPEN (giving is an operation of the giver): whenever `y` gives `x` being in a
world, that giving is the exercise of some power of `y`. -/
def GivingExercisesOwnPower (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) : Prop :=
  ∀ v y x, GivesTo F v y x → ∃ p, A.PowerOf y p ∧ A.Exercises v y x p

/-- OPEN bridge (HAS_WILL_1 to a rational power): whatever has will has some
rational power. HAS_WILL_1 is "the inclination of an intellectual nature toward
the good apprehended" (DEF `7c64b499`); this reads having that inclination as
having a power of the rational class. -/
def WillIsRationalPower (A : AgencyFrame W B S P) (HasWill : B → Prop) : Prop :=
  ∀ y, HasWill y → ∃ p, A.PowerOf y p ∧ A.Rational p

/-- OPEN bridge (a rational power to HAS_WILL_1): whatever has a rational power
has will. The converse direction of `WillIsRationalPower`; near-definitional
under DEF `7c64b499`, as `b7b10ad2` is for inclination following an
intelligible form. -/
def RationalPowerIsWill (A : AgencyFrame W B S P) (HasWill : B → Prop) : Prop :=
  ∀ y p, A.PowerOf y p → A.Rational p → HasWill y

/-- OPEN (the holder's set-up is invariant): whatever has at `w` a power for the
joint absence of the concrete beings contingent at `w` has an invariant set-up
at `w`: no intrinsic state or external condition of its giving differs at an
accessible world where it exists. The simplicity-and-patientlessness reading of
#1897's holder; not derived from its necessity. -/
def ActualAbsenceHoldersSetupInvariant (F : CausalityFrame W B T R) (A : AgencyFrame W B S P)
    (PowerFor : W → B → (W → Prop) → Prop) (concrete : B → Prop) (w : W) : Prop :=
  ∀ y, PowerFor w y (NoActualContingentConcreteIn F concrete w) → SetupInvariantAt F A w y

/-! ## Conclusions -/

/-- No being with an invariant set-up at `w` is a two-way giver at `w`. Covers
willed and chancy two-way giving alike. -/
def NoTwoWayGiverWithInvariantSetup (F : CausalityFrame W B T R) (A : AgencyFrame W B S P)
    (w : W) : Prop :=
  ∀ y, SetupInvariantAt F A w y → ¬ TwoWayGiverAt F w y

/-- Every giving, in any world, by an intellectual being all of whose powers are
one is the exercise of a rational power of it. -/
def OnePowerIntellectualGivingWilled (F : CausalityFrame W B T R) (A : AgencyFrame W B S P)
    (HasIntellect : B → Prop) : Prop :=
  ∀ y, HasIntellect y → OnePower A y → ∀ v x, GivesTo F v y x →
    ∃ p, A.PowerOf y p ∧ A.Rational p ∧ A.Exercises v y x p

/-- Every two-way giver at `w` with an invariant set-up there has will
(HAS_WILL_1, the capacity). -/
def InvariantSetupTwoWayGiversWill (F : CausalityFrame W B T R) (A : AgencyFrame W B S P)
    (HasWill : B → Prop) (w : W) : Prop :=
  ∀ y, SetupInvariantAt F A w y → TwoWayGiverAt F w y → HasWill y

/-- Some being at `w` has a power for the joint absence of the concrete beings
contingent at `w`, is a two-way giver at `w`, and has will (HAS_WILL_1). -/
def ActualAbsenceHolderHasWill (F : CausalityFrame W B T R)
    (PowerFor : W → B → (W → Prop) → Prop) (concrete : B → Prop) (HasWill : B → Prop) (w : W) :
    Prop :=
  ∃ y, F.history.ontic.ExistsAt w y ∧ PowerFor w y (NoActualContingentConcreteIn F concrete w) ∧
    TwoWayGiverAt F w y ∧ HasWill y

/-! ## Laws and models -/

namespace Model

open TruthCore.Modal.PrussPowerPremises.Model
open TruthCore.Modal.ModalGrounding (SomeContingentConcreteAt)
open TruthCore.Modal.PrussPowerPremises (ActualAbsenceByWithholding)

/-- General laws.

1. **Simple, patientless sources exclude two senses of chance.** With an
   invariant set-up at `w`, `y` has neither incidental (CHANCE_1) nor
   set-up (CHANCE_2) variation at `w`.
2. **VG is symmetric.** With VG and an invariant set-up at `w`, `y` is neither
   a chancy (CHANCE_3) nor a willed two-way giver at `w`.
3. **VG strengthens DNP′.** VG at `w` gives DNP′ at `w`.
4. **DNP′ excludes propensity chance.** DNP′ at `w` gives that no being has
   CHANCE_3 at `w`.
5. **The flip.** Reclassifying every power as non-rational turns a willed
   two-way giver into a CHANCE_3 giver, and reclassifying every power as
   rational does the converse; the set-up relation is unchanged by
   reclassification.
6. **One power and will exclude chance.** If having will is having a rational
   power, a being with will and one power has no CHANCE_3 at any world.
7. Willed two-way giving and CHANCE_3 are both two-way giving (#1897). -/
def Laws : Prop :=
  (∀ (W B T R S P : Type) (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W) (y : B),
    SetupInvariantAt F A w y → ¬ IncidentalVariationAt F A w y ∧ ¬ SetupVariationAt F A w y) ∧
  (∀ (W B T R S P : Type) (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W) (y : B),
    VariationNeedsVaryingSetup F A w → SetupInvariantAt F A w y →
      ¬ PropensityChanceAt F A w y ∧ ¬ WilledTwoWayAt F A w y) ∧
  (∀ (W B T R S P : Type) (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W),
    VariationNeedsVaryingSetup F A w → SameSetupVariationIsRational F A w) ∧
  (∀ (W B T R S P : Type) (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W),
    SameSetupVariationIsRational F A w → ∀ y, ¬ PropensityChanceAt F A w y) ∧
  (∀ (W B T R S P : Type) (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W) (y : B),
    (WilledTwoWayAt F A w y → PropensityChanceAt F (A.reclassify fun _ => False) w y) ∧
    (PropensityChanceAt F A w y → WilledTwoWayAt F (A.reclassify fun _ => True) w y) ∧
    (∀ Q u v, SetupSameIn (A.reclassify Q) y u v ↔ SetupSameIn A y u v)) ∧
  (∀ (W B T R S P : Type) (F : CausalityFrame W B T R) (A : AgencyFrame W B S P)
      (HasWill : B → Prop) (w : W) (y : B),
    WillIsRationalPower A HasWill → HasWill y → OnePower A y → ¬ PropensityChanceAt F A w y) ∧
  (∀ (W B T R S P : Type) (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W) (y : B),
    (WilledTwoWayAt F A w y → TwoWayGiverAt F w y) ∧
    (PropensityChanceAt F A w y → TwoWayGiverAt F w y))

/-! ### Overlays on #1897's two-world frames (`Bg`: `g`, `c`, `d`) -/

/-- `g` alone has a state (one constant state), no external conditions, one
power, rational, exercised in all of `g`'s giving. The simple, rational source. -/
def simpleRational : AgencyFrame Bool Bg Unit Unit where
  StateAt := fun _ y _ => y = .g
  ConditionOf := fun _ _ _ => False
  PowerOf := fun y _ => y = .g
  Rational := fun _ => True
  Exercises := fun _ y _ _ => y = .g

/-- As `simpleRational`, with the one power non-rational: the simple chancy
source. -/
def simpleChancy : AgencyFrame Bool Bg Unit Unit :=
  simpleRational.reclassify fun _ => False

/-- `g` has two powers: `true` rational, `false` non-rational; its giving
exercises the non-rational one. The intellectual chancer. -/
def twoPowerChancer : AgencyFrame Bool Bg Unit Bool where
  StateAt := fun _ y _ => y = .g
  ConditionOf := fun _ _ _ => False
  PowerOf := fun y _ => y = .g
  Rational := fun p => p = true
  Exercises := fun _ y _ p => y = .g ∧ p = false

/-- `g` has one rational power, which no giving exercises. -/
def idleRational : AgencyFrame Bool Bg Unit Unit where
  StateAt := fun _ y _ => y = .g
  ConditionOf := fun _ _ _ => False
  PowerOf := fun y _ => y = .g
  Rational := fun _ => True
  Exercises := fun _ _ _ _ => False

/-- No powers and no exercise. -/
def powerless : AgencyFrame Bool Bg Unit Unit where
  StateAt := fun _ y _ => y = .g
  ConditionOf := fun _ _ _ => False
  PowerOf := fun _ _ => False
  Rational := fun _ => True
  Exercises := fun _ _ _ _ => False

/-- `g`'s intrinsic state is the world's label: it varies. One non-rational
power, exercised in all of `g`'s giving. -/
def varyingState : AgencyFrame Bool Bg Bool Unit where
  StateAt := fun v y s => y = .g ∧ s = v
  ConditionOf := fun _ _ _ => False
  PowerOf := fun y _ => y = .g
  Rational := fun _ => False
  Exercises := fun _ y _ _ => y = .g

/-- `d` is an external condition of `g`'s giving at `false` only; one
non-rational power. -/
def concurrence : AgencyFrame Bool Bg Unit Unit where
  StateAt := fun _ y _ => y = .g
  ConditionOf := fun v y z => y = .g ∧ z = .d ∧ v = false
  PowerOf := fun y _ => y = .g
  Rational := fun _ => False
  Exercises := fun _ y _ _ => y = .g

/-- Only `g`. -/
def onlyG (x : Bg) : Prop := x = .g

/-- Nothing. -/
def nobody (_ : Bg) : Prop := False

/-- **Theist nonvacuity** (`theistG`, `simpleRational`, actual world `false`;
`g` has intellect and will): every premise of arguments 2, 3 and 4 and every
conclusion hold; `g` has an invariant set-up, one power and a willed two-way
profile; VG fails. Admissible on classical theism (creation by will). -/
def TheistNonvacuity : Prop :=
  WillFollowsIntellectReading onlyG onlyG ∧
  WillIsRationalPower simpleRational onlyG ∧
  GivingExercisesOwnPower theistG simpleRational ∧
  OnePowerIntellectualGivingWilled theistG simpleRational onlyG ∧
  SameSetupVariationIsRational theistG simpleRational false ∧
  RationalPowerIsWill simpleRational onlyG ∧
  InvariantSetupTwoWayGiversWill theistG simpleRational onlyG false ∧
  ActualAbsenceByWithholding theistG gPower allC false ∧
  SomeContingentConcreteAt theistG allC false ∧
  ActualAbsenceHoldersSetupInvariant theistG simpleRational gPower allC false ∧
  ActualAbsenceHolderHasWill theistG gPower allC onlyG false ∧
  SetupInvariantAt theistG simpleRational false .g ∧ OnePower simpleRational .g ∧
  WilledTwoWayAt theistG simpleRational false .g ∧
  ¬ VariationNeedsVaryingSetup theistG simpleRational false

/-- **The chance rival** (`theistG`, `simpleChancy`; nothing has intellect or
will): the same frame, set-up and giving as the theist model, with the one power
non-rational. Giving exercises a power, the two bridges hold vacuously, the
holder's set-up is invariant and the joint absence is realized by withholding;
DNP′ fails, `g` has CHANCE_3, and the conclusions of arguments 3 and 4 fail.
VG fails here too. The omission model of DNP′ (arguments 3 and 4). Admissible on
a necessary non-rational source with an indeterministic propensity (Pruss's
"non-deterministically produces", read impersonally). -/
def ChanceRival : Prop :=
  GivingExercisesOwnPower theistG simpleChancy ∧
  RationalPowerIsWill simpleChancy nobody ∧
  WillIsRationalPower simpleChancy nobody ∧
  ActualAbsenceByWithholding theistG gPower allC false ∧
  SomeContingentConcreteAt theistG allC false ∧
  ActualAbsenceHoldersSetupInvariant theistG simpleChancy gPower allC false ∧
  ¬ SameSetupVariationIsRational theistG simpleChancy false ∧
  PropensityChanceAt theistG simpleChancy false .g ∧
  ¬ InvariantSetupTwoWayGiversWill theistG simpleChancy nobody false ∧
  ¬ ActualAbsenceHolderHasWill theistG gPower allC nobody false ∧
  ¬ VariationNeedsVaryingSetup theistG simpleChancy false

/-- **The intellectual chancer** (`theistG`, `twoPowerChancer`; `g` has
intellect and will): will follows intellect, will is a rational power, giving
exercises a power, and a rational power is will; `g` has will and, with two
powers, gives being by the non-rational one (CHANCE_3). One power fails, the
conclusion of argument 2 with the one-power condition dropped fails, and DNP′
fails, while the conclusion of argument 3 holds (`g` has will). So HAS_WILL_1
at the capacity level does not exclude chancy giving; one power does (law 6).
Admissible on a composite necessary being, or Pruss's "non-unitary cause". -/
def IntellectualChancer : Prop :=
  WillFollowsIntellectReading onlyG onlyG ∧
  WillIsRationalPower twoPowerChancer onlyG ∧
  GivingExercisesOwnPower theistG twoPowerChancer ∧
  RationalPowerIsWill twoPowerChancer onlyG ∧
  ¬ OnePower twoPowerChancer .g ∧
  ¬ (∀ v x, GivesTo theistG v .g x →
      ∃ p, twoPowerChancer.PowerOf .g p ∧ twoPowerChancer.Rational p ∧
        twoPowerChancer.Exercises v .g x p) ∧
  PropensityChanceAt theistG twoPowerChancer false .g ∧ onlyG .g ∧
  ¬ SameSetupVariationIsRational theistG twoPowerChancer false ∧
  InvariantSetupTwoWayGiversWill theistG twoPowerChancer onlyG false

/-- **Omission models.**

1. Argument 2 without will following intellect (`theistG`, `simpleChancy`,
   intellect for `g`, will for nobody): the other premises hold; the conclusion
   fails. Intellect without will (rival `2537adb1`), here with non-rational
   procession.
2. Argument 2 without will as a rational power (`theistG`, `simpleChancy`,
   intellect and will for `g`): the conclusion fails. HasWill and `Rational`
   are independent primitives: an encoding of having will that is not having a
   rational power.
3. Argument 2 without giving as exercise (`theistG`, `idleRational`, intellect
   and will for `g`): `g` gives `c` being and exercises no power; the conclusion
   fails. Encoding artifact: `Exercises` emptied.
4. Argument 3 without giving as exercise (`theistG`, `powerless`, will for
   nobody): DNP′ and the rational-power bridge hold vacuously; `g` is an
   invariant two-way giver without will.
5. Argument 3 without the rational-power bridge (`theistG`, `simpleRational`,
   will for nobody): the conclusion fails.
6. Argument 4 without the holder's invariant set-up (`theistG`, `varyingState`,
   will for nobody): withholding, P5 and argument 3's conclusion (vacuously at
   `g`) hold; `g`'s state varies; the conclusion fails. VG holds and `g` has
   CHANCE_2. Admissible on a necessary holder with world-varying intrinsic
   states (not simple).
7. Argument 4 without withholding (`inertG`, `simpleChancy`, will for nobody):
   P5, the holder's invariant set-up and argument 3's conclusion hold
   (vacuously: nothing gives); the conclusion fails.
8. Argument 4 without P5 (`inertG`, `simpleChancy`, nothing concrete, will for
   nobody): withholding holds vacuously; the conclusion fails.
9. Argument 1 without VG: the theist and chance-rival models (VG fails in
   both, and `g` is an invariant two-way giver in both). -/
def Omissions : Prop :=
  (GivingExercisesOwnPower theistG simpleChancy ∧ WillIsRationalPower simpleChancy nobody ∧
    ¬ WillFollowsIntellectReading onlyG nobody ∧
    ¬ OnePowerIntellectualGivingWilled theistG simpleChancy onlyG) ∧
  (WillFollowsIntellectReading onlyG onlyG ∧ GivingExercisesOwnPower theistG simpleChancy ∧
    ¬ WillIsRationalPower simpleChancy onlyG ∧
    ¬ OnePowerIntellectualGivingWilled theistG simpleChancy onlyG) ∧
  (WillFollowsIntellectReading onlyG onlyG ∧ WillIsRationalPower idleRational onlyG ∧
    ¬ GivingExercisesOwnPower theistG idleRational ∧
    ¬ OnePowerIntellectualGivingWilled theistG idleRational onlyG) ∧
  (SameSetupVariationIsRational theistG powerless false ∧ RationalPowerIsWill powerless nobody ∧
    ¬ GivingExercisesOwnPower theistG powerless ∧
    ¬ InvariantSetupTwoWayGiversWill theistG powerless nobody false) ∧
  (SameSetupVariationIsRational theistG simpleRational false ∧
    GivingExercisesOwnPower theistG simpleRational ∧ ¬ RationalPowerIsWill simpleRational nobody ∧
    ¬ InvariantSetupTwoWayGiversWill theistG simpleRational nobody false) ∧
  (ActualAbsenceByWithholding theistG gPower allC false ∧ SomeContingentConcreteAt theistG allC false ∧
    InvariantSetupTwoWayGiversWill theistG varyingState nobody false ∧
    ¬ ActualAbsenceHoldersSetupInvariant theistG varyingState gPower allC false ∧
    ¬ ActualAbsenceHolderHasWill theistG gPower allC nobody false ∧
    VariationNeedsVaryingSetup theistG varyingState false ∧
    SetupVariationAt theistG varyingState false .g) ∧
  (SomeContingentConcreteAt inertG allC false ∧
    ActualAbsenceHoldersSetupInvariant inertG simpleChancy gPower allC false ∧
    InvariantSetupTwoWayGiversWill inertG simpleChancy nobody false ∧
    ¬ ActualAbsenceByWithholding inertG gPower allC false ∧
    ¬ ActualAbsenceHolderHasWill inertG gPower allC nobody false) ∧
  (ActualAbsenceByWithholding inertG gPower nobody false ∧
    ActualAbsenceHoldersSetupInvariant inertG simpleChancy gPower nobody false ∧
    InvariantSetupTwoWayGiversWill inertG simpleChancy nobody false ∧
    ¬ SomeContingentConcreteAt inertG nobody false ∧
    ¬ ActualAbsenceHolderHasWill inertG gPower nobody nobody false) ∧
  (¬ VariationNeedsVaryingSetup theistG simpleRational false ∧
    ¬ NoTwoWayGiverWithInvariantSetup theistG simpleRational false ∧
    ¬ VariationNeedsVaryingSetup theistG simpleChancy false ∧
    ¬ NoTwoWayGiverWithInvariantSetup theistG simpleChancy false)

/-- **VG and the chance senses, nonvacuity.**

1. VG with its conclusion, trivially (`necessitarianG`: `g` gives `c` being in
   both worlds, so no giving differs).
2. VG with varying giving (`theistG`, `varyingState`): `g`'s giving and state
   vary together (CHANCE_2), and no being is an invariant two-way giver.
3. CHANCE_1 (`theistG`, `concurrence`): `g`'s giving varies with a concurring
   condition `d`. -/
def SenseModels : Prop :=
  (VariationNeedsVaryingSetup necessitarianG simpleChancy false ∧
    NoTwoWayGiverWithInvariantSetup necessitarianG simpleChancy false) ∧
  (VariationNeedsVaryingSetup theistG varyingState false ∧
    NoTwoWayGiverWithInvariantSetup theistG varyingState false ∧
    TwoWayGiverAt theistG false .g) ∧
  IncidentalVariationAt theistG concurrence false .g

/-- The certificate: laws and models. -/
def Controls : Prop :=
  Laws ∧ TheistNonvacuity ∧ ChanceRival ∧ IntellectualChancer ∧ Omissions ∧ SenseModels

end Model

end TruthCore.Causality.WillVersusChance
