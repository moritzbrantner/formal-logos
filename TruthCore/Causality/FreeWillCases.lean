module

public import TruthCore.Causality.WillVersusChance
public import TruthCore.Causality.PracticalSpecification

/-!
# Free-will cases as tests of the will step (lane 5, 2026-11-28)

Analyst formulations, attribution deferred (logic first). Three classic cases
are used as tests of the principles people bring to the will step of
STMT-GOD-HAS-WILL (`66aecdd7`): the rollback and luck objections to an
undetermined choice, Frankfurt's counterfactual intervener, and the consequence
argument. The target is `55892476` (DNP_inv): at a source with an invariant
set-up, a power exercised in a withheld giving is rational. The note
`docs/notes/will-versus-chance.md` (§§5–10) left the luck objection open and
recorded as gap 1 that DNP_inv lacks warrant of its own: with excluded middle
it is exactly the denial of CHANCE_3 at invariant sources (law 11 there).

**Question.** Does a reasons explanation of an undetermined choice add a typed
mark that CHANCE_3 lacks? That is the libertarian answer to rollback and luck.
Agent-causal accounts give it non-contrastively, and reasons-responsive
event-causal accounts give it by responsiveness. Three senses are kept apart
(REASONS_EXPLANATION):

* RX_1, `ContrastiveReasonsAt`: an apprehended standard that requires the
  effect is present at the giving world and absent at the withholding world.
* RX_2, `GovernedTwoWayAt`: a two-way giving under the same set-up whose actual
  giving is governed by an apprehended standard that requires it. This is
  non-contrastive: it explains the giving and not the contrast with the
  withholding.
* RX_3, `ReasonsResponsiveAt`: across accessible worlds, giving covaries with
  the apprehension of a standard requiring it.

**Reuse.** Apprehension and governance are the existing primitives of
`PracticalSpecification.Plan` (`ApprehendsAsGood`, `SpecifiesGiving`,
`Governing`). Set-up, powers and the CHANCE and WILL senses come from
`WillVersusChance`. The contrastive law below is the agency-frame counterpart
of `GoodFavouring` law 1 and of the #742 core on the cell carrier. The Frankfurt
sense test WILL_3 without WILL_2 reuses the fixed-output control of
`ThroughWill`.

**Findings (all premise-free, in `Laws` and the models).**

1. *Rollback.* If the apprehension of standards is fixed by the set-up
   (`ApprehensionFixedBySetup`), an invariant source has neither RX_1 nor RX_3,
   whatever its power. Rollback excludes contrastive and responsiveness
   explanations for willed and chancy givers alike.
2. *Luck.* Leeway control (CONTROL_2) is present luck (LUCK_1). The theist model
   has LUCK_1 together with guidance control (CONTROL_1), so it lacks LUCK_2. It
   escapes LUCK_2 only because its operative governance (`SpecifiesGiving`)
   differs between two worlds with the same set-up. If governance is fixed by
   the set-up and governance of an output is a giving of it, LUCK_1 entails
   LUCK_2 and RX_2 is impossible (law 11). The luck objection is therefore
   relocated, not settled: it turns on whether operative governance can differ
   without a set-up difference, which is the agent-causation dispute. The
   governed-chance model escapes LUCK_2 in the same way.
3. *The reasons flip.* RX_2 does not mention `Rational`. Reclassifying every
   power as non-rational keeps RX_2 and yields CHANCE_3. RX_2 therefore excludes
   CHANCE_3 only through an added bridge, and two are available. Under
   `GovernedGivingIsRational` it gives willed two-way giving. That bridge is
   near-definitional only when apprehension is intellectual: governance by a
   sensory apprehension of a good, through a non-rational sensitive appetite,
   falsifies it. On its near-definitional reading the two exits share
   intellect. That relocates
   DNP_inv: for some plan, the bridge together with "every withheld giving at an
   invariant source is governed" holds exactly when DNP_inv holds. The witness
   plan does not realise the meaning of governance, so the route itself is
   registered (`governedRouteGivesInvariantRationality`) as a substantive
   composition whose discriminating premise is the governance premise. It uses
   the bridge restricted to invariant beings at `w`
   (`InvariantGovernedGivingIsRational`), the weakest version that suffices. Under
   `ApprehensionNeedsIntellect` it gives intellect at the source, and that is the
   existing intellect route (the will-versus-chance chance core, law 13).
4. *Human versus invariant source.* In the three-world human model the same
   agent has RX_2 on a rollback pair, and has RX_3 and RX_1 on a pair whose
   set-ups differ. The responsiveness and contrastive evidence for human
   guidance comes from pairs of worlds whose set-ups differ, and an invariant
   source has no such pair.
5. *Frankfurt.* A guided agent with fixed output (the structural core of a
   Frankfurt case; the intervener is not modelled as acting) has guidance
   control (CONTROL_1) without leeway control (CONTROL_2). `ThroughWill`'s control gives WILL_3 without WILL_2.
6. *β versus K.* Settledness on every option is K-closed. The "no choice"
   operator obeys β when every option has exactly one outcome world, and fails β
   in the McKay–Johnson coin model, where one option has two outcomes.

Every model is a finite structural surrogate on #1897's frames. It witnesses
only its formal interpretation, never metaphysical possibility.
-/

@[expose] public section

namespace TruthCore.Causality.FreeWillCases

open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Causality.WillVersusChance (AgencyFrame SetupSameIn SetupInvariantAt GivesBy OnePower
  PropensityChanceAt WilledTwoWayAt InvariantSetupVariationIsRational WillIsRationalPower)
open TruthCore.Causality.PracticalSpecification (Plan Governing Clause)
open TruthCore.Modal.PrussPowerPremises (GivesTo)
open TruthCore.Latin.Aquinas.SummaTheologiae (WillFollowsIntellectReading)

variable {W B T R S P E K : Type}

/-! ## Bridges, used only inside the laws -/

/-- OPEN bridge (inside the laws only): the set-up fixes which standards a being
apprehends as good. If the set-up of `y` is the same at `u` and `v`, then `y`
apprehends the same standards at `u` and at `v`. On this reading apprehension
is an intrinsic state of the apprehender. Scope: antecedent apprehension of
goods that could favour a giving. It does not cover any apprehension that
includes or follows a decree, such as the knowledge of vision or approbation,
which can differ between worlds without a difference in the set-up. -/
def ApprehensionFixedBySetup (A : AgencyFrame W B S P) (M : Plan W B R E K) : Prop :=
  ∀ y u v k, SetupSameIn A y u v → (M.ApprehendsAsGood u y k ↔ M.ApprehendsAsGood v y k)

/-- OPEN bridge (premise of the governed route): an owned power exercised in a
governed giving is rational. It is near-definitional under DEF `b8061228` (a
rational power is an inclination that follows intellectual apprehension of the
good) only when `ApprehendsAsGood` is intellectual apprehension. On a sensory
reading it is substantive, and a non-rational sensitive appetite governed by a
sensory apprehension of a good falsifies it. -/
def GovernedGivingIsRational (F : CausalityFrame W B T R) (A : AgencyFrame W B S P)
    (M : Plan W B R E K) : Prop :=
  ∀ w y x k p, A.PowerOf y p → Governing M w y x k → GivesBy F A w y x p → A.Rational p

/-- OPEN (premise of the governed route; WEAK version of
`GovernedGivingIsRational`): at `w`, an owned power exercised in a governed
giving by a being with an invariant set-up at `w` is rational. It is the weakest
version the route uses. Reading of `ApprehendsAsGood`: neutral, as in DEF
`a84afabf` (intellectual or sensory). On the intellectual reading it is
near-definitional. On the neutral reading it is substantive, and its denial at an
invariant source is the governed-chance rival (an indeterministic sensitive
appetite governed by a sensory apprehension). The varying-set-up sensitive
appetites that falsify the universal version are outside its scope. -/
def InvariantGovernedGivingIsRational (F : CausalityFrame W B T R) (A : AgencyFrame W B S P)
    (M : Plan W B R E K) (w : W) : Prop :=
  ∀ y x k p, SetupInvariantAt F A w y → A.PowerOf y p → Governing M w y x k →
    GivesBy F A w y x p → A.Rational p

/-- OPEN bridge (inside the laws only): whatever apprehends a standard as good
has intellect (HAS_INTELLECT_1). -/
def ApprehensionNeedsIntellect (M : Plan W B R E K) (HasIntellect : B → Prop) : Prop :=
  ∀ v y k, M.ApprehendsAsGood v y k → HasIntellect y

/-- OPEN (the libertarian thesis applied to the source; premise of the governed
route):
every giving at `w`, by a being with an invariant set-up, that is withheld at an
accessible world where the being exists, is governed by an apprehended standard
requiring that effect. -/
def InvariantWithheldGivingGoverned (F : CausalityFrame W B T R) (A : AgencyFrame W B S P)
    (M : Plan W B R E K) (w : W) : Prop :=
  ∀ y p x v, SetupInvariantAt F A w y → F.history.ontic.ExistsAt w y →
    F.history.ontic.frame.access w v → F.history.ontic.ExistsAt v y → A.PowerOf y p →
    GivesBy F A w y x p → ¬ GivesTo F v y x →
    ∃ k, Governing M w y x k ∧ M.Requirement k (.output x)

/-- OPEN commitment of the luck objector (inside the laws only): operative
governance is fixed by the set-up. If `y`'s set-up is the same at `u` and `v`,
then a standard governs `y`'s giving of `x` at `u` exactly when it does at `v`.
The agent-causal answer to luck denies it. -/
def GovernanceFixedBySetup (A : AgencyFrame W B S P) (M : Plan W B R E K) : Prop :=
  ∀ y u v x k, SetupSameIn A y u v → (Governing M u y x k ↔ Governing M v y x k)

/-- OPEN (inside the laws only): governance of an output is a giving of it.
`Governing` is successful giving, as its own documentation says. -/
def GovernedOutputIsGiven (F : CausalityFrame W B T R) (M : Plan W B R E K) : Prop :=
  ∀ v y x k, Governing M v y x k → M.Requirement k (.output x) → GivesTo F v y x

/-! ## REASONS_EXPLANATION: three senses -/

/-- RX_1, CONTRASTIVE REASONS EXPLANATION: `y` gives some `x` being at `w` and
not at an accessible world `v` where it exists, and some standard requiring
`x`'s being is apprehended as good by `y` at `w` and not at `v`. The difference
in apprehension accounts for "this rather than that". Example: a person helps
after learning of the need and does not help where they never learned of it.
Non-example: the same apprehension at both worlds. -/
def ContrastiveReasonsAt (F : CausalityFrame W B T R) (M : Plan W B R E K) (w : W) (y : B) :
    Prop :=
  ∃ x v k, F.history.ontic.frame.access w v ∧ F.history.ontic.ExistsAt w y ∧
    F.history.ontic.ExistsAt v y ∧ GivesTo F w y x ∧ ¬ GivesTo F v y x ∧
    M.Requirement k (.output x) ∧ M.ApprehendsAsGood w y k ∧ ¬ M.ApprehendsAsGood v y k

/-- RX_2, NON-CONTRASTIVE (GOVERNED) TWO-WAY GIVING: `y` gives `x` being at `w`
by its power `p` and withholds it at an accessible world where it exists with
the same set-up (the rollback profile), and the actual giving at `w` is
governed (`Governing`) by an apprehended standard that requires `x`'s being.
It explains why the giving happened (for that reason) and not why the giving
happened rather than the withholding. Example: on agent-causal accounts, a choice
made for a reason the agent also had in the rollback where it chose otherwise.
It does not mention `Rational`. -/
def GovernedTwoWayAt (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (M : Plan W B R E K)
    (w : W) (y : B) : Prop :=
  F.history.ontic.ExistsAt w y ∧ ∃ p x v k, A.PowerOf y p ∧ F.history.ontic.frame.access w v ∧
    F.history.ontic.ExistsAt v y ∧ SetupSameIn A y w v ∧ GivesBy F A w y x p ∧
    ¬ GivesTo F v y x ∧ Governing M w y x k ∧ M.Requirement k (.output x)

/-- RX_3, REASONS-RESPONSIVENESS (a cross-world covariation pattern): at two
worlds `u` and `v` accessible from `w` where `y` exists, a standard requiring
`x` is apprehended at `u` and not at `v`, and `y` gives `x` being at `u` and not
at `v`. Example: an agent who acts when given a reason and refrains when it is
absent (Fischer–Ravizza's mechanism-responsiveness, read on worlds; navigation,
no claim). It is evidence that giving is guided. It does not certify that
guidance. Only accessible worlds are typed: counterpossible responsiveness
("had the goods been otherwise") is outside the frame. -/
def ReasonsResponsiveAt (F : CausalityFrame W B T R) (M : Plan W B R E K) (w : W) (y : B) :
    Prop :=
  ∃ x u v k, F.history.ontic.frame.access w u ∧ F.history.ontic.frame.access w v ∧
    F.history.ontic.ExistsAt u y ∧ F.history.ontic.ExistsAt v y ∧ M.Requirement k (.output x) ∧
    M.ApprehendsAsGood u y k ∧ ¬ M.ApprehendsAsGood v y k ∧ GivesTo F u y x ∧ ¬ GivesTo F v y x

/-! ## AGENT_CONTROL and LUCK -/

/-- CONTROL_1, GUIDANCE (SOURCE) CONTROL: the actual giving of `x` at `w`
exercises an owned power of `y` and is governed by an apprehended standard that
requires `x`'s being. It is a property of the actual sequence only. Example:
the agent of a Frankfurt case. Non-example: a coin landing heads. -/
def GuidanceControlAt (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (M : Plan W B R E K)
    (w : W) (y x : B) : Prop :=
  ∃ p k, A.PowerOf y p ∧ GivesBy F A w y x p ∧ Governing M w y x k ∧ M.Requirement k (.output x)

/-- CONTROL_2, LEEWAY (REGULATIVE) CONTROL: `y` gives `x` at `w` by an owned power,
and at an accessible world where it exists with the same set-up it does not give
`x`. This is the common two-way profile of WILL_2 and CHANCE_3, without the
`Rational` classification. Example: an undetermined choice. Non-example: the
agent of a Frankfurt case, whose output is fixed. -/
def LeewayControlAt (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W) (y x : B) :
    Prop :=
  ∃ p v, A.PowerOf y p ∧ GivesBy F A w y x p ∧ F.history.ontic.frame.access w v ∧
    F.history.ontic.ExistsAt v y ∧ SetupSameIn A y w v ∧ ¬ GivesTo F v y x

/-- LUCK_1, PRESENT LUCK: `y` gives `x` at `w`, and at an accessible world where it
exists with the same set-up it does not. Nothing in the set-up accounts for the
difference (Mele's "present luck"; navigation, no claim). Example: a fair coin
landing heads. -/
def PresentLuckAt (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W) (y x : B) :
    Prop :=
  GivesTo F w y x ∧ ∃ v, F.history.ontic.frame.access w v ∧ F.history.ontic.ExistsAt v y ∧
    SetupSameIn A y w v ∧ ¬ GivesTo F v y x

/-- LUCK_2, UNGUIDED OUTCOME: `y` gives `x` at `w` and that giving lacks guidance
control (CONTROL_1). This is what "mere luck" must mean if the luck objection is
to conclude that an undetermined choice is no better than chance. -/
def UnguidedOutcomeAt (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (M : Plan W B R E K)
    (w : W) (y x : B) : Prop :=
  GivesTo F w y x ∧ ¬ GuidanceControlAt F A M w y x

/-! ## NO_CHOICE_ABOUT: the consequence argument's operator and settledness

`out o u`: world `u` is an outcome that the agent's option `o` leaves open. -/

/-- NO_CHOICE_ABOUT_1 (the consequence argument's N, read through options): `p`
holds at `w`, and no option the agent has, with some outcome, ensures `¬ p` (has
only `¬ p` outcomes). -/
def NoChoiceAbout {O : Type} (out : O → W → Prop) (w : W) (p : W → Prop) : Prop :=
  p w ∧ ¬ ∃ o, (∃ u, out o u) ∧ ∀ u, out o u → ¬ p u

/-- NO_CHOICE_ABOUT_2 (settledness): `p` holds at every outcome of every option.
It is a box over the outcome worlds. -/
def SettledWhateverChosen {O : Type} (out : O → W → Prop) (p : W → Prop) : Prop :=
  ∀ o u, out o u → p u

/-- Rule β for NO_CHOICE_ABOUT_1 at `w`. -/
def TransferBeta {O : Type} (out : O → W → Prop) (w : W) : Prop :=
  ∀ p q : W → Prop, NoChoiceAbout out w p → NoChoiceAbout out w (fun u => p u → q u) →
    NoChoiceAbout out w q

/-- K-closure of NO_CHOICE_ABOUT_2. -/
def SettledClosure {O : Type} (out : O → W → Prop) : Prop :=
  ∀ p q : W → Prop, SettledWhateverChosen out p →
    SettledWhateverChosen out (fun u => p u → q u) → SettledWhateverChosen out q

/-- Every option has exactly one outcome world: no chance intervenes between the
agent's option and its outcome. -/
def OptionsDeterminate {O : Type} (out : O → W → Prop) : Prop :=
  (∀ o, ∃ u, out o u) ∧ ∀ o u u', out o u → out o u' → u = u'

/-! ## Laws -/

/-- General laws.

1. **Leeway is present luck.** CONTROL_2 implies LUCK_1.
2. **Rollback excludes contrastive reasons.** With apprehension fixed by the
   set-up, a being with an invariant set-up at `w` has no RX_1 at `w`, whatever
   its power.
3. **Responsiveness lives on varying set-ups.** With apprehension fixed by the
   set-up, every RX_3 witness has two accessible worlds where the set-up differs.
   A being with an invariant set-up has no RX_3.
4. **Plural apprehension.** With apprehension fixed by the set-up, in RX_2 the
   standard requiring the effect is apprehended at the withholding world too.
5. **The reasons flip.** RX_2 survives reclassifying every power as
   non-rational, and then the giver is CHANCE_3.
6. **Governance as rationality.** With `GovernedGivingIsRational`, RX_2 gives
   WILL_2 (`WilledTwoWayAt`), and with one power it excludes CHANCE_3.
7. **Apprehension as intellect.** With `ApprehensionNeedsIntellect`, one power,
   will following intellect and will as a rational power, RX_2 gives intellect
   and excludes CHANCE_3. This is the will-versus-chance chance core (law 13).
8. **Relocation.** For a nonempty standard type, some plan satisfies
   `InvariantGovernedGivingIsRational` and `InvariantWithheldGivingGoverned`
   exactly when DNP_inv holds.
9. **K.** Settledness is K-closed for every option structure.
10. **β under determinate options.** If every option has exactly one outcome
    world, rule β holds for NO_CHOICE_ABOUT_1.
11. **Luck under fixed governance.** If operative governance is fixed by the
    set-up and governance of an output is a giving of it, LUCK_1 entails LUCK_2
    and no being has RX_2.

Reuse: law 2 is the agency-frame counterpart of `GoodFavouring` law 1 and the
#742 core; law 5 extends the #1941 flip (will-versus-chance law 5) to
governance; law 7 applies will-versus-chance law 13. -/
def Laws : Prop :=
  (∀ (W B T R S P : Type) (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W) (y x : B),
    LeewayControlAt F A w y x → PresentLuckAt F A w y x) ∧
  (∀ (W B T R S P E K : Type) (F : CausalityFrame W B T R) (A : AgencyFrame W B S P)
      (M : Plan W B R E K) (w : W) (y : B),
    ApprehensionFixedBySetup A M → SetupInvariantAt F A w y → ¬ ContrastiveReasonsAt F M w y) ∧
  (∀ (W B T R S P E K : Type) (F : CausalityFrame W B T R) (A : AgencyFrame W B S P)
      (M : Plan W B R E K) (w : W) (y : B),
    ApprehensionFixedBySetup A M →
    (ReasonsResponsiveAt F M w y → ∃ u v, F.history.ontic.frame.access w u ∧
      F.history.ontic.frame.access w v ∧ F.history.ontic.ExistsAt u y ∧
      F.history.ontic.ExistsAt v y ∧ ¬ SetupSameIn A y u v) ∧
    (SetupInvariantAt F A w y → ¬ ReasonsResponsiveAt F M w y)) ∧
  (∀ (W B T R S P E K : Type) (F : CausalityFrame W B T R) (A : AgencyFrame W B S P)
      (M : Plan W B R E K) (w : W) (y : B),
    ApprehensionFixedBySetup A M → GovernedTwoWayAt F A M w y →
    ∃ x v k, F.history.ontic.frame.access w v ∧ GivesTo F w y x ∧ ¬ GivesTo F v y x ∧
      M.Requirement k (.output x) ∧ M.ApprehendsAsGood w y k ∧ M.ApprehendsAsGood v y k) ∧
  (∀ (W B T R S P E K : Type) (F : CausalityFrame W B T R) (A : AgencyFrame W B S P)
      (M : Plan W B R E K) (w : W) (y : B),
    GovernedTwoWayAt F A M w y →
    GovernedTwoWayAt F (A.reclassify fun _ => False) M w y ∧
      PropensityChanceAt F (A.reclassify fun _ => False) w y) ∧
  (∀ (W B T R S P E K : Type) (F : CausalityFrame W B T R) (A : AgencyFrame W B S P)
      (M : Plan W B R E K) (w : W) (y : B),
    GovernedGivingIsRational F A M → GovernedTwoWayAt F A M w y →
    WilledTwoWayAt F A w y ∧ (OnePower A y → ¬ PropensityChanceAt F A w y)) ∧
  (∀ (W B T R S P E K : Type) (F : CausalityFrame W B T R) (A : AgencyFrame W B S P)
      (M : Plan W B R E K) (HasIntellect HasWill : B → Prop) (w : W) (y : B),
    ApprehensionNeedsIntellect M HasIntellect → GovernedTwoWayAt F A M w y → OnePower A y →
    WillFollowsIntellectReading HasIntellect HasWill → WillIsRationalPower A HasWill →
    HasIntellect y ∧ ¬ PropensityChanceAt F A w y) ∧
  (∀ (W B T R S P E K : Type) (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W),
    Nonempty K →
    ((∃ M : Plan W B R E K, InvariantGovernedGivingIsRational F A M w ∧
        InvariantWithheldGivingGoverned F A M w) ↔
      InvariantSetupVariationIsRational F A w)) ∧
  (∀ (W O : Type) (out : O → W → Prop), SettledClosure out) ∧
  (∀ (W O : Type) (out : O → W → Prop) (w : W), OptionsDeterminate out → TransferBeta out w) ∧
  (∀ (W B T R S P E K : Type) (F : CausalityFrame W B T R) (A : AgencyFrame W B S P)
      (M : Plan W B R E K) (w : W) (y : B),
    GovernanceFixedBySetup A M → GovernedOutputIsGiven F M →
    (∀ x, PresentLuckAt F A w y x → UnguidedOutcomeAt F A M w y x) ∧ ¬ GovernedTwoWayAt F A M w y)

/-! ## Models -/

namespace Model

open TruthCore.Modal.PrussPowerPremises.Model (Bg V3 theistG gFrame uni gcAlways givesCAlways)
open TruthCore.Causality.WillVersusChance.Model (simpleRational simpleChancy threeWorldG
  threeWorldChancy zFlag)

/-- A standard `k : Bool`: `true` requires `c`'s being as an output, and `false`
requires nothing. `g` apprehends both standards at every world. Governance holds
only for the giving of `c` at the actual world `false`, under `true`. -/
def twoStandards : Plan Bool Bg Bool Unit Bool where
  Requirement := fun k cl => k = true ∧ cl = .output .c
  ApprehendsAsGood := fun _ y _ => y = .g
  SpecifiesGiving := fun v y x k => y = .g ∧ x = .c ∧ k = true ∧ v = false
  Realized := fun _ _ _ _ => True

/-- No apprehension and no governance. The bare-chance control. -/
def noPlan : Plan Bool Bg Bool Unit Bool where
  Requirement := fun k cl => k = true ∧ cl = .output .c
  ApprehendsAsGood := fun _ _ _ => False
  SpecifiesGiving := fun _ _ _ _ => False
  Realized := fun _ _ _ _ => True

/-- As `twoStandards`, except that the standard requiring `c` is apprehended only at
`false`. This apprehension is not fixed by the set-up. It is the omission control
for `ApprehensionFixedBySetup`. -/
def driftingPlan : Plan Bool Bg Bool Unit Bool where
  Requirement := fun k cl => k = true ∧ cl = .output .c
  ApprehendsAsGood := fun v y k => y = .g ∧ (k = false ∨ v = false)
  SpecifiesGiving := fun v y x k => y = .g ∧ x = .c ∧ k = true ∧ v = false
  Realized := fun _ _ _ _ => True

/-- The human agent on `threeWorldG` (`g` gives `c` at `a` only). Its intrinsic
state is the same at `a` and `b` and differs at `z`, and its one power is
rational. -/
def humanAgency : TruthCore.Causality.WillVersusChance.AgencyFrame V3 Bg Bool Unit :=
  threeWorldChancy.reclassify fun _ => True

/-- The human agent's plan: the standard requiring `c` is apprehended where the
state flag is off (`a`, `b`) and not at `z`. The giving at `a` is governed by it. -/
def humanPlan : Plan V3 Bg Bool Unit Bool where
  Requirement := fun k cl => k = true ∧ cl = .output .c
  ApprehendsAsGood := fun v y k => y = .g ∧ (k = false ∨ zFlag v = false)
  SpecifiesGiving := fun v y x k => y = .g ∧ x = .c ∧ k = true ∧ v = .a
  Realized := fun _ _ _ _ => True

/-- Anti-tracking: the same frame and set-up, but the standard requiring `c` is
apprehended only at `z`, where `c` is not given. -/
def antiTrackingPlan : Plan V3 Bg Bool Unit Bool where
  Requirement := fun k cl => k = true ∧ cl = .output .c
  ApprehendsAsGood := fun v y k => y = .g ∧ (k = false ∨ zFlag v = true)
  SpecifiesGiving := fun _ _ _ _ => False
  Realized := fun _ _ _ _ => True

/-- The Frankfurt frame: `g` gives `c` being at both worlds (output fixed). `c`
exists at both worlds. -/
def frankfurtFrame : CausalityFrame Bool Bg Unit Bool := gFrame uni gcAlways givesCAlways

/-- The Frankfurt agent: `simpleRational`, with `d` recorded as an external
condition of `g`'s giving at every world, standing in for the counterfactual
intervener. It is idle: `d` exists at neither world, no intervention scenario is
modelled, and the absence of leeway comes from the frame's fixed giving. -/
def frankfurtAgency : TruthCore.Causality.WillVersusChance.AgencyFrame Bool Bg Unit Unit :=
  { simpleRational with ConditionOf := fun _ y z => y = .g ∧ z = .d }

/-- The Frankfurt agent's plan: the standard requiring `c` is apprehended at both
worlds and governs the giving of `c` at both. -/
def frankfurtPlan : Plan Bool Bg Bool Unit Bool where
  Requirement := fun k cl => k = true ∧ cl = .output .c
  ApprehendsAsGood := fun _ y _ => y = .g
  SpecifiesGiving := fun _ y x k => y = .g ∧ x = .c ∧ k = true
  Realized := fun _ _ _ _ => True

/-- The McKay–Johnson coin: before the toss (the actual world `untossed`), the
agent may refrain (`false`, outcome `untossed`) or toss (`true`, outcomes
`heads` or `tails`). -/
inductive Coin
  | untossed
  | heads
  | tails
  deriving DecidableEq

/-- The options' outcomes. -/
def coinOutcome : Bool → Coin → Prop
  | false, u => u = .untossed
  | true, u => u = .heads ∨ u = .tails

/-- **Invariant-source models** on `theistG` (actual world `false`, universal
access; `g` gives `c` at `false` only).

1. *Theist.* With `simpleRational` and `twoStandards`: apprehension is fixed by the
   set-up, the set-up is invariant, RX_2, governance is rational, WILL_2, no RX_1,
   no RX_3, CONTROL_1, CONTROL_2, LUCK_1, and not LUCK_2. Governance is not
   fixed by the set-up (it holds at `false` only), while governance of an
   output is a giving of it: the model escapes law 11 exactly there.
2. *Governed chance.* With `simpleChancy` and the same plan: apprehension is fixed
   by the set-up, LUCK_1, CONTROL_1 and not LUCK_2, RX_2, CHANCE_3, and
   `GovernedGivingIsRational` fails. Intended reading: an indeterministic
   sensitive appetite governed by a sensory apprehension of a good.
3. *Bare chance.* With `simpleChancy` and `noPlan`: no RX_2, CONTROL_2, LUCK_1,
   LUCK_2 and CHANCE_3.
4. *Omission of the bridge.* With `simpleRational` and `driftingPlan`: an
   invariant set-up, apprehension not fixed by the set-up, RX_1 and RX_3. -/
def InvariantSourceModels : Prop :=
  (ApprehensionFixedBySetup simpleRational twoStandards ∧ SetupInvariantAt theistG simpleRational false .g ∧
    GovernedTwoWayAt theistG simpleRational twoStandards false .g ∧
    GovernedGivingIsRational theistG simpleRational twoStandards ∧
    WilledTwoWayAt theistG simpleRational false .g ∧
    ¬ ContrastiveReasonsAt theistG twoStandards false .g ∧
    ¬ ReasonsResponsiveAt theistG twoStandards false .g ∧
    GuidanceControlAt theistG simpleRational twoStandards false .g .c ∧
    LeewayControlAt theistG simpleRational false .g .c ∧
    PresentLuckAt theistG simpleRational false .g .c ∧
    ¬ UnguidedOutcomeAt theistG simpleRational twoStandards false .g .c ∧
    ¬ GovernanceFixedBySetup simpleRational twoStandards ∧
    GovernedOutputIsGiven theistG twoStandards) ∧
  (ApprehensionFixedBySetup simpleChancy twoStandards ∧
    PresentLuckAt theistG simpleChancy false .g .c ∧
    GuidanceControlAt theistG simpleChancy twoStandards false .g .c ∧
    ¬ UnguidedOutcomeAt theistG simpleChancy twoStandards false .g .c ∧
    GovernedTwoWayAt theistG simpleChancy twoStandards false .g ∧
    PropensityChanceAt theistG simpleChancy false .g ∧
    ¬ GovernedGivingIsRational theistG simpleChancy twoStandards) ∧
  (¬ GovernedTwoWayAt theistG simpleChancy noPlan false .g ∧
    LeewayControlAt theistG simpleChancy false .g .c ∧
    PresentLuckAt theistG simpleChancy false .g .c ∧
    UnguidedOutcomeAt theistG simpleChancy noPlan false .g .c ∧
    PropensityChanceAt theistG simpleChancy false .g) ∧
  (SetupInvariantAt theistG simpleRational false .g ∧
    ¬ ApprehensionFixedBySetup simpleRational driftingPlan ∧
    ContrastiveReasonsAt theistG driftingPlan false .g ∧
    ReasonsResponsiveAt theistG driftingPlan false .g)

/-- **The human contrast** on `threeWorldG` (actual world `a`; same set-up at `a`
and `b`, a different set-up at `z`).

1. *Human agent* (`humanAgency`, `humanPlan`): apprehension is fixed by the
   set-up; RX_2 on the rollback pair (`a`, `b`); RX_3 and RX_1 on the pair (`a`,
   `z`) whose set-ups differ; no invariant set-up at `a`; the variation between
   `a` and `z` is CHANCE_2-shaped (`SetupVariationAt`).
2. *Anti-tracking* (`humanAgency`, `antiTrackingPlan`): the same frame, set-up and
   giving. Apprehension is fixed by the set-up, but there is no RX_3. -/
def HumanContrast : Prop :=
  (ApprehensionFixedBySetup humanAgency humanPlan ∧
    GovernedTwoWayAt threeWorldG humanAgency humanPlan .a .g ∧
    ReasonsResponsiveAt threeWorldG humanPlan .a .g ∧
    ContrastiveReasonsAt threeWorldG humanPlan .a .g ∧
    ¬ SetupInvariantAt threeWorldG humanAgency .a .g ∧
    TruthCore.Causality.WillVersusChance.SetupVariationAt threeWorldG humanAgency .a .g) ∧
  (ApprehensionFixedBySetup humanAgency antiTrackingPlan ∧
    ¬ ReasonsResponsiveAt threeWorldG antiTrackingPlan .a .g)

/-- **Frankfurt (structural core).** (1) In the guided fixed-output model, `g` has guidance control over
giving `c` (CONTROL_1). It has no leeway control (CONTROL_2), no present luck and
no two-way willed giving (WILL_2), and it is a rational giver (WILL_3). (2) Reuse:
`ThroughWill`'s fixed-output control (`model true false`, `agency (some true)`)
gives rationally at `false` (WILL_3) and is not a willed two-way giver (WILL_2). -/
def FrankfurtCases : Prop :=
  (GuidanceControlAt frankfurtFrame frankfurtAgency frankfurtPlan false .g .c ∧
    ¬ LeewayControlAt frankfurtFrame frankfurtAgency false .g .c ∧
    ¬ PresentLuckAt frankfurtFrame frankfurtAgency false .g .c ∧
    ¬ WilledTwoWayAt frankfurtFrame frankfurtAgency false .g ∧
    TruthCore.Causality.ThroughWill.RationallyGivesAt frankfurtFrame frankfurtAgency false .g .c) ∧
  (TruthCore.Causality.ThroughWill.RationallyGivesAt (TruthCore.Causality.ThroughWill.Control.model true false)
      (TruthCore.Causality.ThroughWill.Control.agency (some true)) false false true ∧
    ¬ WilledTwoWayAt (TruthCore.Causality.ThroughWill.Control.model true false)
      (TruthCore.Causality.ThroughWill.Control.agency (some true)) false false)

/-- **The coin (β fails).** At `untossed`, the agent has no choice (NO_CHOICE_ABOUT_1)
about "not tails" or about "not tails → untossed", but has a choice about
"untossed" (tossing ensures its negation). So rule β fails. The toss option has
two outcomes, so the options are not determinate, and settledness is K-closed
here as everywhere. -/
def CoinCase : Prop :=
  NoChoiceAbout coinOutcome .untossed (fun u => u ≠ .tails) ∧
  NoChoiceAbout coinOutcome .untossed (fun u => u ≠ .tails → u = .untossed) ∧
  ¬ NoChoiceAbout coinOutcome .untossed (fun u => u = .untossed) ∧
  ¬ TransferBeta coinOutcome .untossed ∧
  ¬ OptionsDeterminate coinOutcome ∧
  SettledClosure coinOutcome

/-- **One act, two termini.** A single option whose outcome worlds are both
`false` (where `p` holds) and `true` (where it fails) leaves the agent with no
choice about `p` in sense 1. This is the shape of one invariant act whose
effect differs between worlds when options are individuated by the act. If the
options are individuated by their termini, each option has one outcome world
(determinate options), and the option `true` ensures `¬ p`. Which individuation
is apt is not decided here. -/
def OneActTermini : Prop :=
  NoChoiceAbout (fun (_ : Unit) (_ : Bool) => True) false (fun u => u = false) ∧
  ¬ OptionsDeterminate (fun (_ : Unit) (_ : Bool) => True) ∧
  OptionsDeterminate (fun (b u : Bool) => u = b) ∧
  ¬ NoChoiceAbout (fun (b u : Bool) => u = b) false (fun u => u = false)

/-- Gratuitous giving: `g` apprehends a standard as good and its giving of `c`
at `false` is governed by it, but the standard requires `d`'s being, not `c`'s.
Intended reading: a rational giving under an apprehended good that does not
require that effect, as on the classical position that no standard requires
creation. -/
def gratuitousPlan : Plan Bool Bg Bool Unit Bool where
  Requirement := fun k cl => k = true ∧ cl = .output .d
  ApprehendsAsGood := fun _ y _ => y = .g
  SpecifiesGiving := fun v y x k => y = .g ∧ x = .c ∧ k = true ∧ v = false
  Realized := fun _ _ _ _ => True

/-- **The governed route to DNP_inv.**

1. *Nonvacuity:* the theist model satisfies both premises and DNP_inv.
2. *Omission of the rationality premise:* governed chance keeps the governance
   premise and loses the restricted rationality premise and DNP_inv.
3. *Omission of the governance premise:* bare chance keeps the rationality
   premise (vacuously: nothing is governed) and loses the governance premise and
   DNP_inv.
4. *Strictly stronger than DNP_inv for a fixed plan:* gratuitous rational
   giving satisfies DNP_inv and the rationality premise without the governance
   premise.
5. *Strength order:* on the three-world human frame with the non-rational
   `threeWorldChancy` and `humanPlan` (a governed sensitive appetite whose
   set-up varies), the restricted premise holds at `a` and the universal one
   fails.
6. Governed chance also violates `GovernanceFixedBySetup`. -/
def GovernedRouteModels : Prop :=
  (InvariantGovernedGivingIsRational theistG simpleRational twoStandards false ∧
    InvariantWithheldGivingGoverned theistG simpleRational twoStandards false ∧
    InvariantSetupVariationIsRational theistG simpleRational false) ∧
  (¬ InvariantGovernedGivingIsRational theistG simpleChancy twoStandards false ∧
    InvariantWithheldGivingGoverned theistG simpleChancy twoStandards false ∧
    ¬ InvariantSetupVariationIsRational theistG simpleChancy false) ∧
  (InvariantGovernedGivingIsRational theistG simpleChancy noPlan false ∧
    ¬ InvariantWithheldGivingGoverned theistG simpleChancy noPlan false ∧
    ¬ InvariantSetupVariationIsRational theistG simpleChancy false) ∧
  (InvariantSetupVariationIsRational theistG simpleRational false ∧
    InvariantGovernedGivingIsRational theistG simpleRational gratuitousPlan false ∧
    ¬ InvariantWithheldGivingGoverned theistG simpleRational gratuitousPlan false) ∧
  (InvariantGovernedGivingIsRational threeWorldG threeWorldChancy humanPlan .a ∧
    ¬ GovernedGivingIsRational threeWorldG threeWorldChancy humanPlan) ∧
  ¬ GovernanceFixedBySetup simpleChancy twoStandards

/-- The certificate: laws and models. -/
def Controls : Prop :=
  Laws ∧ InvariantSourceModels ∧ HumanContrast ∧ FrankfurtCases ∧ CoinCase ∧ OneActTermini ∧ GovernedRouteModels

end Model

end TruthCore.Causality.FreeWillCases
