module

public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question2.Article3

/-!
# Vat robustness of the sensible-motion floor (Lane 6, brain in a vat)

Analyst formulations, attribution deferred. The brain-in-a-vat case is used
here as a **robustness diagnostic**. It gives no evidence against the floor
item's *content* (a stimulated brain and a running computer are moved). Against
its perceptual *warrant* it is a specific undercutting challenge
(indiscriminability of the vat case plus a closure principle), whose force is
contested; it is not treated as settled either way. The question is which support of the prima via's observation premise
`SomethingIsMovedReading MovedIn` (statement fbc516c1, "something in this world
is being moved") survives when the perceptual datum is replaced by a datum
about the subject's own thinking.

The floor item's Lean type is only `∃ x r, MovedIn x r`; "evident to the
senses" is its warrant, not part of its content. Two typed supports are given:

* **Perceptual (EVIDENT_1).** The subject perceives some being as acquiring a
  respect; its perceivings of acquisition are veridical; perceived respects
  are bearer-real.
* **First-personal (EVIDENT_2).** The subject's own occurrent thinking acquires
  a respect within the present; occurrent-thought respects are bearer-real.

Both then need transfer premises, which carry the passage from
PRESENT_CHANGE_1 (a present acquisition, read on time-indexed possession) to
MOTION_1 (being moved, `MovedIn`, reduction from potency to act); each support
uses the weakest version of the passage premise it needs:

* `PresentAcquisitionWasAble` — what is acquired within the present in a
  bearer-real respect was earlier able to be had (against the Megarian thesis
  that a thing is able only when it acts);
* `PresentPassageIsBeingMoved` — a present passage from unexercised capacity to
  possession, in a bearer-real respect, is a being moved in that respect
  (denied by the eliminative at-at account of change); its weak versions
  `ThoughtOnsetIsBeingMoved` and `PerceivedPassageIsBeingMoved` are the ones
  the supports use. On per se or extensionalist accounts of perceiving change
  the perceptual datum is a perceived changing, but the potency step is still
  not perceived.

On an internalist reading of perceptual content (the subject perceives
bodies, which a vat lacks) the vat case falsifies only the perceptual
veridicality premise; on the computational reading (the envatted subject
perceives computational objects, and correctly) the perceptual support
survives too (`Control.ComputationalVat`). The Cartesian-demon case, with no
bodies at all, separates the two supports (`Control.DemonThinker`). No premise
of the first-personal support mentions perception.

The supports supply different witnesses for `∃ x r, MovedIn x r`. On the
first-personal support the witness is a thinker moved by an arising thought,
so downstream universal premises (moved by something, no self-motion in the
same respect) must then hold at a thought onset, where the self-motion rival
is strongest (`SomeThinkerMovesItselfAtThoughtOnset`). The passage premise is
therefore split by strength into a thought-onset version and a
perceived-passage version, and each support uses the weaker one it needs. The price of the
replacement is the bearer-reality of occurrent-thought respects and an actual
succession in thought (which McTaggart's later position denies of appearers).

Carriers and primitives (all supplied; none is constrained here):

* `T` times with a supplied strict precedence `Before`, and `Present t`: `t`
  lies within the subject's present (the specious present), so a passage
  between two present times is a present passage, not a finished history.
* `HasAt t x r`: at `t`, `x` actually has (is in act as to) the respect `r`.
  Time-indexed, as `InActAt` in `TruthCore.Causality.ActPriorityThetaEight`.
* `CanBeAt t x r`: at `t`, `x` is able to have `r` (a time-indexed reading of
  ABLE_TO_BE_1 `CanBe`).
* `BearerReal r`: acquiring `r` is a change in its bearer itself, not merely in
  something else (excludes Cambridge change, such as becoming shorter than a
  growing neighbour). Local motion counts: the moving body itself changes.
* `OccurrentThought r`: `r` is a respect of the bearer's occurrent thinking,
  read on its vehicle (that an episode of thinking of a given kind is going
  on), not on wide content fixed by the environment.
* `PerceivesAcquisition b r`: the selected subject perceives `b` as acquiring
  `r` (as a rolling ball is seen to come to a place).
-/

@[expose] public section

namespace TruthCore.Epistemology.VatRobustness

open TruthCore.Latin.Aquinas.SummaTheologiae
  (SomethingIsMovedReading ReducedOnlyByAMoverReading NothingMovesItselfInSameRespectReading)

variable {B R T : Type}

/-- THOUGHT_2: `r` is a respect of a bearer's occurrent thinking, read on its
vehicle. A transparent wrapper of the supplied classifier, so that the sense
has its own declaration and every use of the classifier goes through it. -/
def OccurrentThoughtRespect (OccurrentThought : R → Prop) (r : R) : Prop :=
  OccurrentThought r

/-! ### Names of the supplied primitives

Each wrapper below only names one supplied primitive, so that its definition
record has a declaration of its own (#2254). The premises of this module take
the primitive directly as a parameter, so no statement type reaches these
names; they settle nothing beyond the parameter's type. -/

/-- The present window: `t` lies within the selected subject's present (the
specious present). Primitive; `Before` is its sibling, strict precedence. -/
def WithinPresent (Present : T → Prop) (t : T) : Prop :=
  Present t

/-- Time-indexed possession: at `t`, `x` actually has the respect `r`.
Primitive. -/
def HasRespectAt (HasAt : T → B → R → Prop) (t : T) (x : B) (r : R) : Prop :=
  HasAt t x r

/-- Time-indexed ability: at `t`, `x` is able to have the respect `r`, whether
or not it has it then. Primitive. -/
def AbleToHaveAt (CanBeAt : T → B → R → Prop) (t : T) (x : B) (r : R) : Prop :=
  CanBeAt t x r

/-- Bearer-real respect: acquiring `r` is a change in its bearer itself, not
merely in something else (excludes Cambridge change). Primitive. -/
def BearerRealRespect (BearerReal : R → Prop) (r : R) : Prop :=
  BearerReal r

/-- PRESENT_CHANGE_1: within the present, `x` lacks `r` at an earlier time and
has it at a later one. Not being moved (`MovedIn`), not A-series change, and
not the opaque general `Changes` of CHANGE_2. -/
def PresentAcquisitionIn (Before : T → T → Prop) (Present : T → Prop)
    (HasAt : T → B → R → Prop) (x : B) (r : R) : Prop :=
  ∃ t t', Present t ∧ Present t' ∧ Before t t' ∧ ¬ HasAt t x r ∧ HasAt t' x r

/-- The typed reading of CHANGE_2 on time-indexed possession: within the
present, `x` gains or loses `r` between an earlier and a later time. Stated as
an explicit disjunction so that no excluded middle is used. -/
def PresentVariationIn (Before : T → T → Prop) (Present : T → Prop)
    (HasAt : T → B → R → Prop) (x : B) (r : R) : Prop :=
  ∃ t t', Present t ∧ Present t' ∧ Before t t' ∧
    ((¬ HasAt t x r ∧ HasAt t' x r) ∨ (HasAt t x r ∧ ¬ HasAt t' x r))

/-- EVIDENT_2 datum, OPEN: the selected subject's own occurrent thinking
acquires some respect within the present (a thought arises). -/
def OwnThoughtAcquisition (Before : T → T → Prop) (Present : T → Prop)
    (HasAt : T → B → R → Prop) (OccurrentThought : R → Prop) (subject : B) : Prop :=
  ∃ r, OccurrentThoughtRespect OccurrentThought r ∧ PresentAcquisitionIn Before Present HasAt subject r

/-- Weak sibling of `OwnThoughtAcquisition`, OPEN: the selected subject's own
occurrent thinking varies (gains or loses a respect) within the present. -/
def OwnThoughtVariation (Before : T → T → Prop) (Present : T → Prop)
    (HasAt : T → B → R → Prop) (OccurrentThought : R → Prop) (subject : B) : Prop :=
  ∃ r, OccurrentThoughtRespect OccurrentThought r ∧ PresentVariationIn Before Present HasAt subject r

/-- OPEN: every respect of occurrent thinking is bearer-real: acquiring it is a
change in the thinker itself. -/
def OccurrentThoughtIsBearerReal (OccurrentThought BearerReal : R → Prop) : Prop :=
  ∀ r, OccurrentThoughtRespect OccurrentThought r → BearerReal r

/-- OPEN: within the present, whenever the subject ceases to have an
occurrent-thought respect, it comes to have some occurrent-thought respect
(a stream of thinking does not end in mere cessation within the present). -/
def ThoughtCessationHasOnset (Before : T → T → Prop) (Present : T → Prop)
    (HasAt : T → B → R → Prop) (OccurrentThought : R → Prop) (subject : B) : Prop :=
  ∀ r t t', Present t → Present t' → Before t t' → OccurrentThoughtRespect OccurrentThought r →
    HasAt t subject r → ¬ HasAt t' subject r →
    ∃ r', OccurrentThoughtRespect OccurrentThought r' ∧ ¬ HasAt t subject r' ∧ HasAt t' subject r'

/-- EVIDENT_1 datum, OPEN: the subject perceives some being as acquiring some
respect. -/
def PerceivesSomeAcquisition (PerceivesAcquisition : B → R → Prop) : Prop :=
  ∃ b r, PerceivesAcquisition b r

/-- OPEN, the premise the vat scenario targets: every perceiving of an
acquisition by the subject is veridical: what is perceived as acquiring `r`
acquires `r` within the present. -/
def VeridicalAcquisitionPerception (Before : T → T → Prop) (Present : T → Prop)
    (HasAt : T → B → R → Prop) (PerceivesAcquisition : B → R → Prop) : Prop :=
  ∀ b r, PerceivesAcquisition b r → PresentAcquisitionIn Before Present HasAt b r

/-- OPEN: every respect the subject perceives a being as acquiring is
bearer-real. -/
def PerceivedRespectsAreBearerReal (PerceivesAcquisition : B → R → Prop)
    (BearerReal : R → Prop) : Prop :=
  ∀ b r, PerceivesAcquisition b r → BearerReal r

/-- OPEN transfer premise (anti-Megarian, present scope): what, within the
present, comes to have a bearer-real respect it lacked was able to have it at
the earlier time. -/
def PresentAcquisitionWasAble (Before : T → T → Prop) (Present : T → Prop)
    (HasAt CanBeAt : T → B → R → Prop) (BearerReal : R → Prop) : Prop :=
  ∀ x r t t', Present t → Present t' → Before t t' → BearerReal r →
    ¬ HasAt t x r → HasAt t' x r → CanBeAt t x r

/-- OPEN transfer premise, the bridge PRESENT_CHANGE_1 → MOTION_1: a present
passage, in a bearer-real respect, from unexercised capacity (able, and not
having; the Θ.6 reading of potency) to possession is a being moved (`MovedIn`,
reduction from potency to act) in that respect. -/
def PresentPassageIsBeingMoved (Before : T → T → Prop) (Present : T → Prop)
    (HasAt CanBeAt : T → B → R → Prop) (BearerReal : R → Prop)
    (MovedIn : B → R → Prop) : Prop :=
  ∀ x r t t', Present t → Present t' → Before t t' → BearerReal r →
    CanBeAt t x r → ¬ HasAt t x r → HasAt t' x r → MovedIn x r

/-- OPEN, weak version of `PresentPassageIsBeingMoved` for thought respects:
the present onset, from unexercised capacity, of a bearer-real
occurrent-thought respect is a being moved in that respect. The sense bridge
PRESENT_CHANGE_1 → MOTION_1 at thought onsets only. -/
def ThoughtOnsetIsBeingMoved (Before : T → T → Prop) (Present : T → Prop)
    (HasAt CanBeAt : T → B → R → Prop) (BearerReal OccurrentThought : R → Prop)
    (MovedIn : B → R → Prop) : Prop :=
  ∀ x r t t', Present t → Present t' → Before t t' →
    OccurrentThoughtRespect OccurrentThought r → BearerReal r →
    CanBeAt t x r → ¬ HasAt t x r → HasAt t' x r → MovedIn x r

/-- OPEN, weak version of `PresentPassageIsBeingMoved` for perceived
acquisitions: a present passage, from unexercised capacity to possession, of a
being in a bearer-real respect the subject perceives it as acquiring is a being
moved in that respect. -/
def PerceivedPassageIsBeingMoved (Before : T → T → Prop) (Present : T → Prop)
    (HasAt CanBeAt : T → B → R → Prop) (BearerReal : R → Prop)
    (PerceivesAcquisition : B → R → Prop) (MovedIn : B → R → Prop) : Prop :=
  ∀ x r t t', Present t → Present t' → Before t t' →
    PerceivesAcquisition x r → BearerReal r →
    CanBeAt t x r → ¬ HasAt t x r → HasAt t' x r → MovedIn x r

/-- Rival to `ThoughtOnsetIsBeingMoved` (energeia, not kinesis; analyst
formulation, unread leads: *De Anima* II.5, 417b2-16, passing from habit to
contemplating is not an alteration or is another kind; *Metaphysics* Θ.6,
1048b18-35, thinking is an activity, not a motion): some present onset, from
unexercised capacity, of a bearer-real occurrent-thought respect is no being
moved. Restricted to thought respects; it says nothing about bodily change.
As typed it rejects the knower example of DEF-MOTION-AS-REDUCTION as an
instance of being moved; the weaker claim that only the regress premises'
warrant fails to extend to thought onsets is a different rival, not typed. -/
def SomeThoughtOnsetWithoutBeingMoved (Before : T → T → Prop) (Present : T → Prop)
    (HasAt CanBeAt : T → B → R → Prop) (BearerReal OccurrentThought : R → Prop)
    (MovedIn : B → R → Prop) : Prop :=
  ∃ x r t t', Present t ∧ Present t' ∧ Before t t' ∧
    OccurrentThoughtRespect OccurrentThought r ∧ BearerReal r ∧
    CanBeAt t x r ∧ ¬ HasAt t x r ∧ HasAt t' x r ∧ ¬ MovedIn x r

/-- Rival at the first-personal witness (self-motion at thought onset; analyst
formulation, unread leads: the knower passes to contemplating "when he wishes",
*De Anima* II.5, 417b24; the self-moving soul, *Phaedrus* 245c, *Laws* X; the
will moving itself, ST I-II q.9 a.3; SCG I.13 on Plato's broad sense of motion):
some being moved in an occurrent-thought respect moves itself in that same
respect. It contradicts the instance at thought respects of
`NothingMovesItselfInSameRespectReading`. -/
def SomeThinkerMovesItselfAtThoughtOnset (OccurrentThought : R → Prop)
    (MovedIn : B → R → Prop) (MovesIn : B → B → R → Prop) : Prop :=
  ∃ x r, OccurrentThoughtRespect OccurrentThought r ∧ MovedIn x r ∧ MovesIn x x r

/-- Rival to `PresentPassageIsBeingMoved` (eliminative at-at account of change,
analyst formulation, attribution deferred; a reductive at-at theorist, for
whom being moved just is such a passage, accepts the premise instead): some present passage from unexercised
capacity to possession in a bearer-real respect is no being moved: change is
only having different states at different times. -/
def SomePresentPassageWithoutBeingMoved (Before : T → T → Prop) (Present : T → Prop)
    (HasAt CanBeAt : T → B → R → Prop) (BearerReal : R → Prop)
    (MovedIn : B → R → Prop) : Prop :=
  ∃ x r t t', Present t ∧ Present t' ∧ Before t t' ∧ BearerReal r ∧
    CanBeAt t x r ∧ ¬ HasAt t x r ∧ HasAt t' x r ∧ ¬ MovedIn x r

/-! ## Re-presentation probe

With possession, capacity, reality and the data parameters left free, each
support bundle is formally recoverable from its conclusion. These statements
record that fact; whether a recovering witness is an intended model of the
recorded meanings is judged in the records and the note. -/

/-- With `HasAt`, `CanBeAt` and `BearerReal` free, some bearer-real present
acquisition plus the two transfer premises is equivalent to the floor
content, given two distinct ordered present times. -/
def TransferPairProbe : Prop :=
  ∀ (B R T : Type) (Before : T → T → Prop) (Present : T → Prop)
    (MovedIn : B → R → Prop),
    (∃ t t', Present t ∧ Present t' ∧ Before t t' ∧ t ≠ t') →
    (SomethingIsMovedReading MovedIn ↔
      ∃ (HasAt CanBeAt : T → B → R → Prop) (BearerReal : R → Prop),
        (∃ x r, BearerReal r ∧ PresentAcquisitionIn Before Present HasAt x r) ∧
        PresentAcquisitionWasAble Before Present HasAt CanBeAt BearerReal ∧
        PresentPassageIsBeingMoved Before Present HasAt CanBeAt BearerReal MovedIn)

/-- Converse probe of the first-personal support: from the floor content, the
first-personal bundle can be satisfied by choosing the thought classifier,
the subject and possession freely (the moved being becomes the subject and its
moved respect a thought respect). -/
def ThoughtRouteProbe : Prop :=
  ∀ (B R T : Type) (Before : T → T → Prop) (Present : T → Prop)
    (MovedIn : B → R → Prop),
    (∃ t t', Present t ∧ Present t' ∧ Before t t' ∧ t ≠ t') →
    SomethingIsMovedReading MovedIn →
      ∃ (HasAt CanBeAt : T → B → R → Prop) (BearerReal OccurrentThought : R → Prop)
        (subject : B),
        OwnThoughtAcquisition Before Present HasAt OccurrentThought subject ∧
        OccurrentThoughtIsBearerReal OccurrentThought BearerReal ∧
        PresentAcquisitionWasAble Before Present HasAt CanBeAt BearerReal ∧
        ThoughtOnsetIsBeingMoved Before Present HasAt CanBeAt BearerReal OccurrentThought MovedIn

/-- Converse probe of the perceptual support: from the floor content, the
perceptual bundle can be satisfied by choosing the perceiving relation and
possession freely (the subject perceives exactly a moved being's acquisition). -/
def PerceptionRouteProbe : Prop :=
  ∀ (B R T : Type) (Before : T → T → Prop) (Present : T → Prop)
    (MovedIn : B → R → Prop),
    (∃ t t', Present t ∧ Present t' ∧ Before t t' ∧ t ≠ t') →
    SomethingIsMovedReading MovedIn →
      ∃ (HasAt CanBeAt : T → B → R → Prop) (BearerReal : R → Prop)
        (PerceivesAcquisition : B → R → Prop),
        PerceivesSomeAcquisition PerceivesAcquisition ∧
        VeridicalAcquisitionPerception Before Present HasAt PerceivesAcquisition ∧
        PerceivedRespectsAreBearerReal PerceivesAcquisition BearerReal ∧
        PresentAcquisitionWasAble Before Present HasAt CanBeAt BearerReal ∧
        PerceivedPassageIsBeingMoved Before Present HasAt CanBeAt BearerReal
          PerceivesAcquisition MovedIn

/-- All three probes. -/
def ReinterpretationProbes : Prop :=
  TransferPairProbe ∧ ThoughtRouteProbe ∧ PerceptionRouteProbe

namespace Control

/-! Finite interpretations. Beings `Bool`: `false` the subject, `true` a body.
Respects `Bool`: `false` an occurrent-thought respect, `true` a place. Times
`Bool` with `Before t t' := t = false ∧ t' = true`; every time is present. -/

/-- Earlier-to-later on `Bool` times. -/
def before (t t' : Bool) : Prop := t = false ∧ t' = true
/-- Every time lies within the present. -/
def present (_ : Bool) : Prop := True
/-- The thought respect. -/
def thought (r : Bool) : Prop := r = false
/-- Every respect is bearer-real. -/
def allReal (_ : Bool) : Prop := True
/-- No respect is bearer-real (the thought respect read as Cambridge). -/
def noneReal (_ : Bool) : Prop := False
/-- The subject has the thought respect at the later time only. -/
def thoughtArises (t x r : Bool) : Prop := t = true ∧ x = false ∧ r = false
/-- The subject has the thought respect at the earlier time only. -/
def thoughtCeases (t x r : Bool) : Prop := t = false ∧ x = false ∧ r = false
/-- The subject has the thought respect at both times. -/
def thoughtStatic (_ x r : Bool) : Prop := x = false ∧ r = false
/-- Able at every time. -/
def ableAll (_ _ _ : Bool) : Prop := True
/-- The subject perceives the body as acquiring the place. -/
def seesBodyArrive (b r : Bool) : Prop := b = true ∧ r = true
/-- Exactly the subject is moved, in the thought respect. -/
def subjectMoved (x r : Bool) : Prop := x = false ∧ r = false
/-- Nothing is moved. -/
def noneMoved (_ _ : Bool) : Prop := False

/-- Both the subject's thought (at `false`) and the body's place (at `true`)
arise at the later time. -/
def bothArise (t x r : Bool) : Prop := t = true ∧ x = r
/-- Exactly the body is moved, in the place. -/
def bodyMoved (x r : Bool) : Prop := x = true ∧ r = true
/-- The subject moves itself in the thought respect, and nothing else moves. -/
def selfMoves (y x r : Bool) : Prop := y = false ∧ x = false ∧ r = false
/-- Socrates (`false`) comes to have only the relational respect `true`
(shorter than a growing neighbour). -/
def becomesShorter (t x r : Bool) : Prop := t = true ∧ x = false ∧ r = true

/-- The bare bridge from typed present variation (the CHANGE_2 reading) to
being moved in some respect, without any bearer-reality restriction. -/
def BareVariationToMotion (HasAt : Bool → Bool → Bool → Prop) (MovedIn : Bool → Bool → Prop) :
    Prop :=
  ∀ x, (∃ r, PresentVariationIn before present HasAt x r) → ∃ r, MovedIn x r

/-- Cartesian-demon interpretation (no bodies are as perceived): the subject
perceives the body arriving at a place, but the body never has the place, so
the veridicality premise fails; the subject's thought arises and, with the
transfer premises, the subject is moved, while the body is not. The floor
content holds without veridical perception. -/
def DemonThinker : Prop :=
  PerceivesSomeAcquisition seesBodyArrive ∧
  ¬ VeridicalAcquisitionPerception before present thoughtArises seesBodyArrive ∧
  OwnThoughtAcquisition before present thoughtArises thought false ∧
  OccurrentThoughtIsBearerReal thought allReal ∧
  PresentAcquisitionWasAble before present thoughtArises ableAll allReal ∧
  ThoughtOnsetIsBeingMoved before present thoughtArises ableAll allReal thought subjectMoved ∧
  SomethingIsMovedReading subjectMoved ∧ (∀ r, ¬ subjectMoved true r)

/-- Computational vat: the subject perceives a computational object (the body)
arriving at a place, and it does; the perceptual support holds and the body is
moved. The subject's thought also arises but is not moved, so the thought-onset
premise fails, its energeia rival holds, and the general passage premise fails
while the perceived-passage version holds. -/
def ComputationalVat : Prop :=
  PerceivesSomeAcquisition seesBodyArrive ∧
  VeridicalAcquisitionPerception before present bothArise seesBodyArrive ∧
  PerceivedRespectsAreBearerReal seesBodyArrive allReal ∧
  PresentAcquisitionWasAble before present bothArise ableAll allReal ∧
  PerceivedPassageIsBeingMoved before present bothArise ableAll allReal seesBodyArrive bodyMoved ∧
  ¬ PresentPassageIsBeingMoved before present bothArise ableAll allReal bodyMoved ∧
  ¬ ThoughtOnsetIsBeingMoved before present bothArise ableAll allReal thought bodyMoved ∧
  SomeThoughtOnsetWithoutBeingMoved before present bothArise ableAll allReal thought bodyMoved ∧
  SomethingIsMovedReading bodyMoved

/-- Thought-only motion: thought and place both arise, only the thought onset
is a being moved; the thought-onset premise holds, the general passage premise
fails. -/
def ThoughtOnlyMotion : Prop :=
  ThoughtOnsetIsBeingMoved before present bothArise ableAll allReal thought subjectMoved ∧
  ¬ PresentPassageIsBeingMoved before present bothArise ableAll allReal subjectMoved

/-- Static mind: perception is non-veridical and the subject's thought does
not vary; the transfer premises and bearer-reality hold, nothing is moved. -/
def StaticMind : Prop :=
  PerceivesSomeAcquisition seesBodyArrive ∧
  ¬ VeridicalAcquisitionPerception before present thoughtStatic seesBodyArrive ∧
  ¬ OwnThoughtAcquisition before present thoughtStatic thought false ∧
  OccurrentThoughtIsBearerReal thought allReal ∧
  PresentAcquisitionWasAble before present thoughtStatic ableAll allReal ∧
  ThoughtOnsetIsBeingMoved before present thoughtStatic ableAll allReal thought noneMoved ∧
  ¬ SomethingIsMovedReading noneMoved

/-- At-at (eliminative) interpretation: the thought arises from capacity,
bearer-reality and earlier ability hold, but nothing is moved, so the
thought-onset and general passage premises fail and their rivals hold. -/
def AtAtPassage : Prop :=
  OwnThoughtAcquisition before present thoughtArises thought false ∧
  OccurrentThoughtIsBearerReal thought allReal ∧
  PresentAcquisitionWasAble before present thoughtArises ableAll allReal ∧
  ¬ ThoughtOnsetIsBeingMoved before present thoughtArises ableAll allReal thought noneMoved ∧
  SomeThoughtOnsetWithoutBeingMoved before present thoughtArises ableAll allReal thought noneMoved ∧
  ¬ PresentPassageIsBeingMoved before present thoughtArises ableAll allReal noneMoved ∧
  SomePresentPassageWithoutBeingMoved before present thoughtArises ableAll allReal noneMoved ∧
  ¬ SomethingIsMovedReading noneMoved

/-- Megarian interpretation: able only when having. The thought arises and is
bearer-real; the thought-onset premise holds vacuously; earlier ability fails
and nothing is moved. -/
def MegarianAbility : Prop :=
  OwnThoughtAcquisition before present thoughtArises thought false ∧
  OccurrentThoughtIsBearerReal thought allReal ∧
  ¬ PresentAcquisitionWasAble before present thoughtArises thoughtArises allReal ∧
  ThoughtOnsetIsBeingMoved before present thoughtArises thoughtArises allReal thought noneMoved ∧
  ¬ SomethingIsMovedReading noneMoved

/-- Cambridge interpretation: the thought arises but its respect is not
bearer-real; both transfer premises hold (vacuously for unreal respects) and
nothing is moved. -/
def CambridgeThought : Prop :=
  OwnThoughtAcquisition before present thoughtArises thought false ∧
  ¬ OccurrentThoughtIsBearerReal thought noneReal ∧
  PresentAcquisitionWasAble before present thoughtArises ableAll noneReal ∧
  ThoughtOnsetIsBeingMoved before present thoughtArises ableAll noneReal thought noneMoved ∧
  ¬ SomethingIsMovedReading noneMoved

/-- Cessation-only interpretation: the subject's thought varies by ceasing
only; no thought arises, so the onset premise fails, and with every other
premise of the first-personal support nothing is moved. It also separates the
variation datum from the acquisition datum. -/
def CessationOnly : Prop :=
  OwnThoughtVariation before present thoughtCeases thought false ∧
  ¬ OwnThoughtAcquisition before present thoughtCeases thought false ∧
  ¬ ThoughtCessationHasOnset before present thoughtCeases thought false ∧
  OccurrentThoughtIsBearerReal thought allReal ∧
  PresentAcquisitionWasAble before present thoughtCeases ableAll allReal ∧
  ThoughtOnsetIsBeingMoved before present thoughtCeases ableAll allReal thought noneMoved ∧
  ¬ SomethingIsMovedReading noneMoved

/-- Self-moving thinker: every premise of the first-personal support holds,
the thinker is moved by something in the thought respect (itself), and it moves
itself in that respect, so no-self-motion in the same respect fails at the
support's witness. -/
def SelfMovingThinker : Prop :=
  OwnThoughtAcquisition before present thoughtArises thought false ∧
  OccurrentThoughtIsBearerReal thought allReal ∧
  PresentAcquisitionWasAble before present thoughtArises ableAll allReal ∧
  ThoughtOnsetIsBeingMoved before present thoughtArises ableAll allReal thought subjectMoved ∧
  ReducedOnlyByAMoverReading subjectMoved selfMoves ∧
  SomeThinkerMovesItselfAtThoughtOnset thought subjectMoved selfMoves ∧
  ¬ NothingMovesItselfInSameRespectReading subjectMoved selfMoves

/-- Cambridge-only change (an otherwise unchanging bearer, as Plato stipulates
of Socrates at *Theaetetus* 155b-c): Socrates comes to be shorter (a respect
that is not bearer-real) and changes in nothing else; he varies, the transfer
premises hold, nothing is moved, and the bare variation-to-motion bridge fails. -/
def CambridgeOnlyChange : Prop :=
  PresentVariationIn before present becomesShorter false true ∧
  PresentAcquisitionWasAble before present becomesShorter ableAll thought ∧
  PresentPassageIsBeingMoved before present becomesShorter ableAll thought noneMoved ∧
  ¬ BareVariationToMotion becomesShorter noneMoved ∧
  ¬ SomethingIsMovedReading noneMoved

/-- All interpretations. Facts about these finite interpretations only. -/
def Certificate : Prop :=
  DemonThinker ∧ ComputationalVat ∧ ThoughtOnlyMotion ∧ StaticMind ∧ AtAtPassage ∧
    MegarianAbility ∧ CambridgeThought ∧ CessationOnly ∧ SelfMovingThinker ∧
    CambridgeOnlyChange

end Control

end TruthCore.Epistemology.VatRobustness
