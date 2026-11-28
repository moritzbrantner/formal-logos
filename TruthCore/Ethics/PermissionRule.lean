module

public import TruthCore.Ethics.TrolleyRowe
public import TruthCore.English.Rowe.BalanceNeutralRefinement
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question2.Article3Evil

/-! The classical permission rule on Rowe's signature (analyst formulation;
attribution deferred). ST I q.2 a.3 ad 1 is recorded in the corpus as three
readings (per evil-bearing subject, collective actual, collective capability);
this module states an event-level analyst rule on Rowe's signature and asks
which further bridges turn it into Rowe's permission constraint.

Reused: Rowe's `Sig`, `BlockingCost`, `PermissionConstraintReading`,
`RefinedPermissionConstraintReading`; `OntologicalGoodnessSense` (WHOLLY_GOOD_3);
the ad 1 readings `GodDrawsGoodFromEveryEvilReading` and
`GodDrawsGoodFromPermittedEvilsCollectivelyReading`.

`ClassicalFrame s` adds to a Rowe signature the stage-2 goodness vocabulary on
the same carrier, a typed link `Subject : Event → Being` from each suffering
event to the being who suffers it, a productive relation `DrawsGood g e y r`
(`g` brings the good of respect `r` in `y` out of event `e`, as the lion's life
is preserved through the ass's death), and `goodOutcome y r`, the Rowe outcome
that consists in `y`'s being good in `r`. Rowe's `WhollyGood` is read as the
bearer predicate (shared carrier). All fields are supplied interpretations.

Senses:
* PERMITS_1 `RowePermits`: the event occurs and the being could prevent it.
  PERMITS_2 `Ad1Permits`: ad 1's allowing a collection of evils to be (the
  `PermitsEvils` parameter of the recorded collective reading). Willing to permit
  (ST I q.19 a.9 ad 3, issue #1456) is a third notion, not formalized here.
* DRAWS_GOOD_1 `ClassicalFrame.DrawsGood`: actual production of a good out of
  the event, an event-level analogue of the recorded ad 1 relation (which is per
  evil-bearing subject or collective). DRAWS_GOOD_2 `DrawsDependentGood`: produced, and preventing the
  event would lose it (Rowe's `Cost`). DRAWS_GOOD_3 `DrawsBlockingGood`:
  dependent and strictly greater (`GreaterGood`), so a Rowe blocking cost.
* OUTWEIGHS_1 `Outweighs` (Rowe's `GreaterGood`); OUTWEIGHS_2
  `OutweighsOrBalances` (greater or balance-neutral, Rowe p.336 n.3).
* FOR_SAKE_1 `ClassicalPermissionRule`: every permitted intense suffering has
  some good drawn from it (no comparison). FOR_SAKE_2 `JustifyingPermissionRule`:
  every permitted intense suffering has a blocking good drawn from it.
-/

@[expose] public section

namespace TruthCore.Ethics.PermissionRule
open TruthCore.English.Rowe TruthCore.Ethics.TrolleyRowe

structure ClassicalFrame (s : Sig) where
  Respect : Type
  InAct : s.Being → Respect → Prop
  GoodIn : s.Being → Respect → Prop
  CausesIn : s.Being → s.Being → Respect → Prop
  WillsGoodFor : s.Being → s.Being → Respect → Prop
  esse : Respect
  Subject : s.Event → s.Being
  DrawsGood : s.Being → s.Event → s.Being → Respect → Prop
  goodOutcome : s.Being → Respect → s.Outcome

/-- PERMITS_1: the event occurs although the being could prevent it. -/
def RowePermits (s : Sig) (b : s.Being) (e : s.Event) : Prop := s.Occurs e ∧ s.CanPrevent b e

/-- PERMITS_2: ad 1's allowing the collection of evils `E` to be, read from the
supplied relation (the parameter of the recorded collective reading). -/
def Ad1Permits {B : Type} (PermitsEvils : B → (B → Prop) → Prop) (g : B) (E : B → Prop) : Prop :=
  PermitsEvils g E

/-- Rowe's constraint restricted to greater-good costs and without the omniscience
antecedent: every intense suffering a wholly good being permits has a cost of
prevention that is a strictly greater good. -/
def GreaterGoodPermissionConstraint (s : Sig) : Prop :=
  ∀ g e, s.WhollyGood g → s.IntenseSuffering e → RowePermits s g e →
    ∃ o, s.Cost g e o ∧ s.GreaterGood o e

/-- OUTWEIGHS_1: Rowe's strictly greater, unreplaceable good. -/
def Outweighs (s : Sig) (o : s.Outcome) (e : s.Event) : Prop := s.GreaterGood o e

/-- OUTWEIGHS_2: greater, or balance-neutral in the supplied sense. -/
def OutweighsOrBalances (s : Sig) (BN : s.Outcome → s.Event → Prop)
    (o : s.Outcome) (e : s.Event) : Prop := s.GreaterGood o e ∨ BN o e

/-- DRAWS_GOOD_2: a produced good that preventing the event would lose. -/
def DrawsDependentGood (s : Sig) (F : ClassicalFrame s) (g : s.Being) (e : s.Event)
    (y : s.Being) (r : F.Respect) : Prop :=
  F.DrawsGood g e y r ∧ s.Cost g e (F.goodOutcome y r)

/-- DRAWS_GOOD_3: a dependent good that strictly outweighs the event. -/
def DrawsBlockingGood (s : Sig) (F : ClassicalFrame s) (g : s.Being) (e : s.Event)
    (y : s.Being) (r : F.Respect) : Prop :=
  DrawsDependentGood s F g e y r ∧ Outweighs s (F.goodOutcome y r) e

/-- FOR_SAKE_1, event-level analyst rule: a wholly good being permits an intense
suffering only if it draws some good from that very event. Stronger than the
recorded per-subject reading of ad 1 (control 7). No comparison of the good with
the suffering, no beneficiary and no dependence is required. -/
def ClassicalPermissionRule (s : Sig) (F : ClassicalFrame s) : Prop :=
  ∀ g e, s.WhollyGood g → s.IntenseSuffering e → RowePermits s g e →
    ∃ y r, F.GoodIn y r ∧ F.DrawsGood g e y r

/-- FOR_SAKE_2: every permitted intense suffering has a blocking good drawn from it. -/
def JustifyingPermissionRule (s : Sig) (F : ClassicalFrame s) : Prop :=
  ∀ g e, s.WhollyGood g → s.IntenseSuffering e → RowePermits s g e →
    ∃ y r, F.GoodIn y r ∧ DrawsBlockingGood s F g e y r

/-- OPEN dependence bridge, at permitted intense sufferings only: every good a
wholly good being draws from an intense suffering it permits is one that
preventing that suffering would lose. For an omnipotent drawer this holds only of
goods that cannot be had without that very event. -/
def DrawnGoodDependence (s : Sig) (F : ClassicalFrame s) : Prop :=
  ∀ g e y r, s.WhollyGood g → s.IntenseSuffering e → RowePermits s g e →
    F.DrawsGood g e y r → s.Cost g e (F.goodOutcome y r)

/-- OPEN outweighing bridge (OUTWEIGHS_1), at permitted intense sufferings only:
every such drawn good is strictly greater than the evil it is drawn from. The
recorded ad 1 readings do not say this; the interpretation of the per-subject
claim adds that the good need not outweigh the evil. -/
def DrawnGoodOutweighs (s : Sig) (F : ClassicalFrame s) : Prop :=
  ∀ g e y r, s.WhollyGood g → s.IntenseSuffering e → RowePermits s g e →
    F.DrawsGood g e y r → Outweighs s (F.goodOutcome y r) e

/-- Weaker outweighing bridge (OUTWEIGHS_2), at permitted intense sufferings only. -/
def DrawnGoodOutweighsOrBalances (s : Sig) (F : ClassicalFrame s)
    (BN : s.Outcome → s.Event → Prop) : Prop :=
  ∀ g e y r, s.WhollyGood g → s.IntenseSuffering e → RowePermits s g e →
    F.DrawsGood g e y r → OutweighsOrBalances s BN (F.goodOutcome y r) e

/-- WHOLLY_GOOD_3 on the frame, with the sufferer link: the two stage-2 goodness
predicates hold of Rowe's `WhollyGood`, and every being who suffers an occurring
event is in act (so is willed some good). -/
def LinkedOntologicalGoodness (s : Sig) (F : ClassicalFrame s) : Prop :=
  OntologicalGoodnessSense s F.Respect F.InAct F.GoodIn F.CausesIn F.WillsGoodFor F.esse ∧
  ∀ e, s.Occurs e → F.InAct (F.Subject e) F.esse

/-- Subjects of intense suffering that every wholly good being permits. -/
def PermittedSufferer (s : Sig) (F : ClassicalFrame s) (x : s.Being) : Prop :=
  ∃ e, F.Subject e = x ∧ s.IntenseSuffering e ∧ ∀ g, s.WhollyGood g → RowePermits s g e

/-- Subject-level production: some event of the subject yields the good. -/
def SubjectDrawsGood (s : Sig) (F : ClassicalFrame s) (g x y : s.Being) (r : F.Respect) : Prop :=
  ∃ e, F.Subject e = x ∧ F.DrawsGood g e y r

/-! ### Finite fire models (controls only) -/

inductive Who | god | fawn | lion
  deriving DecidableEq
inductive Ev | burn | burn2
  deriving DecidableEq
inductive Out | lionFed | nothing
  deriving DecidableEq
inductive Resp | life | strength
  deriving DecidableEq

/-- God alone is omniscient, omnipotent, wholly good and able to prevent; the
supplied events occur and are intense sufferings of the fawn. -/
def fireSig (occurs : Ev → Prop) (cost : Who → Ev → Out → Prop)
    (greater evil : Out → Ev → Prop) : Sig where
  Being := Who
  Event := Ev
  Outcome := Out
  Omniscient b := b = .god
  Omnipotent b := b = .god
  WhollyGood b := b = .god
  Occurs := occurs
  IntenseSuffering := occurs
  CanPrevent b _ := b = .god
  Cost := cost
  GreaterGood := greater
  EqualOrWorseEvil := evil
  RecognizesCost _ _ _ := False

def lionOutcome : Who → Resp → Out
  | .lion, .strength => .lionFed
  | _, _ => .nothing

/-- Goodness vocabulary: everything is in act in life; God wills life to all; the
lion is also good in strength; God causes every perfection of others. The
suffering events belong to the fawn. `draws` is supplied per model. -/
def fireFrame (occurs : Ev → Prop) (cost : Who → Ev → Out → Prop)
    (greater evil : Out → Ev → Prop) (draws : Who → Ev → Who → Resp → Prop) :
    ClassicalFrame (fireSig occurs cost greater evil) where
  Respect := Resp
  InAct _ r := r = .life
  GoodIn x r := r = .life ∨ (x = .lion ∧ r = .strength)
  CausesIn g _ _ := g = .god
  WillsGoodFor g _ r := g = .god ∧ r = .life
  esse := .life
  Subject _ := .fawn
  DrawsGood := draws
  goodOutcome := lionOutcome

/-- God draws the lion's strength (fed) out of the first burn. -/
def lionDraw (g : Who) (e : Ev) (y : Who) (r : Resp) : Prop :=
  g = .god ∧ e = .burn ∧ y = .lion ∧ r = .strength

def burnOnly (e : Ev) : Prop := e = .burn
def lionFedCost (_ : Who) (e : Ev) (o : Out) : Prop := e = .burn ∧ o = .lionFed
def lionFedGreater (o : Out) (_ : Ev) : Prop := o = .lionFed
def noOutcome (_ : Out) (_ : Ev) : Prop := False
def noCost (_ : Who) (_ : Ev) (_ : Out) : Prop := False

/-- Model 5: Rowe's constraint holds through an equal-or-worse evil cost only. -/
def evilCostSig : Sig := fireSig burnOnly (fun _ e o => e = .burn ∧ o = .nothing) noOutcome
  (fun o _ => o = .nothing)

/-- Model 5 frames, for any productive relation and good-outcome map. -/
def evilCostFrame (draws : Who → Ev → Who → Resp → Prop) (go : Who → Resp → Out) :
    ClassicalFrame evilCostSig :=
  { fireFrame burnOnly (fun _ e o => e = .burn ∧ o = .nothing) noOutcome (fun o _ => o = .nothing)
      draws with goodOutcome := go }

/-- Model 7: both events occur, one subject; good is drawn from the first only. -/
def twoBurnFrame : ClassicalFrame (fireSig (fun _ => True) noCost noOutcome noOutcome) :=
  fireFrame (fun _ => True) noCost noOutcome noOutcome lionDraw

/-- Models 4 and 8: no good is drawn from any event. -/
def noDrawFrame : ClassicalFrame (fireSig burnOnly noCost noOutcome noOutcome) :=
  fireFrame burnOnly noCost noOutcome noOutcome (fun _ _ _ _ => False)

/-- Controls for the classical permission rule on Rowe's signature.
(1) Nonvacuity: rule, dependence and outweighing hold with the linked
ontological goodness, a theistic being and Rowe's constraint; the drawn good
goes to the lion, not to the fawn who suffers.
(2) Without outweighing: rule, linked ontological goodness and dependence hold,
Rowe's constraint fails and
Rowe-gratuitous suffering coexists with a wholly good omnipotent omniscient being.
(3) Without dependence: rule, linked ontological goodness and outweighing hold,
Rowe's constraint fails.
(4) Without the rule: the linked ontological goodness holds and the constraint
fails; no good is drawn (dependence and outweighing hold only vacuously).
(5) The constraint does not require the bridges: Rowe's constraint (and its
refined form) holds through an equal-or-worse evil cost, while no productive
relation and good-outcome map satisfy the rule with even the balancing bridge.
Artifact: this works by emptying `GreaterGood` and the balance relation.
(6) The rule with both bridges gives the justifying rule, which gives the rule;
the justifying rule alone gives Rowe's constraint.
(7) The event-level rule gives the recorded per-subject ad 1 reading; the
converse fails when one subject suffers two events. The translation reads the
reading's privative `Evil` in a subject as "subject of an intense suffering every
wholly good being permits": an analyst bridge.
(8) The recorded collective ad 1 reading holds while the event-level rule fails.
Structural surrogate: the collective reading's permission and production
relations are chosen freely, unlinked to the frame's `DrawsGood`.
(10) Relocation shape (after the independent challenge's probe `r1_bundle_iff`):
with the frame free, given a sufferer map and one outcome, the premises of the
simplified-constraint derivation hold for some frame exactly when the
greater-good-only constraint holds. The witness reads `DrawsGood` as "is a
greater-good cost", which is not production; the derivation is therefore not a
restatement under the intended-model test, and its support for the constraint is
exactly as strong as the two bridges.
(9) With balance-neutral drawn goods, the refined constraint holds and Rowe's
simplified constraint fails. -/
def PermissionRuleControls : Prop :=
  (ClassicalPermissionRule _ (fireFrame burnOnly lionFedCost lionFedGreater noOutcome lionDraw) ∧
    DrawnGoodDependence _ (fireFrame burnOnly lionFedCost lionFedGreater noOutcome lionDraw) ∧
    DrawnGoodOutweighs _ (fireFrame burnOnly lionFedCost lionFedGreater noOutcome lionDraw) ∧
    LinkedOntologicalGoodness _ (fireFrame burnOnly lionFedCost lionFedGreater noOutcome lionDraw) ∧
    TheisticBeingExists (fireSig burnOnly lionFedCost lionFedGreater noOutcome) ∧
    PermissionConstraintReading (fireSig burnOnly lionFedCost lionFedGreater noOutcome) ∧
    (fireFrame burnOnly lionFedCost lionFedGreater noOutcome lionDraw).Subject .burn ≠ .lion) ∧
  (ClassicalPermissionRule _ (fireFrame burnOnly lionFedCost noOutcome noOutcome lionDraw) ∧
    LinkedOntologicalGoodness _ (fireFrame burnOnly lionFedCost noOutcome noOutcome lionDraw) ∧
    DrawnGoodDependence _ (fireFrame burnOnly lionFedCost noOutcome noOutcome lionDraw) ∧
    ¬ DrawnGoodOutweighs _ (fireFrame burnOnly lionFedCost noOutcome noOutcome lionDraw) ∧
    TheisticBeingExists (fireSig burnOnly lionFedCost noOutcome noOutcome) ∧
    ¬ PermissionConstraintReading (fireSig burnOnly lionFedCost noOutcome noOutcome) ∧
    GratuitousSufferingReading (fireSig burnOnly lionFedCost noOutcome noOutcome) ∧
    ¬ JustifyingPermissionRule _ (fireFrame burnOnly lionFedCost noOutcome noOutcome lionDraw)) ∧
  (ClassicalPermissionRule _ (fireFrame burnOnly noCost lionFedGreater noOutcome lionDraw) ∧
    LinkedOntologicalGoodness _ (fireFrame burnOnly noCost lionFedGreater noOutcome lionDraw) ∧
    ¬ DrawnGoodDependence _ (fireFrame burnOnly noCost lionFedGreater noOutcome lionDraw) ∧
    DrawnGoodOutweighs _ (fireFrame burnOnly noCost lionFedGreater noOutcome lionDraw) ∧
    ¬ PermissionConstraintReading (fireSig burnOnly noCost lionFedGreater noOutcome)) ∧
  (LinkedOntologicalGoodness _ noDrawFrame ∧ ¬ ClassicalPermissionRule _ noDrawFrame ∧
    TheisticBeingExists (fireSig burnOnly noCost noOutcome noOutcome) ∧
    ¬ PermissionConstraintReading (fireSig burnOnly noCost noOutcome noOutcome)) ∧
  (PermissionConstraintReading evilCostSig ∧
    RefinedPermissionConstraintReading evilCostSig noOutcome ∧
    ∀ (draws : Who → Ev → Who → Resp → Prop) (go : Who → Resp → Out),
      ¬ (ClassicalPermissionRule _ (evilCostFrame draws go) ∧
        DrawnGoodOutweighsOrBalances _ (evilCostFrame draws go) noOutcome)) ∧
  (∀ (s : Sig) (F : ClassicalFrame s),
    (ClassicalPermissionRule s F ∧ DrawnGoodDependence s F ∧ DrawnGoodOutweighs s F →
      JustifyingPermissionRule s F) ∧
    (JustifyingPermissionRule s F → ClassicalPermissionRule s F) ∧
    (JustifyingPermissionRule s F → PermissionConstraintReading s)) ∧
  ((∀ (s : Sig) (F : ClassicalFrame s), ClassicalPermissionRule s F →
      TruthCore.Latin.Aquinas.SummaTheologiae.GodDrawsGoodFromEveryEvilReading
        s.WhollyGood (PermittedSufferer s F) F.GoodIn (SubjectDrawsGood s F)) ∧
    (TruthCore.Latin.Aquinas.SummaTheologiae.GodDrawsGoodFromEveryEvilReading
        (fireSig (fun _ => True) noCost noOutcome noOutcome).WhollyGood
        (PermittedSufferer _ twoBurnFrame) twoBurnFrame.GoodIn (SubjectDrawsGood _ twoBurnFrame) ∧
      ¬ ClassicalPermissionRule _ twoBurnFrame)) ∧
  (TruthCore.Latin.Aquinas.SummaTheologiae.GodDrawsGoodFromPermittedEvilsCollectivelyReading
        (fireSig burnOnly noCost noOutcome noOutcome).WhollyGood (PermittedSufferer _ noDrawFrame)
        noDrawFrame.GoodIn (fun g _ => g = Who.god) (fun _ _ y r => y = .lion ∧ r = .strength) ∧
      ¬ ClassicalPermissionRule _ noDrawFrame) ∧
  (ClassicalPermissionRule _ (fireFrame burnOnly lionFedCost noOutcome noOutcome lionDraw) ∧
    DrawnGoodDependence _ (fireFrame burnOnly lionFedCost noOutcome noOutcome lionDraw) ∧
    DrawnGoodOutweighsOrBalances _ (fireFrame burnOnly lionFedCost noOutcome noOutcome lionDraw)
      lionFedGreater ∧
    ¬ DrawnGoodOutweighs _ (fireFrame burnOnly lionFedCost noOutcome noOutcome lionDraw) ∧
    RefinedPermissionConstraintReading (fireSig burnOnly lionFedCost noOutcome noOutcome)
      lionFedGreater ∧
    ¬ PermissionConstraintReading (fireSig burnOnly lionFedCost noOutcome noOutcome)) ∧
  (∀ (s : Sig) (subj : s.Event → s.Being) (o0 : s.Outcome),
    (∃ F : ClassicalFrame s, F.Subject = subj ∧ ClassicalPermissionRule s F ∧
        DrawnGoodDependence s F ∧ DrawnGoodOutweighs s F) ↔
      GreaterGoodPermissionConstraint s)

end TruthCore.Ethics.PermissionRule
