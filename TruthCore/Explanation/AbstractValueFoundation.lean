module

public import TruthCore.Explanation.BruteContingencyParity
public import TruthCore.Causality.Round2Grounding

/-!
# An abstract value principle as the sole foundation (#2145, rival X1)

Analyst formulations, attribution deferred (logic first). See
`docs/notes/abstract-value-foundation.md`.

The rival X1 says that the ultimate foundation is no being at all but a value
principle: a value order over candidates together with a law that says which
candidates are realized. Nothing here asserts that such a principle obtains or is
metaphysically possible. The module types the rival so that its consequences can be
checked and can fail.

**Value order and realization law.** `ValueAccount` has four stated primitives: the
ontic frame, the value order `better` over candidates (world-invariant by its type),
`realized w x` (candidate `x` is realized at world `w`) and `inhabits x b` (being `b`
belongs to candidate `x`). Three laws over them are three senses of "realization
law": categorical (exactly the strictly best candidate is realized), permissive
(something is realized and whatever is realized is undominated) and threshold
(something is realized and whatever is realized meets a supplied standard). None is
assumed to hold; each is a hypothesis where it is used.

**The stopping test.** Over the #755 arena, `NonNecessitatedStop` is a contingent
truth none of whose reasons modally suffices for it. `BearerAnchored` adds that the
existence fact of some being is among its reasons. A stop of the first kind that is
bearer-anchored is what the notes call a primitive exercise; one that is not is a
bearerless stop. The two definitions use nothing about persons, value or
concreteness, so the same test applies to a personal source, to an impersonal
concrete root and to X1.

**The exercise sense.** `ExerciseOf` reads "the contingent truth `s` is, at `w`, an
exercise by `b` of causing `x`'s being" as: `b`'s existence fact is a reason for `s`
and `b` causes `x`'s esse. This does not capture ownership of an act beyond those two
clauses (formal gap).

Every model in `Control` is a finite structural surrogate. It witnesses only the
stated formal interpretation, never a metaphysical possibility.
-/

@[expose] public section

namespace TruthCore.Explanation.AbstractValueFoundation

open TruthCore.German.Kant.CosmologicalInference (Ontic NecessaryAt ContingentAt)
open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Explanation.ExistencePSR (Model Reason ExistenceFact)
open TruthCore.Explanation.PSRStrength (Arena Access Contingent Factive)

variable {W B F X R : Type}

/-! ## Value order and realization laws -/

/-- A value-realization account. Stated primitives, with no assumed relation between
them: the ontic frame; `better x y`, candidate `x` ranks above candidate `y` in value
(it has no world argument, so the order is the same at every world); `realized w x`,
candidate `x` is realized at `w`; `inhabits x b`, being `b` belongs to candidate `x`.
A candidate may be a single possible being or a whole possible population. -/
structure ValueAccount (W B X : Type) where
  ontic : Ontic W B
  better : X → X → Prop
  realized : W → X → Prop
  inhabits : X → B → Prop

/-- No candidate ranks above `x`. -/
def Undominated (V : ValueAccount W B X) (x : X) : Prop := ∀ y, ¬ V.better y x

/-- `x` ranks above every other candidate. -/
def StrictlyBest (V : ValueAccount W B X) (x : X) : Prop := ∀ y, y ≠ x → V.better x y

/-- REALIZATION_LAW_1, categorical: at every world exactly the strictly best
candidates are realized. -/
def CategoricalLaw (V : ValueAccount W B X) : Prop :=
  ∀ w x, V.realized w x ↔ StrictlyBest V x

/-- REALIZATION_LAW_2, permissive: at every world some candidate is realized and
every realized candidate is undominated. Which undominated candidate is realized is
left open. -/
def PermissiveLaw (V : ValueAccount W B X) : Prop :=
  ∀ w, (∃ x, V.realized w x) ∧ ∀ x, V.realized w x → Undominated V x

/-- REALIZATION_LAW_3, threshold: at every world some candidate is realized and every
realized candidate meets the supplied standard `enough`. The standard is a further
parameter that the value order does not fix. -/
def ThresholdLaw (V : ValueAccount W B X) (enough : X → Prop) : Prop :=
  ∀ w, (∃ x, V.realized w x) ∧ ∀ x, V.realized w x → enough x

/-- At most one candidate is realized at a world: candidates are complete
alternatives. -/
def ExclusiveRealization (V : ValueAccount W B X) : Prop :=
  ∀ w x y, V.realized w x → V.realized w y → x = y

/-- A being exists at a world exactly when it belongs to a candidate realized there.
This is the clause that makes the value principle the foundation of every being of
the carrier. -/
def ExistenceThroughRealization (V : ValueAccount W B X) : Prop :=
  ∀ w b, V.ontic.ExistsAt w b ↔ ∃ x, V.realized w x ∧ V.inhabits x b

/-- Every candidate is ranked below some candidate. -/
def NoBest (V : ValueAccount W B X) : Prop := ∀ x, ∃ y, V.better y x

/-- The value order is asymmetric. -/
def AsymmetricValue (V : ValueAccount W B X) : Prop := ∀ x y, V.better x y → ¬ V.better y x

/-- The #312 reason model of a value account, on one typing choice: the reason why
`x` exists at `w` is the being-indexed token of `x` itself, and it is admitted exactly
when `x` belongs to an undominated candidate realized at `w`. The token constructor
is `Reason.intrinsic` because the #312 vocabulary has only tokens indexed by beings;
its content here is the value-law clause of the body, not existence by own nature.
The other typing choice, on which a value reason is no #312 token at all, gives a
model with no reasons. -/
def valueModel (V : ValueAccount W B X) : Model W B :=
  ⟨V.ontic, fun w r f => match r, f with
    | .intrinsic z, .fact x => z = x ∧ ∃ c, V.realized w c ∧ V.inhabits c x ∧ Undominated V c
    | .circumstance _, .fact _ => False⟩

/-! ## The stopping test on the #755 arena -/

/-- The truth of `r` at an accessible world brings the truth of `f` there. -/
def NecessitatesAt (A : Arena W B F) (w : W) (r f : F) : Prop :=
  ∀ v, Access A w v → A.holds v r → A.holds v f

/-- `s` is the existence fact of some being. -/
def IsExistenceFact (A : Arena W B F) (s : F) : Prop := ∃ b, s = A.exist b

/-- A contingent truth at `w` none of whose reasons at `w` necessitates it. It may
have reasons; a brute truth (no reason at all) is the special case with none. -/
def NonNecessitatedStop (A : Arena W B F) (w : W) (s : F) : Prop :=
  Contingent A w s ∧ ∀ r, A.explains w r s → ¬ NecessitatesAt A w r s

/-- The existence fact of some being is among the reasons for `s` at `w`. -/
def BearerAnchored (A : Arena W B F) (w : W) (s : F) : Prop :=
  ∃ b, A.explains w (A.exist b) s

/-- A non-necessitated stop that has a being's existence among its reasons. -/
def PrimitiveExerciseStop (A : Arena W B F) (w : W) (s : F) : Prop :=
  NonNecessitatedStop A w s ∧ BearerAnchored A w s

/-- A non-necessitated stop with no being's existence among its reasons. -/
def BearerlessStop (A : Arena W B F) (w : W) (s : F) : Prop :=
  NonNecessitatedStop A w s ∧ ¬ BearerAnchored A w s

/-- EXERCISE sense used here: `s` is, at `w`, an exercise by `b` of causing `x`'s
being when `b`'s existence fact is a reason for `s` at `w` and `b` causes `x`'s esse
(`CausesIn … esse`, CAUSE_2). -/
def ExerciseOf (A : Arena W B F) (CausesIn : B → B → R → Prop) (esse : R) (w : W) (s : F)
    (b x : B) : Prop :=
  A.explains w (A.exist b) s ∧ CausesIn b x esse

/-! ## Premises of the producer derivation -/

/-- The arena over a concreteness profile's own ontic frame. Only the fact layer is
added: which facts hold where, the existence fact of each being, and the reason
relation. No fact is an aggregate. -/
def arenaOn (m : Profile W B) (holds : W → F → Prop) (exist : B → F)
    (explains : W → F → F → Prop) : Arena W B F :=
  ⟨m.ontic, holds, exist, explains, fun _ _ => False⟩

/-- OPEN: reasons are factive, and the reason relation at `w` is well-founded (no
circle and no endless descent of reasons at `w`). -/
def FactiveWellFoundedAt (A : Arena W B F) (w : W) : Prop :=
  Factive A ∧ WellFounded (A.explains w)

/-- OPEN, the necessitating existence principle for contingents: the existence fact
of every being whose existence is contingent at `w` has a reason at `w` that
necessitates it. It demands nothing for truths that are not existence facts, and
nothing for necessary existents. -/
def ContingentExistenceNecessitatedAt (A : Arena W B F) (w : W) : Prop :=
  ∀ x, Contingent A w (A.exist x) → ∃ r, A.explains w r (A.exist x) ∧
    NecessitatesAt A w r (A.exist x)

/-- OPEN, the producer premise: whenever a contingent truth `s` at `w` that is no
being's existence fact is a reason at `w` for the existence of a being `x`, `s` is an
exercise by some being `b` of causing `x`'s being (`ExerciseOf`). -/
def ContingentExistenceReasonsAreExercisesAt (A : Arena W B F)
    (CausesIn : B → B → R → Prop) (esse : R) (w : W) : Prop :=
  ∀ s x, Contingent A w s → ¬ IsExistenceFact A s → A.explains w s (A.exist x) →
    ∃ b, ExerciseOf A CausesIn esse w s b x

/-- Some being's existence fact is a contingent truth at `w`. -/
def SomeContingentExistenceAt (A : Arena W B F) (w : W) : Prop :=
  ∃ x, Contingent A w (A.exist x)

/-! ## The rival's statements -/

/-- X1 with an abstract bearer: at `w` some actual concretum exists, and some
candidate that is not concrete causes the esse of every actual concretum. -/
def AbstractEsseSourceAt (m : Profile W B) (CausesIn : B → B → R → Prop) (esse : R)
    (w : W) : Prop :=
  (∃ x, m.concrete x ∧ m.ontic.ExistsAt w x) ∧
    ∃ p, ¬ m.concrete p ∧ ∀ x, m.concrete x → m.ontic.ExistsAt w x → CausesIn p x esse

/-- X1 without a necessary concretum (bare X1): under a permissive realization law
through which every being exists, some concretum exists at `w` and every concretum
that exists at `w` is absent from some accessible world. -/
def BareValueFoundationAt (V : ValueAccount W B X) (concrete : B → Prop) (w : W) : Prop :=
  PermissiveLaw V ∧ ExistenceThroughRealization V ∧
    (∃ x, concrete x ∧ V.ontic.ExistsAt w x) ∧
    ∀ x, concrete x → V.ontic.ExistsAt w x → ContingentAt V.ontic w x

/-- X1 with a derived root: under a permissive realization law through which every
being exists, some concretum belongs to every undominated candidate. -/
def DerivedRootValueFoundation (V : ValueAccount W B X) (concrete : B → Prop) : Prop :=
  PermissiveLaw V ∧ ExistenceThroughRealization V ∧
    ∃ b, concrete b ∧ ∀ x, Undominated V x → V.inhabits x b

/-- The inclusive reading of "underived" for a being: at `w` its existence fact is
true and has no reason other than, possibly, itself. Unlike `ActualRoot` (no actual
concrete ground), it excludes reasons of every kind. -/
def UnderivedInclusivelyAt (A : Arena W B F) (w : W) (x : B) : Prop :=
  StoppingPoints.Terminal A w (A.exist x)

/-! ## Finite controls -/
namespace Control

/-- Facts of the controls: the existence fact of each of two beings, one further
contingent truth `act` (an exercise or a realization, by row) and a law fact. -/
inductive Fact
  | ex (b : Bool)
  | act
  | law

/-- The profile with universal accessibility, existence `E` and concreteness `conc`.
Its `Causes` and `grounds` are empty and unused. -/
def prof (E : Bool → Bool → Prop) (conc : Bool → Prop) : Profile Bool Bool :=
  ⟨⟨⟨fun _ _ => True⟩, E, fun _ _ _ => False⟩, conc, fun _ _ _ => False⟩

/-- Rooted existence: being `true` exists at both worlds, being `false` at world
`false` only. -/
def rootedE (v b : Bool) : Prop := b = true ∨ v = false

/-- Bare existence: being `false` exists at world `false` only and being `true` at
world `true` only. -/
def bareE (v b : Bool) : Prop := v = b

/-- Truth of the facts: existence facts follow `E`, `act` holds where `actAt` says,
the law holds everywhere. -/
def holdsOf (E : Bool → Bool → Prop) (actAt : Bool → Prop) (v : Bool) : Fact → Prop
  | .ex b => E v b
  | .act => actAt v
  | .law => True

/-- Reasons of the rooted rows, at world `false` only: the existence of being `true`
is a reason for `act`, and `act` is a reason for the existence of being `false`. -/
def exerciseReasons (w : Bool) (r f : Fact) : Prop :=
  w = false ∧ ((r = .ex true ∧ f = .act) ∨ (r = .act ∧ f = .ex false))

/-- Reasons of the direct bare row: the law is the reason for the existence of the
being that exists at the world. -/
def lawReasons (w : Bool) (r f : Fact) : Prop := r = .law ∧ f = .ex w

/-- Reasons of the bare row with a realization fact, at world `false` only: the law
is a reason for `act`, and `act` is a reason for the existence of being `false`. -/
def realizationReasons (w : Bool) (r f : Fact) : Prop :=
  w = false ∧ ((r = .law ∧ f = .act) ∨ (r = .act ∧ f = .ex false))

/-- Being `true` causes the esse of being `false`. -/
def rootCauses (c x : Bool) (_ : Unit) : Prop := c = true ∧ x = false

/-- Nothing causes esse. -/
def noCauses (_ _ : Bool) (_ : Unit) : Prop := False

/-- The rooted arena over concreteness `conc`: a necessary being whose contingent
exercise `act` necessitates the existence of a contingent being. With every being
concrete this is the row shared by a personal source and an impersonal concrete
root; with being `true` not concrete it is X1 with an abstract bearer. -/
def rootedArena (conc : Bool → Prop) : Arena Bool Bool Fact :=
  arenaOn (prof rootedE conc) (holdsOf rootedE (· = false)) .ex exerciseReasons

/-- Bare X1, direct: the law is the only reason for a contingent being's existence. -/
def directArena : Arena Bool Bool Fact :=
  arenaOn (prof bareE fun _ => True) (holdsOf bareE fun _ => False) .ex lawReasons

/-- Bare X1 with a realization fact: the law is the only reason for the contingent
realization `act`, which necessitates a contingent being's existence. -/
def realizationArena : Arena Bool Bool Fact :=
  arenaOn (prof bareE fun _ => True) (holdsOf bareE (· = false)) .ex realizationReasons

/-- The premises and the conclusion of the producer derivation at world `false`, in
the order: existence coherence, factive well-founded reasons, the necessitating
existence principle, the producer premise, concreteness of causes of esse, a
contingent existent, and the conclusion (a necessary concretum). -/
def Row (conc : Bool → Prop) (A : Arena Bool Bool Fact) (E : Bool → Bool → Prop)
    (CausesIn : Bool → Bool → Unit → Prop) (c1 c2 c3 c4 c5 c6 c7 : Prop) : Prop :=
  (c1 ↔ PSRStrength.Coherent A) ∧ (c2 ↔ FactiveWellFoundedAt A false) ∧
  (c3 ↔ ContingentExistenceNecessitatedAt A false) ∧
  (c4 ↔ ContingentExistenceReasonsAreExercisesAt A CausesIn () false) ∧
  (c5 ↔ Causality.Round2Grounding.EsseCausesAreConcrete (prof E conc) CausesIn ()) ∧
  (c6 ↔ SomeContingentExistenceAt A false) ∧
  (c7 ↔ NecessaryConcreteAt (prof E conc) false)

end Control

/-- **What a value order and a realization law fix, and where the stops differ.**

Laws, for every value account:

1. Categorical collapse: under the categorical law with existence through
   realization, no being is contingent at any world.
2. No best: if every candidate is ranked below some candidate and the order is
   asymmetric, the categorical law realizes nothing and the permissive law fails at
   every world.
3. Threshold against the order: under no best, asymmetry and exclusive realization,
   every realized candidate is ranked below a candidate that is not realized there.
4. Value-necessitated being: under the permissive law with existence through
   realization, a being that belongs to every undominated candidate exists at every
   world. So X1 with a derived root has a necessary concretum, and bare X1 excludes
   that any concretum belongs to every undominated candidate.
5. The #312 typing: under the permissive law with existence through realization the
   value model satisfies the local existence PSR for contingents at every world, and
   wherever a contingent being exists it fails the bridge that no reason for a
   contingent being's existence is about that being itself.
6. An abstract esse source contradicts the premise that causes of esse are concrete.
7. An inclusively underived being's existence fact has no reason that is another
   fact, so a being whose existence has such a reason is not inclusively underived.
8. Every arena with factive well-founded reasons and a contingent truth at `w` has a
   non-necessitated stop at `w`.

Rows, each at world `false` of a two-world control (premises of the producer
derivation in the order of `Control.Row`, then the stop):

9. Rooted, every being concrete (a personal source and an impersonal concrete root
   share it): all six premises and the conclusion hold; the stop `act` is a
   primitive exercise stop; the contingent-fact PSR holds.
10. Rooted with being `true` not concrete (X1 with an abstract bearer): only the
    concreteness of causes of esse fails, and the conclusion fails; the stop is the
    same primitive exercise stop.
11. Bare X1, direct: only the necessitating existence principle fails, and the
    conclusion fails; the stop is the existence fact itself, bearerless; the
    contingent-fact PSR holds.
12. Bare X1 with a realization fact: only the producer premise fails, and the
    conclusion fails; the stop `act` is bearerless; the contingent-fact PSR holds. -/
def ValueFoundationProfile : Prop :=
  (∀ (W B X : Type) (V : ValueAccount W B X), CategoricalLaw V →
    ExistenceThroughRealization V → ∀ w b, ¬ ContingentAt V.ontic w b) ∧
  (∀ (W B X : Type) (V : ValueAccount W B X), NoBest V → AsymmetricValue V →
    (CategoricalLaw V → ∀ w x, ¬ V.realized w x) ∧ (PermissiveLaw V → W → False)) ∧
  (∀ (W B X : Type) (V : ValueAccount W B X), NoBest V → AsymmetricValue V →
    ExclusiveRealization V → ∀ w x, V.realized w x → ∃ y, V.better y x ∧ ¬ V.realized w y) ∧
  (∀ (W B X : Type) (V : ValueAccount W B X) (concrete : B → Prop),
    (PermissiveLaw V → ExistenceThroughRealization V → ∀ b,
      (∀ x, Undominated V x → V.inhabits x b) → ∀ w, V.ontic.ExistsAt w b ∧
        NecessaryAt V.ontic w b) ∧
    (DerivedRootValueFoundation V concrete → ∀ w,
      NecessaryConcreteAt ⟨V.ontic, concrete, fun _ _ _ => False⟩ w) ∧
    (∀ w, BareValueFoundationAt V concrete w → DerivedRootValueFoundation V concrete →
      False)) ∧
  (∀ (W B X : Type) (V : ValueAccount W B X), PermissiveLaw V →
    ExistenceThroughRealization V → ∀ w,
      BruteContingencyParity.NoBruteContingentExistenceAt (valueModel V) w ∧
      ((∃ x, ContingentAt V.ontic w x) →
        ¬ BruteContingencyParity.ContingentExistenceNotSelfExplained (valueModel V) w)) ∧
  (∀ (W B R : Type) (m : Profile W B) (CausesIn : B → B → R → Prop) (esse : R) (w : W),
    AbstractEsseSourceAt m CausesIn esse w →
      ¬ Causality.Round2Grounding.EsseCausesAreConcrete m CausesIn esse) ∧
  (∀ (W B F : Type) (A : Arena W B F) (w : W) (x : B) (r : F),
    A.explains w r (A.exist x) → r ≠ A.exist x → ¬ UnderivedInclusivelyAt A w x) ∧
  (∀ (W B F : Type) (A : Arena W B F) (w : W) (f : F), FactiveWellFoundedAt A w →
    Contingent A w f → ∃ s, NonNecessitatedStop A w s) ∧
  (Control.Row (fun _ => True) (Control.rootedArena fun _ => True) Control.rootedE
      Control.rootCauses True True True True True True True ∧
    PrimitiveExerciseStop (Control.rootedArena fun _ => True) false .act ∧
    PSRStrength.ContingentPSR (Control.rootedArena fun _ => True) false) ∧
  (Control.Row (· = false) (Control.rootedArena (· = false)) Control.rootedE
      Control.rootCauses True True True True False True False ∧
    PrimitiveExerciseStop (Control.rootedArena (· = false)) false .act) ∧
  (Control.Row (fun _ => True) Control.directArena Control.bareE Control.noCauses
      True True False True True True False ∧
    BearerlessStop Control.directArena false (.ex false) ∧
    PSRStrength.ContingentPSR Control.directArena false) ∧
  (Control.Row (fun _ => True) Control.realizationArena Control.bareE Control.noCauses
      True True True False True True False ∧
    BearerlessStop Control.realizationArena false .act ∧
    PSRStrength.ContingentPSR Control.realizationArena false)

end TruthCore.Explanation.AbstractValueFoundation
