module

public import Mathlib.Logic.Relation

/-!
# The floor vocabulary

The basic terms of the investigation as Lean declarations, and the floor's
statements and their rivals written with those declarations.

## Why this file exists

The older floor statements take their predicate as a free parameter:
"something changes" is `∃ x, Changes x` for any `Changes` whatever. Which sense
the parameter has is then said only by a record beside the statement, and no
machine can check that two statements mean the same sense. Here a term is a
field of one structure, `Vocabulary`, or a definition from its fields. Two
statements that use `V.changes` use the same predicate, and Lean checks that.

Two terms of the floor have no declaration here, because they are about Lean's
own propositions and not about contents: "is the case"
(`TruthCore.Logic.TruthPilot.SomePropositionHolds`) and "excluded middle"
(`TruthCore.Logic.ExcludedMiddle`). `Bivalence` below is a different principle.
The only link this file makes between what is the case and what is true is the
law on existence facts and the premise `ExistenceFactsTrue`.

## What a primitive is

Lean cannot say what change is. A field of `Vocabulary` is a **primitive**: a
model supplies it, and Lean fixes its type and the laws stated in the
structure. Its meaning is given in its doc comment by a meaning sentence,
examples, exclusions and a list of what is not assumed. An example says what
the term applies to if it applies to anything; it does not assert that the
example exists or is as described. Everything else in this file is defined from
the primitives, so the dictionary has a bottom layer and no circle: a Lean
definition can mention only what is declared before it.

## Laws

The structure states two laws. Each is meant to be part of the meaning of the
terms it relates, and each is a candidate for challenge:

- `trueAt_neg_neg`: the double negation of a content is true exactly where the
  content is.
- `existsAt_of_trueAt_existence`: where the existence fact of a thing is true,
  the thing exists.

No other relation between fields is assumed. In particular nothing says that
what changes is moved, that what is concrete exists, that what is true is
meaningful, or that a reason favours belief. The converse of the second law,
that the existence fact is true where the thing exists, is an instance of the
rule from p to "p is true". It is the premise `ExistenceFactsTrue`, not a law,
because a recorded rival denies that rule.

## Rivals

A rival is stated in this same vocabulary. Two conditions make that a
translation and not a strawman, and `TruthCore.Floor.Models` checks the first:

1. The translation does not refute the rival: some model of the vocabulary
   satisfies it.
2. What the translation loses is named. The losses known today:
   - **Negation.** Falsity is truth of the negation, and the one law is that
     double negation preserves truth both ways. This is the expressed negation
     of `TruthCore.Logic.NegationGapGlut` with its identity of a content and
     its double negation weakened to agreement in truth. The classical
     logician, the dialetheist and the gap theorist share it; they differ on
     whether a content can be both true and false or neither. Four things are
     lost. The intuitionist's negation does not satisfy the law, and his
     position on excluded middle is not stated here. A negation that is true
     exactly where its content is not true ("exclusion negation") breaks the
     law where there are gaps. There is no conjunction and no relation of
     consequence, so "everything follows from a contradiction" and "the law of
     non-contradiction is valid and also false" cannot be stated; that a
     contradiction does not make everything true is shown by a model. And the
     law does not make `neg` a negation: where nothing is true the identity
     satisfies it. The review `docs/reviews/pr-2465.md`, finding 2, asked for
     the dialetheist's negation; this is its truth and falsity conditions
     without its logic.
   - **Metalanguage.** The statements are Lean propositions, so the
     comparison itself is conducted in Lean's logic. A dialetheist who holds
     that the comparison is itself contradictory is not answered by it.
   - **Relative truth.** Truth is indexed by a world only. Truth for a subject
     is not represented.
   - **Existence as a predicate.** `existence x` supposes that "x exists" is a
     content for each thing. The view that existence is no predicate of a
     named individual is not represented.
   - **Concrete.** The term is fixed by paradigms. Whoever holds that the
     paradigms exist and are abstract structures does not hold
     `OnlyNonConcreteExist`; in this vocabulary he holds
     `SomethingConcreteExists`, and his dispute is about a criterion of
     concreteness, which is a premise and no term here. `OnlyNonConcreteExist`
     is held only by one who denies that any paradigm exists.
   - **Reasons.** Three layers are kept apart: being called a reason,
     favouring belief, and favouring irreducibly. Whether a given author means
     the second or the third by "normative" is a matter of attribution.

## Reuse

The closest existing declarations, none of which is imported here:

- `TruthCore.German.Kant.CosmologicalInference.Ontic` and
  `TruthCore.Causality.BruteFoundationBoundary.Profile`: worlds, existence and
  a concreteness predicate, with a causal and a grounding relation.
- `TruthCore.Explanation.PSRStrength.Arena`: holding, existence facts and
  admission as a reason; `PSRStrength.Coherent` is the law on existence facts
  together with `ExistenceFactsTrue`.
- `TruthCore.Logic.NegationGapGlut.ExpressedNegation`,
  `TruthCore.Logic.TruthPilot.NegationRespected` and
  `TruthCore.Logic.TruthNontriviality.NegationExhaustive`: negation on
  contents, exclusion and exhaustion.
- `TruthCore.Logic.SelfApplication.TruthSemantics`: truth without and with
  relation to a subject.
- `TruthCore.Ontology.ConcreteAbstract.Classification` and `Anchors`: concrete
  and abstract as two supplied predicates with paradigm anchors.
- `TruthCore.Logic.EpistemicReasonDefinitionFork.Frame`: reason attribution
  and favouring as separate inputs.
- `TruthCore.Logic.Verificationism.Language`: sentences with classical
  connectives and a meaning predicate.
- `TruthCore.Observation.Change.ChangeFrame` and
  `TruthCore.Latin.Aquinas.SummaTheologiae.MotionModel`: change and being
  moved.

Each bundles one family's primitives, several with further fields the floor
has no term for. This structure bundles one sense of each floor term, so that
floor statements from different families share their terms.
`TruthCore.Floor.Adapters` instantiates the older statements at a vocabulary
and proves each the same as its statement here.

Analyst formulation; attribution of the rival positions to their authors is
deferred.
-/

@[expose] public section

namespace TruthCore.Floor

/-- The primitives of the floor.

The four types are the domains the terms range over:

- `World`: a complete way things could be.
- `Thing`: anything that can be talked about, whether or not it exists.
  Agents are things.
- `Content`: something put forward for assessment, such as a sentence as used
  on an occasion. A content need not be meaningful.
- `Respect`: a respect in which a thing can be moved, such as place or
  temperature. -/
structure Vocabulary (World Thing Content Respect : Type) where
  /-- **The actual world.** The way things are. -/
  actual : World
  /-- **Possible relative to.** `access w v`: `v` is a way things could have
  been, given `w`.
  Not assumed: reflexivity, symmetry, transitivity. -/
  access : World → World → Prop
  /-- **Exists.** `existsAt w x`: `x` is among what there is at `w`.
  Examples: the reader, at the actual world.
  Excludes: a round square, at any world.
  Not assumed: that only concrete things exist; that the same things exist at
  every world; that something exists. -/
  existsAt : World → Thing → Prop
  /-- **True.** `trueAt w p`: the content `p` is true at `w`, without relation
  to a subject, a framework or a standard.
  Examples: "snow is white", at the actual world.
  Excludes: being believed, being verified, being true for someone.
  Not assumed: that some content is true; that no content is true together
  with its negation; that a true content is meaningful; that a content is true
  whenever things are as it says. -/
  trueAt : World → Content → Prop
  /-- **Negation.** `neg p`: the content that denies `p`.
  Examples: "snow is not white" for "snow is white".
  Not assumed: that `p` and `neg p` are never true together; that one of them
  is always true; that `neg (neg p)` is the same content as `p`. -/
  neg : Content → Content
  /-- Law: the double negation of a content is true exactly where the content
  is. -/
  trueAt_neg_neg : ∀ w p, trueAt w (neg (neg p)) ↔ trueAt w p
  /-- **Existence fact.** `existence x`: the content that `x` exists.
  Examples: "the reader exists".
  Excludes: a content about what `x` is like. -/
  existence : Thing → Content
  /-- Law: where the existence fact of a thing is true, the thing exists. -/
  existsAt_of_trueAt_existence : ∀ w x, trueAt w (existence x) → existsAt w x
  /-- **Explains.** `explains w r f`: at `w`, `r` is admitted as a reason why
  `f`. The thin sense: whatever answers "why `f`?".
  Examples: "the window was hit by a stone" for "the window broke".
  Excludes: evidence that `f` which is no reason why `f`, such as a barometer
  reading for a storm.
  Not assumed: that a reason is true; that it necessitates what it explains;
  that nothing explains itself; that chains of reasons end. -/
  explains : World → Content → Content → Prop
  /-- **Changes.** `changes x`: at the actual world, `x` varies in some
  characteristic, quality or relation. The general sense.
  Examples: a leaf turning yellow; one thought following another in a mind.
  Excludes: a difference between two things, such as seven being less than
  eight.
  Not assumed: that change needs a real past, present and future; that
  whatever changes is moved. -/
  changes : Thing → Prop
  /-- **Moved.** `movedIn x r`: at the actual world, `x` is being brought from
  potency to act in respect `r`. The broad sense of motion, not only change
  of place.
  Examples: water being heated, in respect of temperature.
  Excludes: being hot, which is being in act and not being brought to it;
  becoming shorter than a growing child, which is no motion of the one who
  stays the same height.
  Not assumed: that whatever is moved is moved by another; that whatever
  changes is moved. Since change includes change of relation and motion does
  not, a premise from change to motion can say at most that where something
  changes, something is moved; it cannot say that each thing that changes is
  itself moved. -/
  movedIn : Thing → Respect → Prop
  /-- **Concrete.** `concrete x`: `x` is a particular thing as opposed to an
  abstract object. Fixed by paradigms, not by a criterion.
  Examples: this stone, a living cat, an electron, a thinking mind.
  Excludes: the number seven, the set of all cats, the colour red taken as a
  universal.
  Not assumed: any criterion. That the concrete is what has causal power, what
  occupies a region, or what has its own act of existence is in each case a
  further claim, to be stated as a premise where it is used. -/
  concrete : Thing → Prop
  /-- **Meaningful.** `meaningful p`: the content `p` says something. The
  sense of which a criterion of meaning, such as the verification principle,
  is offered as an account.
  Examples: "snow is white"; "snow is green".
  Excludes: a string of words in no order, such as "green the of quickly".
  Not assumed: any criterion of meaning; that a meaningful content is true or
  false. -/
  meaningful : Content → Prop
  /-- **Epistemic reason, thin sense.** `reason a p`: `a` stands to `p` in a
  relation that ordinary talk calls having a reason to believe: evidence, an
  indication, an argument. Whether it counts in favour of believing is not
  said.
  Examples: a person who sees a wet street, and the content that it rained.
  Excludes: a reason to want `p` to be true.
  Not assumed: that what is called a reason favours belief; that it is
  conclusive; that it is correct. -/
  reason : Thing → Content → Prop
  /-- **Favours.** `favours a p`: what `a` has counts in favour of `a`
  believing `p`: it bears favourably on answering correctly, or on being
  warranted in the answer.
  Examples: seeing rain, for believing that it rains.
  Excludes: merely causing the belief; a reward for holding it.
  Not assumed: that anything favours any belief; that favouring is conclusive;
  that it can or cannot be reduced to descriptive facts. -/
  favours : Thing → Content → Prop
  /-- **Irreducibly normative.** `irreducible a p`: the favouring of `a`
  believing `p` is not identical with and not made up of descriptive facts,
  such as facts about reliability or probability.
  Examples: favouring as a non-naturalist about reasons understands it.
  Excludes: favouring understood as nothing over and above making the belief
  more likely true.
  Not assumed: that any favouring is irreducible, or that none is. -/
  irreducible : Thing → Content → Prop

variable {World Thing Content Respect : Type}

/-! ## Defined terms -/

/-- **True**, simply: true at the actual world. -/
def IsTrue (V : Vocabulary World Thing Content Respect) (p : Content) : Prop :=
  V.trueAt V.actual p

/-- **False** at a world: the negation is true there. Falsity is not defined as
not being true. -/
def FalseAt (V : Vocabulary World Thing Content Respect) (w : World) (p : Content) : Prop :=
  V.trueAt w (V.neg p)

/-- **False**, simply: false at the actual world. -/
def IsFalse (V : Vocabulary World Thing Content Respect) (p : Content) : Prop :=
  FalseAt V V.actual p

/-- **Exists**, simply: exists at the actual world. -/
def ExistsActually (V : Vocabulary World Thing Content Respect) (x : Thing) : Prop :=
  V.existsAt V.actual x

/-- **Contingent.** A content is contingent at `w` when it is true at `w` and
not true at some world possible relative to `w`. -/
def Contingent (V : Vocabulary World Thing Content Respect) (w : World) (p : Content) : Prop :=
  V.trueAt w p ∧ ∃ v, V.access w v ∧ ¬ V.trueAt v p

/-- **Epistemic reason, favouring sense.** What is called a reason and counts
in favour of belief. -/
def FavouringReason (V : Vocabulary World Thing Content Respect) (a : Thing) (p : Content) :
    Prop :=
  V.reason a p ∧ V.favours a p

/-- **Epistemic reason, irreducibly normative sense.** A favouring reason
whose favouring is irreducible. -/
def NormativeReason (V : Vocabulary World Thing Content Respect) (a : Thing) (p : Content) :
    Prop :=
  FavouringReason V a p ∧ V.irreducible a p

/-! ## The premise from existence to truth -/

/-- Premise: where a thing exists, its existence fact is true. An instance of
the rule from p to "p is true". Whoever holds that nothing is true denies it,
and gives the Liar as his reason for denying the rule. With the law
`existsAt_of_trueAt_existence` it is the older
`TruthCore.Explanation.PSRStrength.Coherent`. -/
def ExistenceFactsTrue (V : Vocabulary World Thing Content Respect) : Prop :=
  ∀ w x, V.existsAt w x → V.trueAt w (V.existence x)

/-- Under the premise, a thing's existence fact is contingent at `w` exactly
when the thing exists at `w` and fails to exist at some world possible
relative to `w`. -/
theorem contingent_existence_iff (V : Vocabulary World Thing Content Respect)
    (hE : ExistenceFactsTrue V) (w : World) (x : Thing) :
    Contingent V w (V.existence x) ↔ V.existsAt w x ∧ ∃ v, V.access w v ∧ ¬ V.existsAt v x :=
  ⟨fun ⟨ht, v, hv, hn⟩ =>
      ⟨V.existsAt_of_trueAt_existence w x ht, v, hv, fun hx => hn (hE v x hx)⟩,
    fun ⟨hx, v, hv, hn⟩ =>
      ⟨hE w x hx, v, hv, fun ht => hn (V.existsAt_of_trueAt_existence v x ht)⟩⟩

/-- Under the premise, if a thing exists at `w` then some content is true at
`w`. Without the premise this fails
(`TruthCore.Floor.Models.nothingIsTrue_has_model`). -/
theorem trueAt_of_existsAt (V : Vocabulary World Thing Content Respect)
    (hE : ExistenceFactsTrue V) {w : World} {x : Thing} (h : V.existsAt w x) :
    ∃ p, V.trueAt w p :=
  ⟨V.existence x, hE w x h⟩

/-! ## The floor's statements and their rivals

Each question has its answers side by side. Whether an answer is accepted,
assumed or blocked is recorded on the board (`docs/investigation.json`), not
here. -/

/-! ### Is anything true? -/

/-- Some content is true. -/
def SomethingIsTrue (V : Vocabulary World Thing Content Respect) : Prop :=
  ∃ p, IsTrue V p

/-- Rival: no content is true. -/
def NothingIsTrue (V : Vocabulary World Thing Content Respect) : Prop :=
  ∀ p, ¬ IsTrue V p

/-! ### Can a content be both true and false? -/

/-- Non-contradiction: no content is both true and false. -/
def NonContradiction (V : Vocabulary World Thing Content Respect) : Prop :=
  ∀ p, ¬ (IsTrue V p ∧ IsFalse V p)

/-- Rival, dialetheism: some content is both true and false, that is, true
together with its negation. -/
def Dialetheism (V : Vocabulary World Thing Content Respect) : Prop :=
  ∃ p, IsTrue V p ∧ IsFalse V p

/-- Triviality: every content is true. The dialetheist denies it. -/
def Triviality (V : Vocabulary World Thing Content Respect) : Prop :=
  ∀ p, IsTrue V p

/-! ### Is every meaningful content true or false? -/

/-- Bivalence: every meaningful content is true or false. This is not excluded
middle, which is about Lean's own propositions
(`TruthCore.Logic.ExcludedMiddle`). -/
def Bivalence (V : Vocabulary World Thing Content Respect) : Prop :=
  ∀ p, V.meaningful p → IsTrue V p ∨ IsFalse V p

/-- Rival: some meaningful content is neither true nor false. -/
def SomeGap (V : Vocabulary World Thing Content Respect) : Prop :=
  ∃ p, V.meaningful p ∧ ¬ IsTrue V p ∧ ¬ IsFalse V p

/-! ### Does anything exist? -/

/-- Something exists. -/
def SomethingExists (V : Vocabulary World Thing Content Respect) : Prop :=
  ∃ x, ExistsActually V x

/-- Rival: nothing exists. -/
def NothingExists (V : Vocabulary World Thing Content Respect) : Prop :=
  ∀ x, ¬ ExistsActually V x

/-! ### Does anything exist contingently? -/

/-- The existence fact of some thing is contingent at the actual world. -/
def SomeContingentExistence (V : Vocabulary World Thing Content Respect) : Prop :=
  ∃ x, Contingent V V.actual (V.existence x)

/-- Rival: whatever exists, exists at every world possible relative to the
actual one. -/
def NoContingentExistence (V : Vocabulary World Thing Content Respect) : Prop :=
  ∀ x, ExistsActually V x → ∀ v, V.access V.actual v → V.existsAt v x

/-! ### Does anything change? -/

/-- Something changes. -/
def SomethingChanges (V : Vocabulary World Thing Content Respect) : Prop :=
  ∃ x, V.changes x

/-- Rival: nothing changes. -/
def NothingChanges (V : Vocabulary World Thing Content Respect) : Prop :=
  ∀ x, ¬ V.changes x

/-! ### Is anything moved? -/

/-- Something is moved in some respect. -/
def SomethingIsMoved (V : Vocabulary World Thing Content Respect) : Prop :=
  ∃ x r, V.movedIn x r

/-- Rival: nothing is moved in any respect. -/
def NothingIsMoved (V : Vocabulary World Thing Content Respect) : Prop :=
  ∀ x r, ¬ V.movedIn x r

/-! ### Does anything concrete exist? -/

/-- Some concrete thing exists. -/
def SomethingConcreteExists (V : Vocabulary World Thing Content Respect) : Prop :=
  ∃ x, V.concrete x ∧ ExistsActually V x

/-- Rival: something exists and nothing that exists is concrete. With
`concrete` fixed by paradigms this says that no stone, animal, particle or
mind exists. It is not the view that such things exist and are abstract
structures. -/
def OnlyNonConcreteExist (V : Vocabulary World Thing Content Respect) : Prop :=
  (∃ x, ExistsActually V x) ∧ ∀ x, ExistsActually V x → ¬ V.concrete x

/-! ### Are there epistemic reasons?

Three questions, one for each sense. -/

/-- There are epistemic reasons in the thin sense. -/
def ThereAreReasons (V : Vocabulary World Thing Content Respect) : Prop :=
  ∃ a p, V.reason a p

/-- Rival in the thin sense: no one stands to any content in a relation called
having a reason. -/
def NoReasons (V : Vocabulary World Thing Content Respect) : Prop :=
  ∀ a p, ¬ V.reason a p

/-- There are epistemic reasons in the favouring sense. -/
def ThereAreFavouringReasons (V : Vocabulary World Thing Content Respect) : Prop :=
  ∃ a p, FavouringReason V a p

/-- Rival in the favouring sense: nothing that is called a reason counts in
favour of any belief. The error theory about reasons says this. -/
def NoFavouringReasons (V : Vocabulary World Thing Content Respect) : Prop :=
  ∀ a p, ¬ FavouringReason V a p

/-- There are epistemic reasons in the irreducibly normative sense. -/
def ThereAreNormativeReasons (V : Vocabulary World Thing Content Respect) : Prop :=
  ∃ a p, NormativeReason V a p

/-- No reason is irreducibly normative. Two different positions say this: the
one that denies favouring (`NoFavouringReasons`) and the one that holds that
favouring reduces (`ReducibleFavouring`). -/
def NoNormativeReasons (V : Vocabulary World Thing Content Respect) : Prop :=
  ∀ a p, ¬ NormativeReason V a p

/-- There are favouring reasons and none is irreducibly normative. -/
def ReducibleFavouring (V : Vocabulary World Thing Content Respect) : Prop :=
  ThereAreFavouringReasons V ∧ NoNormativeReasons V

theorem thereAreFavouringReasons_of_normative (V : Vocabulary World Thing Content Respect)
    (h : ThereAreNormativeReasons V) : ThereAreFavouringReasons V :=
  let ⟨a, p, hf, _⟩ := h
  ⟨a, p, hf⟩

theorem thereAreReasons_of_favouring (V : Vocabulary World Thing Content Respect)
    (h : ThereAreFavouringReasons V) : ThereAreReasons V :=
  let ⟨a, p, hr, _⟩ := h
  ⟨a, p, hr⟩

theorem noFavouringReasons_of_noReasons (V : Vocabulary World Thing Content Respect)
    (h : NoReasons V) : NoFavouringReasons V :=
  fun a p hf => h a p hf.1

theorem noNormativeReasons_of_noFavouringReasons (V : Vocabulary World Thing Content Respect)
    (h : NoFavouringReasons V) : NoNormativeReasons V :=
  fun a p hn => h a p hn.1

/-- The answer "no reason is irreducibly normative" covers exactly two
positions: nothing favours, or favouring reduces. Classical reasoning in one
direction. -/
theorem noNormativeReasons_iff (V : Vocabulary World Thing Content Respect) :
    NoNormativeReasons V ↔ NoFavouringReasons V ∨ ReducibleFavouring V := by
  constructor
  · intro h
    exact (Classical.em (ThereAreFavouringReasons V)).elim (fun hf => Or.inr ⟨hf, h⟩)
      (fun hn => Or.inl fun a p hf => hn ⟨a, p, hf⟩)
  · rintro (h | h)
    · exact noNormativeReasons_of_noFavouringReasons V h
    · exact h.2

/-! ### Is the negation of a meaningful content meaningful? -/

/-- Meaning is closed under negation. -/
def MeaningClosedUnderNegation (V : Vocabulary World Thing Content Respect) : Prop :=
  ∀ p, V.meaningful p → V.meaningful (V.neg p)

/-- Rival: some meaningful content has a negation that is not meaningful. A
commitment that a criterion of meaning can carry, not a thesis anyone puts
forward for its own sake. -/
def SomeMeaningfulNegationNotMeaningful (V : Vocabulary World Thing Content Respect) : Prop :=
  ∃ p, V.meaningful p ∧ ¬ V.meaningful (V.neg p)

/-! ### Does contingent existence have a reason? -/

/-- `r` is an ancestor of `f` among reasons at the actual world: a chain of
one or more reasons leads from `r` to `f`. -/
def Ancestor (V : Vocabulary World Thing Content Respect) (r f : Content) : Prop :=
  Relation.TransGen (V.explains V.actual) r f

/-- Every contingent existence fact has, among its ancestors, the existence
fact of a concrete thing or another contingent existence fact. -/
def ContingentExistenceHasAncestor (V : Vocabulary World Thing Content Respect) : Prop :=
  ∀ x, Contingent V V.actual (V.existence x) →
    ∃ y, Ancestor V (V.existence y) (V.existence x) ∧
      (V.concrete y ∨ Contingent V V.actual (V.existence y))

/-- Rival: some contingent existence fact has among its ancestors no existence
fact of a concrete thing and no contingent existence fact. Reasons of other
sorts, such as a law or a value, are left open. The older
`TruthCore.Explanation.ExistenceAncestry.AncestryGap` says in addition that
the remaining ancestors exist necessarily. -/
def AncestryGap (V : Vocabulary World Thing Content Respect) : Prop :=
  ∃ x, Contingent V V.actual (V.existence x) ∧
    ∀ y, Ancestor V (V.existence y) (V.existence x) →
      ¬ V.concrete y ∧ ¬ Contingent V V.actual (V.existence y)

/-- A brute contingent existence: some contingent existence fact has no reason
at all. Stronger than `AncestryGap`. -/
def SomeBruteContingentExistence (V : Vocabulary World Thing Content Respect) : Prop :=
  ∃ x, Contingent V V.actual (V.existence x) ∧ ∀ r, ¬ V.explains V.actual r (V.existence x)

theorem ancestryGap_of_brute (V : Vocabulary World Thing Content Respect)
    (h : SomeBruteContingentExistence V) : AncestryGap V := by
  obtain ⟨x, hx, hn⟩ := h
  refine ⟨x, hx, fun y hy => ?_⟩
  cases (hy : Relation.TransGen (V.explains V.actual) _ _) with
  | single h => exact absurd h (hn _)
  | tail _ h => exact absurd h (hn _)

/-! ## How each rival stands to the statement it opposes

Each rival is proved to be the denial of its statement, with three exceptions
that are marked: contingent existence needs the premise `ExistenceFactsTrue`;
`OnlyNonConcreteExist` adds that something exists; and brute contingent
existence is stronger than the ancestry gap. Where the proof of a denial uses
classical reasoning, the pair is exhaustive only for one who grants that
reasoning. -/

theorem nothingIsTrue_iff (V : Vocabulary World Thing Content Respect) :
    NothingIsTrue V ↔ ¬ SomethingIsTrue V :=
  not_exists.symm

/-- Classical reasoning in one direction. -/
theorem dialetheism_iff_not_nonContradiction (V : Vocabulary World Thing Content Respect) :
    Dialetheism V ↔ ¬ NonContradiction V := by
  constructor
  · rintro ⟨p, hp⟩ h
    exact h p hp
  · intro h
    exact Classical.byContradiction fun hn => h fun p hp => hn ⟨p, hp⟩

/-- Classical reasoning in one direction. -/
theorem someGap_iff_not_bivalence (V : Vocabulary World Thing Content Respect) :
    SomeGap V ↔ ¬ Bivalence V := by
  constructor
  · rintro ⟨p, hm, ht, hf⟩ h
    exact (h p hm).elim ht hf
  · intro h
    exact Classical.byContradiction fun hn => h fun p hm =>
      Classical.byContradiction fun hno =>
        hn ⟨p, hm, fun ht => hno (Or.inl ht), fun hf => hno (Or.inr hf)⟩

theorem nothingExists_iff (V : Vocabulary World Thing Content Respect) :
    NothingExists V ↔ ¬ SomethingExists V :=
  not_exists.symm

/-- Under the premise `ExistenceFactsTrue`; classical reasoning in one
direction. -/
theorem noContingentExistence_iff (V : Vocabulary World Thing Content Respect)
    (hE : ExistenceFactsTrue V) :
    NoContingentExistence V ↔ ¬ SomeContingentExistence V := by
  constructor
  · rintro h ⟨x, ht, v, hv, hn⟩
    exact hn (hE v x (h x (V.existsAt_of_trueAt_existence _ x ht) v hv))
  · intro h x hx v hv
    exact Classical.byContradiction fun hn =>
      h ⟨x, hE _ x hx, v, hv, fun ht => hn (V.existsAt_of_trueAt_existence v x ht)⟩

theorem nothingChanges_iff (V : Vocabulary World Thing Content Respect) :
    NothingChanges V ↔ ¬ SomethingChanges V :=
  not_exists.symm

theorem nothingIsMoved_iff (V : Vocabulary World Thing Content Respect) :
    NothingIsMoved V ↔ ¬ SomethingIsMoved V := by
  simp only [NothingIsMoved, SomethingIsMoved, not_exists]

/-- The rival is the denial together with the claim that something exists. -/
theorem onlyNonConcreteExist_iff (V : Vocabulary World Thing Content Respect) :
    OnlyNonConcreteExist V ↔ SomethingExists V ∧ ¬ SomethingConcreteExists V :=
  ⟨fun ⟨he, h⟩ => ⟨he, fun ⟨x, hc, hx⟩ => h x hx hc⟩,
    fun ⟨he, h⟩ => ⟨he, fun x hx hc => h ⟨x, hc, hx⟩⟩⟩

theorem noReasons_iff (V : Vocabulary World Thing Content Respect) :
    NoReasons V ↔ ¬ ThereAreReasons V := by
  simp only [NoReasons, ThereAreReasons, not_exists]

theorem noFavouringReasons_iff (V : Vocabulary World Thing Content Respect) :
    NoFavouringReasons V ↔ ¬ ThereAreFavouringReasons V := by
  simp only [NoFavouringReasons, ThereAreFavouringReasons, not_exists]

theorem noNormativeReasons_iff_not (V : Vocabulary World Thing Content Respect) :
    NoNormativeReasons V ↔ ¬ ThereAreNormativeReasons V := by
  simp only [NoNormativeReasons, ThereAreNormativeReasons, not_exists]

/-- Classical reasoning in one direction. -/
theorem someMeaningfulNegationNotMeaningful_iff (V : Vocabulary World Thing Content Respect) :
    SomeMeaningfulNegationNotMeaningful V ↔ ¬ MeaningClosedUnderNegation V := by
  constructor
  · rintro ⟨p, hp, hn⟩ h
    exact hn (h p hp)
  · intro h
    exact Classical.byContradiction fun hn => h fun p hp =>
      Classical.byContradiction fun hneg => hn ⟨p, hp, hneg⟩

/-- Classical reasoning in one direction. -/
theorem ancestryGap_iff (V : Vocabulary World Thing Content Respect) :
    AncestryGap V ↔ ¬ ContingentExistenceHasAncestor V := by
  constructor
  · rintro ⟨x, hx, hn⟩ ha
    obtain ⟨y, hy, hor⟩ := ha x hx
    exact hor.elim (hn y hy).1 (hn y hy).2
  · intro h
    exact Classical.byContradiction fun hg => h fun x hx =>
      Classical.byContradiction fun hno =>
        hg ⟨x, hx, fun y hy =>
          ⟨fun hc => hno ⟨y, hy, Or.inl hc⟩, fun hc => hno ⟨y, hy, Or.inr hc⟩⟩⟩

end TruthCore.Floor
