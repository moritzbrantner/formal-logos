module

public import TruthCore.Explanation.TruthmakerTheories
public import TruthCore.Causality.BruteFoundationBoundary
public import TruthCore.Causality.NecessarilyUnderived

/-!
# Three matched truthmaker accounts of one necessary concrete-existential fact (#485)

An analyst-defined comparison, not a sourced argument. One fixed interpretation
(two worlds, one candidate roster, one existence pattern, one rigid concreteness
predicate, one fact `some` read "some concrete individual exists") carries three
making relations for that same fact:

* a **local** account: the contingent concretum existing at each world makes the
  fact true there;
* a **uniform law** account: one necessarily existing nonconcrete candidate
  (`law`) makes the fact true at every world. Here the law is a *bearer*, a member
  of the roster that exists at every world, not the law-fact of
  `DisjunctionGround.lawGround`; a law-fact is no bearer, and in `lawGround` no
  world-immanent making relation has a uniform maker (`TheoryMap`, last clause). Its existence uses `Ontic.ExistsAt` for a candidate
  that is not concrete;
* a **uniform concrete** account: one necessarily existing concretum (`g`) makes
  the fact true at every world.

The making relation is the existing primitive `TruthmakerTheories.Making`, with its
soundness, coverage, necessitation, uniformity and `ConcreteMaker` conditions reused
unchanged. Nothing here is causation: every model has the empty `Causes` relation.

The general results say where each account puts the necessity of the fact. On the
local account, given truth soundness and coverage of that one fact, having a maker
at every accessible world is equivalent to the fact's necessity: the account
restates the necessity as a maker at each world. On a uniform account, one actual
making fact, maker necessitation and the maker's necessary existence give the
fact's necessity: the necessity moves to one bearer's necessary existence, which the
account leaves unexplained. The adapter: `NecessaryConcreteAt` holds for the profile
read off the arena when there is a world-immanent uniform maker, every maker (by the
global `ConcreteMaker` policy) falls under a rigid concreteness predicate, and the
selected world accesses itself. The proof uses only that the uniform maker is
concrete, so the policy is stronger than needed.

The models certify satisfiability of encoded bundles. They are not claims that the
interpretation is metaphysically possible. See `docs/notes/disjunction-ground-485.md`.
-/

@[expose] public section

namespace TruthCore.Explanation.MatchedMakers

open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.TruthmakerTheories
open TruthCore.Explanation.StoppingPoints (NecessaryFact)
open TruthCore.German.Kant.CosmologicalInference
open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)

/-- The roster: two concreta `a` and `b`, a nonconcrete candidate `law`, and a
concretum `g`. Candidates are rigid: the same Lean value at every world. -/
inductive Cand | a | b | law | g
  deriving DecidableEq

/-- Facts: each candidate's existence, and `some`, true where some concrete
candidate exists. -/
inductive MFact | exist (x : Cand) | some

/-- Rigid concreteness: `a`, `b` and `g` are concrete, `law` is not. A stipulated
classification of these finite candidates, not an analysis of concreteness. -/
def isConcrete : Cand → Prop
  | .a => True
  | .b => True
  | .law => False
  | .g => True

/-- The full existence pattern: `a` only at world `false`, `b` only at world `true`,
`law` and `g` at both. -/
def fullExists (w : Bool) : Cand → Prop
  | .a => w = false
  | .b => w = true
  | .law => True
  | .g => True

/-- The same pattern with `g` deleted: `g` exists at no world. -/
def prunedExists (w : Bool) : Cand → Prop
  | .a => w = false
  | .b => w = true
  | .law => True
  | .g => False

/-- An arena over the roster with the given access and existence. Existence facts
hold where their candidate exists, `some` holds where a concrete candidate exists,
there is no causation, and no fact-to-fact reason (`explains` is empty: the making
relations below carry the comparison). -/
def mkArena (access : Bool → Bool → Prop) (ex : Bool → Cand → Prop) :
    Arena Bool Cand MFact where
  ontic := { frame := ⟨access⟩, ExistsAt := ex, Causes := fun _ _ _ => False }
  holds := fun w f => match f with
    | .exist x => ex w x
    | .some => ∃ x, isConcrete x ∧ ex w x
  exist := .exist
  explains := fun _ _ _ => False
  conjunct := fun g f => g = f

/-- The fixed interpretation of the comparison: both worlds see both. -/
def full : Arena Bool Cand MFact := mkArena everywhere fullExists

/-- The fixed interpretation without `g`. -/
def pruned : Arena Bool Cand MFact := mkArena everywhere prunedExists

/-- `pruned`, except that world `false` does not see itself: every world sees only
world `true`. -/
def unseen : Arena Bool Cand MFact := mkArena (fun _ v => v = true) prunedExists

/-- The local account: at world `false` the concretum `a` makes `some` true, at
world `true` the concretum `b`. -/
def alternatingMaking : Making Bool Cand MFact := fun w x f =>
  f = .some ∧ ((x = .a ∧ w = false) ∨ (x = .b ∧ w = true))

/-- The uniform lawlike account: the nonconcrete `law` makes `some` true at every
world. -/
def lawMaking : Making Bool Cand MFact := fun _ x f => f = .some ∧ x = .law

/-- The uniform concrete account: the concretum `g` makes `some` true at every
world. -/
def concreteMaking : Making Bool Cand MFact := fun _ x f => f = .some ∧ x = .g

/-- The profile of `BruteFoundationBoundary` read off an arena: its ontic part, the
rigid concreteness predicate, and a supplied grounding relation. -/
abbrev profile (A : Arena Bool Cand MFact) (gr : Bool → Cand → Cand → Prop) :
    Profile Bool Cand :=
  { ontic := A.ontic, concrete := isConcrete, grounds := gr }

/-- The matched comparison, the relocation results and the adapter controls.

General results:
1. **Local relocation.** Given truth soundness and coverage of the one fact `d`,
   a maker of `d` at every accessible world is equivalent to necessity of `d`.
2. **Uniform relocation.** One making fact at the selected world, maker
   necessitation and necessary existence of that maker give necessity of `d`.

Matched comparison in `full` (one interpretation, three making relations of the
same fact `some`): each account is sound, covers `some` and necessitates it; `some`
is necessary and holds exactly where a concrete candidate exists. The local account
has makers at every world, no uniform maker, and no maker at world `false` that
exists necessarily. The law account is uniform with a necessary maker and fails
`ConcreteMaker`. The concrete account is uniform, `ConcreteMaker` and world-immanent.
The profile read off `full` has a necessary concretum (`g`) for every grounding
relation, independently of the making relation: the comparison in `full` is between
making relations, not ontologies.

Deleting `g` (`pruned`): the local and law accounts keep soundness, coverage,
necessitation and necessity of `some`, and no profile has a necessary concretum.

Adapter controls, each keeping the other three adapter premises and failing
`NecessaryConcreteAt` at world `false`: `alternatingMaking` in `pruned` drops uniformity,
`lawMaking` in `pruned` drops `ConcreteMaker`, `concreteMaking` in `pruned` drops
world immanence, `alternatingMaking` in `unseen` drops self-access. With `concreteMaking`
in `full`, which satisfies all four, these show that no one of the four adapter
premises can be dropped, given the other three, in these finite interpretations.
They do not show that none can be weakened. -/
def MatchedMap : Prop :=
  -- 1. local relocation
  (∀ (W B F : Type) (A : Arena W B F) (M : Making W B F) (a : W) (d : F),
    TruthSound A M → Covers A M (· = d) →
      (LocalMaker A M a d ↔ NecessaryFact A a d)) ∧
  -- 2. uniform relocation
  (∀ (W B F : Type) (A : Arena W B F) (M : Making W B F) (a : W) (b : B) (d : F),
    M a b d → MakerNecessitation A M → NecessaryAt A.ontic a b →
      NecessaryFact A a d) ∧
  -- the shared fact of the comparison
  (Access full false false ∧ NecessaryFact full false .some ∧
    (∀ v, full.holds v .some ↔ ∃ x, isConcrete x ∧ full.ontic.ExistsAt v x)) ∧
  -- the local account
  (Restricted full alternatingMaking (· = .some) ∧ MakerNecessitation full alternatingMaking ∧
    LocalMaker full alternatingMaking false .some ∧
    ¬ UniformMaker full alternatingMaking false .some ∧
    (∀ x, alternatingMaking false x .some → ¬ NecessaryAt full.ontic false x)) ∧
  -- the uniform lawlike account
  (Restricted full lawMaking (· = .some) ∧ MakerNecessitation full lawMaking ∧
    UniformMaker full lawMaking false .some ∧ NecessaryAt full.ontic false .law ∧
    ¬ ConcreteMaker lawMaking (fun _ x => isConcrete x)) ∧
  -- the uniform concrete account
  (Restricted full concreteMaking (· = .some) ∧ MakerNecessitation full concreteMaking ∧
    UniformMaker full concreteMaking false .some ∧
    ConcreteMaker concreteMaking (fun _ x => isConcrete x) ∧
    (∀ gr, NecessaryConcreteAt (profile full gr) false)) ∧
  -- without `g`, the local and lawlike accounts keep everything but a necessary concretum
  (Access pruned false false ∧ NecessaryFact pruned false .some ∧
    (∀ v, pruned.holds v .some ↔ ∃ x, isConcrete x ∧ pruned.ontic.ExistsAt v x) ∧
    Restricted pruned alternatingMaking (· = .some) ∧ MakerNecessitation pruned alternatingMaking ∧
    Restricted pruned lawMaking (· = .some) ∧ MakerNecessitation pruned lawMaking ∧
    (∀ gr, ¬ NecessaryConcreteAt (profile pruned gr) false)) ∧
  -- drop uniformity
  (WorldImmanent pruned alternatingMaking ∧ ConcreteMaker alternatingMaking (fun _ x => isConcrete x) ∧
    Access pruned false false ∧ ¬ UniformMaker pruned alternatingMaking false .some) ∧
  -- drop ConcreteMaker
  (WorldImmanent pruned lawMaking ∧ ¬ ConcreteMaker lawMaking (fun _ x => isConcrete x) ∧
    Access pruned false false ∧ UniformMaker pruned lawMaking false .some) ∧
  -- drop world immanence
  (¬ WorldImmanent pruned concreteMaking ∧
    ConcreteMaker concreteMaking (fun _ x => isConcrete x) ∧
    Access pruned false false ∧ UniformMaker pruned concreteMaking false .some) ∧
  -- drop self-access
  (WorldImmanent unseen alternatingMaking ∧ ConcreteMaker alternatingMaking (fun _ x => isConcrete x) ∧
    ¬ Access unseen false false ∧ UniformMaker unseen alternatingMaking false .some ∧
    (∀ gr, ¬ NecessaryConcreteAt (profile unseen gr) false))

end TruthCore.Explanation.MatchedMakers
