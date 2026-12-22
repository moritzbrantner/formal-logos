# Designated actuality versus modal structure (#467)

Issue #467 asks whether bare modal semantics can tell an actual world from a
merely possible one, and what extra explanation a designation asks for. PR #619
delivered the complete-history contrastive slice, and #736 and #742 the
selection follow-ups. This note records the remaining Lean controls 1 to 4,
the omission control for the designation and the fork. Analyst formulation,
attribution deferred; no premise is used or established.

Certificate: `TruthCore.Results.Modal.PointedActuality.controls`, the statement
`PointedActuality.Certificate` (result `0d6e7c39`). Vocabulary:
`TruthCore/Modal/PointedActuality.lean`.

## Vocabulary

A *pointed model* is the Kripke frame and valuation of `TruthCore.Modal.Kripke`
(its unpointed data) with one designated world, read as actual. The designation
is semantic input. Nothing in the structure selects, causes or explains it.
Accessibility is supplied: it is not causal selection, it is not shown to be real
possibility, and nothing travels between worlds. A model shows a bundle
satisfiable, not metaphysically possible.

## Results

1. **Invariance and nondefinability (control 1).** A valuation-preserving frame
   automorphism preserves the truth of every formula of `Formula` (`holds_iff`,
   by induction on formulas). So no formula is true at exactly a world the
   automorphism moves (`not_definable`). In the twin model (two worlds,
   universal access, one atom true at both) no formula defines either world.
   Through #1397's `Fission1397.no_choice` no selection function from frame and
   valuation that commutes with relabelling the worlds picks one of them
   (`no_equivariant_choice`). Picking out one twin needs a name, an indexical or
   an actuality operator, which `Formula` lacks.
2. **Three notions and the omission control (control 2).** The twin models
   designating `true` and `false` share frame and valuation and make the same
   formulas true at the designated world. In the asymmetric model (the atom true
   at `true` only) the two designations share frame and valuation, and truth of
   the atom at the designated world differs. Possibility of the atom from the
   designated world and its truth at every world agree. So the unpointed data do
   not fix which world is actual: the designation is a separate input. Dropping
   it drops the fact that settles actual truth.
3. **Explanatory assignments (control 3).** A relation E, read 'this world rather
   than that one', varies on one frame. The pointer (`true` rather than `false`)
   selects `true`. The empty relation leaves it brute. The relation read off the
   valuation selects `true` in the asymmetric model and not in the twin one. So
   E is not fixed by accessibility. An E invariant under an automorphism that
   swaps a and b does not favour a over b without favouring b over a
   (`invariant_not_contrastive`).
4. **Observer question versus selection demand (control 4).** With the identity
   observation map, 'why do I observe this history?' has the indexical answer
   at every designation alike. On the same frame and valuation, a selection fact
   true of `true` only meets the metaphysical selection demand at `true`. The
   empty selection fact meets it nowhere: that is the reading of a theory on
   which the demand is ill-posed. The epistemic answer does not settle which.

## The fork

For a designated world a and a standard E, `Fork` has three branches: no
accessible rival (`NoRival`, #1049's `IdentitySuccessors` at the designation a),
every rival contrastively favoured against (`Selected`), or some rival not
(`Brute`, relative to E only). Coverage (`fork_coverage`) and pairwise exclusion
(`fork_exclusive`) follow from classical logic and the definitions alone. That
trichotomy is no discovery.

The discriminating bridge is `symmetric_rival_brute`. Suppose an automorphism
swaps the designated world with an accessible twin. Then every standard
invariant under it falls in the brute branch. Each branch is occupied:

- the no-rival branch on one world accessing only itself;
- the selection branch by the pointer, which is not invariant, and by the
  valuation-read relation in the asymmetric model;
- the brute branch by every invariant standard on the twin.

So whether the selection branch is open to a standard fixed by frame and
valuation turns on whether the designated world has a qualitatively
indiscernible accessible twin. With a twin, selection needs an input beyond the
unpointed data, such as the designation itself or a primitive that names a
world. Without one, a valuation-read relation can discriminate, but formal
discrimination is not adequacy: as #736 found, an actuality marker also passes.

## Placement

The result `tests` the contingent-proposition PSR (5a07cebc). In the twin model
every formula has the same truth value at both worlds. So no proposition of the
language is contingent there, and the principle is not even asked why this twin
rather than the other. Posing that question needs a fact that names a world.
Answering it contrastively needs a standard that is not invariant under the
swap. This separates the twin contrast from the principle's scope. It is no
evidence against the principle, whose explanation relation is supplied and need
be neither contrastive nor invariant.

## Reuse

- **`Automorphism`.** Not `Fission1397.Equivariant`, which is a property of a
  selection function; that one is reused through `no_choice`. Not the world maps
  of `MirrorCollapse`, which reverse handedness instead of preserving the
  valuation. Not `TimeSymmetricGiving`'s order automorphisms of time.
- **`Contrastive`.** Not `ActualWorldGap.ContrastiveClosure` (#751), which asks
  for reasons for each fact true at a and false at b. On the twin there is no
  such fact in the modal language, so that closure holds vacuously for formula
  facts; the twin question lies outside it.
- **`NoRival`.** It is `DesignatedValidity.IdentitySuccessors` at one
  designation, not a new frame condition.
- **The designation.** It is the single-designation case of #1049's designation
  policies, with no two-index content.

## Open philosophical assumptions

- That worlds are individuated beyond their qualitative profile, so that a
  qualitatively indiscernible twin is a different world (haecceitism about
  worlds). An anti-haecceitist identifies the twins, and the twin question
  lapses.
- That the propositional modal language is the relevant one. A language with an
  actuality operator or world names defines the designated world by fiat. The
  question then moves to why that name refers.
- That a contrastive explanation must favour the actual world over each rival.
  A non-contrastive explanation, such as a probabilistic or non-necessitating
  account, is not tested here.
- That invariance under automorphisms marks what frame and valuation fix. This
  is used one automorphism at a time; no claim is made that every invariant
  relation is definable.
- That accessibility represents real possibility. It is supplied, and the
  no-rival branch is relative to it.
- Whether the demand for a selection fact is well-posed is left open; both
  readings are modelled.
