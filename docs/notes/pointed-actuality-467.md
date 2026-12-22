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
   (`no_equivariant_choice`). `Formula` cannot pick out one twin. A language
   with a name for the world or an actuality operator could; nothing here shows
   that only such additions would, and a bare 'here' operator, which holds at
   every world, would not. In the asymmetric model the atom does define `true`,
   so nondefinability is not a feature of every model.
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
   empty selection fact meets it nowhere. That fits a theory on which the demand
   is ill-posed, and equally one on which the demand stands and nothing meets
   it; the model does not tell these apart. The epistemic answer settles none
   of the three. This control is thin: `ObserverAnswered id` holds by
   definition, the selection fact is an unconnected predicate, and a "history"
   here is a bare world, not one of #440's temporal histories.

## The fork

For a designated world a and a standard E, `Fork` has three branches: no
accessible rival (`NoRival`, #1049's `IdentitySuccessors` at the designation a),
every rival contrastively favoured against (`Selected`), or some rival not
(`Brute`, relative to E only). Coverage (`fork_coverage`) and pairwise exclusion
(`fork_exclusive`) follow from classical logic and the definitions alone. That
trichotomy is no discovery. Both theorems are part of the certificate.

The discriminating bridge is `symmetric_rival_brute`. Suppose an automorphism
swaps the designated world with an accessible twin. Then every standard
invariant under it falls in the brute branch. Each branch is occupied:

- the no-rival branch on one world accessing only itself;
- the selection branch by the pointer, which is not invariant, and by the
  valuation-read relation in the asymmetric model;
- the brute branch by every invariant standard on the twin.

So when an automorphism swaps the designated world with an accessible twin,
the selection branch is closed to every standard invariant under it, and
selection needs an input beyond the unpointed data, such as the designation
itself or a primitive that names a world. The bridge needs the swap, not just a
twin. On a directed three-cycle with one atom holding everywhere, every world
has indiscernible accessible twins and no formula defines any world, yet the
access relation itself is an invariant standard that puts every designated
world in the selection branch. (The reviewer checked this outside the
certificate; it is not part of it.) Without any twin, a valuation-read relation
can discriminate, as in the asymmetric model, but formal discrimination is not
adequacy: as #736 found, an actuality marker also passes.

## Placement

The result `tests` the contingent-proposition PSR (5a07cebc), as a diagnostic
with an OPEN bridge. No Lean here builds an `Arena` or mentions `ContingentPSR`,
whose facts are those of an arena, not modal formulas. If the formulas of the
language are read as the facts, the twin model has no contingent fact, because
every formula has the same value at both worlds, and the principle would not ask
why this twin rather than the other. If a fact that names a world is admitted,
as the haecceitist assumption below allows, that fact is contingent and the
principle does ask. An answer by a contrastive standard invariant under the swap
is then excluded by `symmetric_rival_brute`, if the arena's explanation relation
is read as such a standard. Which reading the principle takes is not settled
here. This is no evidence against the principle, whose explanation relation is
supplied and need be neither contrastive nor invariant.

## Reuse

- **`Automorphism`.** Not `Fission1397.Equivariant`, which is a property of a
  selection function; that one is reused through `no_choice`. Not the world maps
  of `MirrorCollapse`, which reverse handedness instead of preserving the
  valuation. Not `TimeSymmetricGiving`'s order automorphisms of time.
- **`Contrastive`.** Not `ActualWorldGap.ContrastiveClosure` (#751), which asks
  for reasons for each fact true at a and false at b. If formulas are read as
  the facts, the twin has no such fact and the closure has nothing to ask; no
  Lean relates the two.
- **`not_definable` and #736.** `HistorySelection.Certificate` clause 2 has the
  same shape on a different carrier: when an accessible rival with a different
  history shares the whole vector of admitted reason truths, no proposition
  fixed by that vector selects. Here the carrier is a Kripke model and the
  invariance comes from an automorphism, not from a shared evidence vector, and
  the rival may share every qualitative feature. No lemma relates the two.
- **`no_equivariant_choice`.** It applies #1397's `no_choice` directly, which
  is itself proved from a fixed-point lemma of #1397's import. #1397's `VerdictInvariant` is the
  analogous invariance of a verdict across contexts, for bearers rather than
  worlds.
- **`NoRival`.** It is `DesignatedValidity.IdentitySuccessors` at one
  designation, not a new frame condition.
- **The designation.** It corresponds to #1049's designation policies with one
  designated world and no two-index content; no lemma relates the two.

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
- That the rivals that matter are the accessible ones. `Selected` and `Brute`
  look only at worlds the designated world accesses; a world it does not access
  is no rival here.
- That the symmetry is an exchange. The bridge `symmetric_rival_brute` needs an
  automorphism sending the designated world to an accessible twin and back; a
  cyclic symmetry is not covered and can leave the selection branch open.
- That accessibility represents real possibility. It is supplied, and the
  no-rival branch is relative to it.
- Whether the demand for a selection fact is well-posed is left open; both
  readings are modelled.
