# Can the same root survive additions and removals?

Analyst argument for #143, 2026-12-12. Attribution deferred.
[Conditions](../../TruthCore/Causality/PopulationPaths.lean) ·
[Proofs](../../TruthCore/Results/Causality/PopulationPaths/Solution.lean) ·
[Records](../../specs/population-paths.toml) ·
[Attempt](../../corpus/attempts/b6a7416a-97fe-4a96-a639-e87bc6f4db3d.json).

## Conditional result

Keep numerical identity, the criterion of concreteness and the meaning
of an actual concrete root fixed as in [root coexistence](root-coexistence.md).
A root is concrete, exists at the world of evaluation and has no concrete
ground of its existence among those present there. We compare only
alternatives accessible from one base. The following assumptions suffice.

* The base accesses itself (`2b20b5af`).
* Each accessible world has exactly one such root (`26d6b671`).
* Any two accessible worlds can be joined by a finite sequence of
  accessible worlds. At each step one concrete population contains the
  other (`10e44618`, applied to `ConcretePresence`).
* A root of the smaller population remains a root of the larger one
  (`3fe4673c`). Equal populations count both ways.

The edge in `SourceForest.WeaklyConnected` here means inclusion. The
nodes are worlds. No claim is made about their accessibility to one
another, or about a causal path. `RootPanel.present` instead tracks
members of a specified set of actual roots. `Reflected` (`bba0b10d`)
compares a smaller population only with the base. The last assumption
extends that comparison to arbitrary accessible pairs.

For a downward step, the smaller population has a root. It is also
a root in the larger population, so uniqueness there identifies it
with the one we started with. Thus `along` preserves root status in
either direction on each component. Reflexivity puts the actual root on
the graph. Connectivity makes it a root throughout. The equivalence
`5106ed8f` now gives stability (`087af5bd`) and possible coexistence
(`601e27e7`). Applying `9cef874e` with these and actual existence from
local existence gives `d516423a` (`d3654fe1`). These are consequences
of the same argument. The route itself uses no classical axioms. The
controls use classical Lean.

For this route take `10e44618` directly. Expanding it via `3e2fd212`
would bring joint absence back into the argument. Likewise take
`3fe4673c` directly. Deriving it from stability and then recovering
stability adds no warrant. The restriction of stability to inclusions
(`8f32831f`) is a single-application transcription. The earlier options
stay available.

## What paths allow

Joint absence (`09e9333a`) gives a two-step path via a common
subpopulation (`3e2fd212`). The converse fails. In `growth` the
accessible populations are {r,a}, {r,a,b} and {r,b}, with the first
actual. The middle population connects the other two. The individual r
grounds all the others present. Removing a forces b to arrive, so
subtraction (`022a9a8e`) fails, as does the common subpopulation premise
of [the compactness argument](compact-suppliers.md). This comparison
concerns the premises about populations. The [finite list](root-panel.md)
route can dispense with uniqueness.

Paths also permit pairs with no common extension.
[`bySteps`](../../TruthCore/Results/Causality/PopulationPaths/Applications.lean)
checks an infinite family with root zero. Each population contains
zero, one positive integer and optionally its immediate successor.
One can add the successor and drop the earlier integer. The populations
{0,1} and {0,3} have neither an accessible common subpopulation nor an
accessible common extension. They are connected through {0,1,2},
{0,2} and {0,2,3}.

## A necessary root with changing suppliers

[`alternatingPaths`](../../TruthCore/Results/Causality/PopulationPaths/Applications.lean)
applies the path argument to the [fork](retained-ground.md) of
`f7951d0f`. The source and recipient exist throughout. Both intermediaries
exist here and each can be the sole intermediary elsewhere. The three
populations are connected through the actual one. The recipient has a
concrete ground at each world, yet neither of its actual grounds exists
throughout. Thus `NecessarySupply` (`fd70e443`) fails even though
`PopulationPaths.necessary` gives a necessary actual root.

For these same populations the [rules for actual grounds](population-requirements.md)
satisfy soundness and survival. Directedness, thinning and joint absence
fail (`44435c11`). The path proof uses none of those three conditions.
Checking local uniqueness and upward persistence in this table already
identifies the same source at every world. This application illustrates
the distinction between a root and an immediate supplier. It adds no
independent evidence for the source's necessity.

## The disconnected rival

The model checks in `7b076d9f` use universal accessibility except
in `emptyHere`. All candidates are concrete and the separate ontic
cause field is empty. The grounding tables restrict fixed edges to
those with both endpoints present. For the same two populations
{r,a} and {r,b}, inclusion compares each world only with itself.

| Grounding | Consequence |
| --- | --- |
| a supplies r here and b supplies r there | Each root stays a root wherever it exists, since each occurs once. The same recipient persists. The two roots never coexist and neither exists throughout. |
| r supplies a here and b there | A single root throughout, despite disconnection. |
| r supplies a here and b supplies r there | Upward persistence holds trivially. Stability fails as r acquires a ground. |

Thus stability (`3325b2bb`) strictly implies upward persistence in
general (`8f32831f` and the last row). Under reflexivity, local
uniqueness with existence and connectivity they are equivalent.
In the first row `recipient` checks overlap (`0c641ea9`) and failure
of [retention](retained-ground.md) (`2c8359f1`). That failure matters
because an actual supplier need only survive to satisfy retention,
even if it ceases to supply.

Base reflection follows from upward persistence with reflexivity
(`reflected`). Its insufficiency shows up with two singletons and
their union. At the union one grounds the other. Start from the
singleton of the ground. Only this world has no newcomer, so reflection
back to it holds. The other singleton has its own root, which loses
that status at the union. With the grounding edge removed, upward
persistence holds but the union lacks uniqueness. Finally `emptyHere`
has a unique root at its sole accessible world and none at the
inaccessible base. The automated omission search could not handle
the subtype of successors. These interpretations test consequence only.

## Provisional assessment

The path argument has a positive rationale when several
additions are compatible but some addition must be present. Being
able to add before removing then explains why local alternatives can
be connected. It does little to show that **all** alternatives are
connected. The replacement account has a reason internal to the same
local assumptions for denying a common extension. If two distinct
roots survive additions as roots, a joint extension violates local
uniqueness. Removing the sole supplier first would instead leave the
recipient without the supply this account takes to be indispensable.
Even intermediate populations offer no passage between distinct
roots under the assumptions of `along`. This explains the rival's
cost if different occupants are admitted. It gives no independent
evidence that they are possible or that the recipient would remain
the same through replacement.

I favor reflexivity for a range meant to include all metaphysical
possibilities, given that actuality is possible. The local argument
for [uniqueness and stability](root-coexistence.md) has force if
absence of a concrete existential ground expresses the bearer's nature
and no two bearers with that nature can coexist. It still needs a
reason to expect at least one such bearer in each alternative.
An accidental lack of a supplier, as in the singleton example,
would give no such warrant. Ordinary changes of service providers
support the distinction between role and occupant. They leave the
extension to supplying existence open because the recipient already
exists independently of that ordinary service.

I find the choice between a common root and replacement underdetermined
at this scope. I would favor a common root given independent reasons
that alternatives with different populations can be connected
by admissible additions and removals, with a reason for root status to
survive each inclusion. Evidence that one particular origin fixes the
recipient's identity would weaken the exchange rival, while leaving
complete replacement open. Neither a necessary actual root nor its
persistence as root identifies it as God.
