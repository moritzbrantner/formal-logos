# Which actualities have to recur for two roots to match?

Analyst comparison for #143. Attribution deferred.
[Definitions](../../TruthCore/Causality/RootRange.lean) ·
[Proofs](../../TruthCore/Results/Causality/RootRange/Solution.lean) ·
[Application](../../TruthCore/Results/Causality/RootRange/Applications.lean) ·
[Attempt](../../corpus/attempts/ae87cc60-51b8-46a1-b152-f32b2cfe7bc3.json).

## From supply to comparison

A fixed list of respects can be used to compare worlds even if they
have no individual in common. Is hearing, for example, actual in
anyone there? This is a question about a respect taken in one sense
throughout. Whether hearing in a recipient and its alleged eminent
possession by a source should count as the same actuality is open.

Result `72f779fc` derives the matching premise `c85f8d26` of the
[individuation argument](root-individuation.md). It uses three inputs.

- Each root here has every actuality represented here. Each accessible
  world has at least one root with every actuality represented there
  (`7e88ac5b`). The argument for a necessary individual also needs an
  actual root here.
- At each root the respects in which it is actual agree exactly with
  the proposed constitutive content of its essence (`2a0dcffd`).
- At each accessible world, the respects in which *someone* is actual
  are exactly those in which someone is actual here (`d86cc834`).
  The witnesses can vary with both the world and the respect.

A perfect root has an actuality precisely when someone in its world
has it. Compare the two sets of respects using the last premise,
then read the result as agreement of content using the second.
The converse `3f5b6c59` assumes a perfect root here and perfection of
every accessible world's roots, so it applies to whichever match is
given. Under that same agreement between content and actuality, a
match then forces the two worlds to realize exactly the same respects.
These implications use no axioms. Their hypotheses differ in the
scope of perfection.

In `fromSupply` the [common-source proof](source-grades.md) provides
perfection by `SourceGrades.perfectAt` separately here and at each
accessible world. It takes root existence, the act and grounding
bridges, composition, connectivity, joining, actuality through being
and preexistence at each of those worlds. The comparison uses a
single global assignment of nature. Only the act and cause fields
and the esse respect of the local profiles are used. Matching then
yields necessary existence of an actual root by
`RootIndividuation.necessary` given an injective basis of identity,
coincidence of that basis with nature at roots and the separation
of natures by the compared features. No grade or retention rule
enters the application. Neither proof identifies the source as God.

## What changes in disjoint populations?

Result `0b70f0e0` keeps the two singleton populations of
`RetainedGround.Model.swap`. In each world its only individual is
the perfect root. Both have esse. Content always agrees with local
actuality. The natures are distinct. Neither individual exists
throughout.

| Further act | Same respects and matching roots | Agreement distinguishes natures |
| --- | --- | --- |
| Both roots have it | Yes | No |
| Only the first has it | No | Yes, since no match reaches the second |

The first row gives a direct reason to keep the separation premise.
The second shows why separation alone cannot supply a match. The
automatic omission search could not handle the function from worlds
to profiles. The models are checked directly. Their assignments of
nature and content are stipulations.

## Provisional judgment

The best case for an invariant range concerns changes in recipients
where the source retains a power whether or not it exercises it.
A power to confer an act could persist when a particular recipient
does not. This makes the range premise intelligible for a specified
family of changes, conditional on whether that power counts as having
the relevant actuality. Appealing to the very same enduring source to
establish invariance across all possibilities would assume the point
at issue.

The strongest difficulty for the second premise is the distinction
between what a bearer is and what it happens to do. Changing which
of several available powers is exercised changes what the
individual is doing while the powers that constitute its capacity can
be held fixed in the description. If the list includes such exercises,
transferring every actual item to the content of essence loses this
distinction. Restricting the list to intrinsic capacities helps only
if differences between whole natures show up in those capacities.
The [copy tests](root-individuation.md) show exactly where that claim
would be used. I give this comparison weight as a test of the
individuation proposal. It gives no independent reason to prefer a
necessary root to primitively distinct roots. Reopen with evidence
that the power itself, as distinct from the occasion of its exercise,
has to recur and that two distinct source natures would have to
differ in at least one such power.
