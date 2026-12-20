# Does an existence fact pick out the same individual?

Analyst formulations for #143, attribution deferred.
[Attempt](../../corpus/attempts/2a2c765c-ba0d-4b86-9272-cdcc1d1525ee.json),
[definitions](../../TruthCore/Explanation/ExistenceDesignation.lean) and
[proofs](../../TruthCore/Results/Explanation/ExistenceDesignation/Solution.lean).

**Use a distinct tag for each individual and evaluate it against that
individual's presence at the world in question.** This makes
[agreement at every world](../../corpus/statements/dfee0762-9fc0-401b-bdec-11e74a3763d6.json)
a warranted choice of representation for the question “Does this
individual exist?” It leaves the population, the frame and the reasons
for existence to be investigated. For an inherited table of facts we
need to test whether its designations give those same answers.

## What the choice buys

In `designation` (`f0766ee7`), add an `ExistenceFact.fact x` for each
individual alongside the original facts. The evaluator consults the
population at each world, even for an individual absent here.
Individuals that always coexist still have distinct tags. The
construction works on *every* profile, even one with an empty world.
It permits any proposed reason relation. The investigator can inspect
the evaluator without knowing which individuals actually exist.

Now translate each tag to the old designated fact and leave other
facts alone. The translation preserves and reflects truth at every
world exactly under `dfee0762`. This equivalence gives a test for
substitution. Taking safe substitution for granted would simply assume
what needs checking. Classically, denying `dfee0762` means there is a
world and an individual for which the designation either reports
presence incorrectly or misses a presence. Either error changes the
answer to the question asked. The construction avoids both by direct
evaluation. It gives no general reason to trust the old table.

The same test distinguishes truth from explanatory content. On an
`arenaOn` profile, keeping just the old arrows preserves every old truth
and every old link. No path of reasons reaches a tag. With a contingent
tag this defeats the [ancestry premise](existence-ancestry.md) outright.
A second convention treats the tag and old fact interchangeably as
endpoints of every reason link. Projection and lifting through the old
intermediate facts then preserve and reflect paths between designations.
This path result holds even with inaccurate old answers. Equally,
agreement in truth alone cannot justify copying the links. A reason
for a description that happens to pick out a bearer may concern the
description instead of what makes the bearer exist. The two treatments
of the very same tags show why an account of the particular reasons
is needed.

## How much agreement does the root proof need?

For [transmission from sources](contribution-descent.md), keep
determination `e3912d37`, ancestry `a96fb7a4` and a contingent existence
fact `ef6ba28b`. Keep the support path premise `2aa97789` for the
actual root. Replace agreement by
[correct positive answers](../../corpus/statements/4db4ef5c-d0ea-4ada-b3f1-3285f43f5785.json)
here and at all accessible worlds. Agreement gives this direction
(`05fa2ed1`). The reverse fails even with every other premise in place.

Results `1777ea96` and `6c890575` use `ContributionDescent.sourceOnPath`
on a temporary population read from the designated facts. This changes
neither the graph nor which facts hold. Its source is concrete and its
existence fact holds here and throughout the accessible worlds. Correct
positive answers suffice to transfer this same individual back to the
original population. Test for actual concrete grounds **there**. Any
such support would give an incoming arrow at the source. These are
conditional routes to `b19ffd92` and `d516423a`. The usual classical step
in the source theorem remains. In contrast,
`ContingentPSRProjection.ExistenceTruthPreservedAt` starts with an
existing individual and needs the opposite direction here.

The [worked application](../../TruthCore/Results/Explanation/ExistenceDesignation/Applications.lean)
`mixedExample` takes the mixed profile from the transmission argument.
It gives each individual a tag and explicitly transfers arrows. The
equivalence of paths in `designation` preserves the graph used to test
determination. A path from tag 0 to tag 2 and a regress through every
successor from 2 onward coexist. All premises of `b647e4b1` hold
together, and it yields a necessary actual root. The assignment of
arrows does the work of connecting the tags to this argument.

## What observations leave open

In `checks` (`bb2e729e`) all natural numbers exist here and none exists
at the other, accessible world. Every fact holds here. Just facts 0 and
1 hold there. Keep the very same reasons, including the path 0 → 1 → 2
and the arrows from each successor to each number from 2 onward.

- Reading fact n as the existence of n gets every answer here right.
  Even factivity and all the remaining root premises hold. Support
  paths are vacuous since nobody is necessary. Fact 0 gives a false
  positive at the empty world. There is no necessary concrete
  individual and hence no necessary actual root.
- Read fact n + 2 as the existence of n. All answers here stay the
  same and agreement now holds everywhere. The contingent start and
  ancestry survive. Determination fails. The old source 0 has ceased
  to be a designated existence fact.
- In a separate profile everyone exists at both worlds. Restore the
  first designation and keep the same facts and reasons. Fact 2 now
  misses an existing individual at the second world. All positive
  answers are correct and the weaker proof gives an actual necessary
  root. Calling the bearer of fact 2 contingent would be a mistake.

## Provisional judgment on 2026-12-12

For the specified tags, I favor assent to `dfee0762` over denial and
suspension under a standard that prefers a known correct answer to
withholding and to error. The warrant is the public evaluation rule
and its invariance under variation of the population and reasons.
Insisting on observing all worlds would add nothing to checking how
the rule answers a question given a population. It would matter for
judging which populations are possible. Even complete agreement here
leaves both truth values open for a supplied designation. In that case
suspension remains defensible pending its rule of evaluation, a proof
of faithful translation, or a specific mismatch. A mismatch warrants
denial for that designation. A scheme designed to report only selected
presences may still suffice for the root inference. The omission case
shows the price of reading its contingent reports as contingent
individuals.

The next test is whether the specific paths claimed for the selected
contingent fact survive interpreting their endpoints as the existence
of those individuals. Give reasons that apply to that content, or
establish why replacing each endpoint preserves its explanatory role.
This burden applies equally to proposals with a root and to proposals
with an infinite regress. No choice of tags settles it.
