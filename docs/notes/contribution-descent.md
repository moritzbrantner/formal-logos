# What can a stage contribute while receiving other inputs?

Analyst formulations for #143, attribution deferred.
[Definitions and models](../../TruthCore/Explanation/ContributionDescent.lean),
[proofs](../../TruthCore/Results/Explanation/ContributionDescent/Solution.lean),
[attempt](../../corpus/attempts/1b134b04-4da0-4bb8-ad14-121c92e37d70.json).

**One finite path can suffice even if every contingent existence fact
also has an infinite regress of earlier existence facts.** The relevant
path starts at an individual whose existence has no earlier eligible
existence fact. An individual who contributes something else of its own
need not meet this condition.

## Test one contribution at a time

Fix the world w. Keep the [local descent](local-descent.md) meaning of
“earlier” as a nonempty path of admitted reasons between existence
facts. Form a graph on individuals with an arrow from y to x when y's
fact is earlier than x's and either y is concrete or y's fact is
contingent. This is the eligibility test of [ancestry](existence-ancestry.md)
(`a96fb7a4`). A **source** has no incoming arrow in this graph. An earlier
fact of a nonconcrete individual whose existence fact is necessary need
not give an arrow. A path through facts of other kinds still counts.

Mark an individual if a given contribution reaches it. Choose the
individuals that supply that contribution directly. The rule of
`Graph.transmission` says x is marked exactly when it supplies the
contribution directly or some marked y has an arrow to x. Solve this
equation simultaneously at every individual. All assignments here are
sets of marks. Changing the marks leaves the truth of every fact fixed.

For the existence argument, put the inputs at the graph sources.
`forced_iff_path` (included in `checks`, result `663d6bb6`) proves for
every graph that x is marked in every solution exactly when there is a
finite path from a source to x, allowing length zero. The least solution
gives such a path by `Graph.grounded_eq_lfp` and
`finiteGroundingHasSource`. Conversely, every solution includes the
source and each successive node. This uses the mathematical path
construction without identifying reasons with productive causes.

The open premise [`e3912d37`](../../corpus/statements/e3912d37-19c6-435e-a352-c7c638da4168.json)
requires that if any existence fact is contingent, some such fact
satisfies both conditions below.

- All existence facts earlier than it are true here, including any
  that fail the eligibility test.
- Its individual is marked in every solution with inputs at the sources.

Local descent `9429cd6e` implies this by `ofLocal` (`b512fc73`). Restrict
accessibility to the graph and apply `sourcePath_of_acc`. The first
profile below separates the converse. Hence the new premise is strictly
weaker at the same arena and world for the selected concrete predicate.

## The same witness through the argument

Assume `e3912d37`, some contingent existence fact `ef6ba28b`, ancestry
`a96fb7a4` and agreement of facts with existence in all worlds `dfee0762`.
A source cannot have a contingent existence fact, since ancestry would
give it an incoming arrow. Thus its path to the selected contingent
fact has at least one step. The first arrow makes its starting
individual eligible, hence concrete. Earlier truth and agreement give
its existence here. Classical logic and agreement give existence at
every accessible world, since absence would make its fact contingent.

This proves `b19ffd92` (`necessaryConcrete`, `02ea5861`). With the
[support path premise](producer-root.md) `2aa97789`, any actual concrete
ground of that individual would yield an incoming arrow from some
actual concrete ground. This proves `d516423a` (`actualRoot`, `b647e4b1`).
The helper `sourceOnPath` keeps the source on the path to the selected
fact. Nothing here rules out other roots or grounding at other worlds.
The attribute and naming premises remain open. Deriving the new premise
from local descent retains that stronger assumption on the expanded route.

## Two profiles at world false

In both parts of `checks` all individuals are concrete. Reasons are
factive, existence facts agree with existence, and the contingent start,
ancestry and support path premises hold. World true is accessible.

- **A branch from a source.** Keep the population and grounding of
  `LocalDescent.Example.mixed`. Only 0 and 1 exist at both worlds, and 0
  grounds 1 here. The reason links on existence facts include 0 → 1 → 2.
  Every n from 2 onward also has n + 1 as a reason. No contingent
  starting point is accessible under the earlier relation. Yet 0 has no
  incoming arrow, so every solution marks 2. There is a necessary actual
  root. The path alone makes no claim that 0 or 1 guarantees 2.
- **An input at each stage for a different contribution.** In
  `ExistenceAncestry.Control.regress`, every n has n + 1 as a reason,
  and all individuals are absent at true. Each reason guarantees its
  target across accessible worlds, vacuously at true. Grounding is empty,
  so the support premise holds vacuously. For each k separately, put
  the input at k alone. Then n is marked in every solution exactly when
  n ≤ k. The segment through k itself solves the equation, and every
  solution includes that segment. Thus each stage can supply its own
  contribution and receive the next stage's. On that same graph with
  inputs at the sources there are no inputs. Both the empty and the full
  assignments solve the equation. No necessary concrete individual exists.

## Provisional judgment on 2026-12-12

I favor the path condition over local descent for tracing a contribution.
A copyist can add a marginal note and copy a text from an exemplar.
An identifiable addition explains the appearance of that note further
down the chain even if the ancestry of the text remains unresolved.
For the text itself, a rule of copying alone admits both universal
presence and universal absence on a chain without inputs. It cannot
determine which obtains. A regress account can supply the full pattern
as a primitive fact and explain each instance from its predecessor.
That answers the local question while leaving the pattern as given.

The mathematical equivalence exposes the cost of the positive route.
Requiring every solution to mark the selected individual already demands
a source path. Rephrasing the demand adds no independent warrant.
Moreover, one incoming contribution can suffice for tracing a feature
even when several inputs must cooperate to explain the whole effect.
The bare reason relation does not show that an arrow transmits existence,
or that an individual with an incoming arrow cannot supply an input of
its own in that respect. I would strengthen the application given an
independent account of what the recipient passes on unchanged and why
the obtaining of this contribution must follow from the specified inputs.
I would weaken it given a case where origination of that same contribution
at a recipient explains the selected existence fact. Apply this burden to
both personal and impersonal proposals. Neither assignment of marks alone
settles the adequacy of the proposed explanations.
