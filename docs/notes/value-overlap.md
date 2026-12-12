# Does a tie leave any particular individual indispensable?

Analyst argument for #2145 X1 at the #143 node `b19ffd92`. Attribution
deferred. [Conditions](../../TruthCore/Explanation/ValueOverlap.lean) ·
[Proofs](../../TruthCore/Results/Explanation/ValueOverlap/Solution.lean) ·
[Records](../../specs/value-overlap.toml) ·
[Attempt](../../corpus/attempts/248c4233-f694-41a1-97a5-f1dd4d3b7c72.json).

A population can change while one member persists. The question for
[selection by value](value-selection.md) is whether the ranking and
the available populations give a reason to expect this. An individual
is the same roster member throughout. A fixed predicate classifies
individuals as concrete. Applying this to reality still needs a defence
of that classification, including calibration to esse in re if intended.

## From comparisons to common membership

A candidate may have no members. Several candidates can have the same
members. A maximal candidate is one that nothing outranks. The argument
allows both a unique maximum and ties. No separate condition requires
realizing every maximum.

| Input | What it contributes |
| --- | --- |
| `f517b1b4` | Each maximum outranks every candidate beaten by anything. |
| `634a578f` | The intersection of any two populations is available, even if empty. |
| `5669c89a` | For each representative of the intersection of x and y, if x ranks above it, some representative of the union ranks above y. |
| `a8872155` | Each maximum includes a concrete individual. |
| `33995fe6` | One maximum has finitely many concrete members. |

Take two maxima. If anything beat a candidate for their intersection,
the first maximum would beat it. The gain condition would then give an
improvement over the second maximum. So every such intersection is
maximal. The availability condition alone guarantees no shared member.
In particular, when the empty population is feasible, disjoint maxima
would force the empty population to be maximal too.

Result `c6e6b789` applies `ExactMeetClosure` first to the full membership
table and then to concrete membership among maxima. The latter gives absence
amalgamation by `PopulationClosureExactImpliesAmalgamation.checks`.
The [finite argument](finite-hitting-561.md) `oneFinite_deRe` yields a
concrete member common to all maxima. Its auxiliary universal frame
indexes **candidates**. It imposes no modal claim about accessible worlds
or whether the intersection is realized. Now `72b709be` (REALIZATION_LAW_2)
and `b29544e1` (existence through realization) give actual existence and
NECESSARY_2 by `valueNecessitated`. This is a classical implication with
arbitrary grounding. It identifies no cause, mind or God.

## What kind of value supports the gain condition?

For populations scored on one integer scale, suppose intersection and
union can be formed with the sum of their scores at least the sum of the
starting scores. The precise representative quantifiers are in
`Supermodular`. Subtracting shows why a strict gain survives.
The route itself only compares ranks. In particular,
`TopDominance` addresses every beaten candidate. The earlier
`EqualLowerSets` compares the lower sets of maxima with each other,
leaving room for a candidate beaten only by nonmaxima.

There is a sharp limit on treating this condition as a neutral feature
of value. Take all sets of individuals. Give one rank to success and a
lower rank to failure. Suppose adding members preserves success, some
finite set succeeds and the empty set fails. Then `SuccessTest` in `08a7f9d8` says

> Strict gains survive exactly when success consists in including
> every member of some particular nonempty finite set.

Take a minimal successful subset of the finite success. Intersect it
with any success. Failure of the intersection would give a strict
improvement over success itself. Hence the intersection succeeds, so it
contains that entire minimal subset. The converse follows because adding
missing required individuals to the other set completes it. This concerns
membership only. In this interpretation, requiring gains already commits
one to indispensable individuals. Their concreteness is a separate issue.

## Tests of bare X1

The four examples in this table each satisfy `8828e960` at the designated world
and lack a necessary concretum there. The classifier accepts everyone.

| Table in `Comparison` | Result |
| --- | --- |
| All sets of two individuals, success when populated | Either singleton suffices. Adding a second individual brings no further gain. |
| Same sets, all tied | The empty candidate is maximal, though each realized candidate is populated. |
| Nonempty sets only, all tied | The two singletons have no available intersection. The gain condition holds vacuously. |
| All sets of natural numbers, success when containing an entire tail | Intersections preserve success, but no maximum is finite. Each number eventually drops out of the selected tails. |

The first three realize opposite singletons at the two worlds. The last
uses `finiteCoverTailPresent` and `tailBoundary`. The automated omission
search could not interpret the auxiliary frame projection. The explicit
models are formal interpretations. They give no evidence by themselves about possible worlds.

In the earlier [companion example](value-companion.md),
`valueIndependenceControls` supplies the account in which c includes both
members and d includes just the common member. Both z and omission have
empty membership. In the [selection example](value-selection.md)
`selectionCertificate` supplies the changing account in which c and d
are opposite singletons and z contains both. Both rank c and d above z
and omission and realize c then d. The first satisfies every input of
the new route while the companion is contingent and realization fails
invariance. The second lacks gain preservation. The difference concerns
membership and the existence table that goes with it. The ranking and
the realized labels cannot establish that difference.

## What if individuals are interchangeable?

Two further applications in the Solution lie outside the frozen
certificate. In `withoutDominance` the pair alone ranks above the empty
set. The singletons are incomparable with both. This leaves the
improvement condition intact, since adding the pair to the empty set
is the only strict gain. The maximal singletons still alternate. The
example shows the work of `f517b1b4`.

In `allConcrete`, add a symmetry condition to the inputs of
`c6e6b789`. For each pair of concrete individuals a and b there must
be a permutation of the candidates preserving and reflecting every
comparison, under which the image contains a exactly when the original
contains b. Different pairs may use different permutations. This
transports common membership from one concrete individual to every
other one because the image of a maximum is maximal. Every concrete
individual then exists everywhere. Unlike the
[earlier test](value-selection.md), no permutation has to preserve
which outcomes are realized at a given world. A proponent retaining
the contingent companion needs some difference in how the two
individuals occur among the ranked alternatives. In the companion
table every maximum contains the first and one excludes the second.

## Provisional judgment on 2026-12-12

A single scale gives a reason for the top condition when outcomes
are comparable on the same good. For the other inputs, a finite way
of fully attaining that good would support the finite maximum premise
if the relevant scale counts nothing else. For example, delivery of one
message has that feature under the stipulated measure below. If some
concrete activity is better than every outcome without a concrete
participant, each maximum must be populated. Observing one populated
outcome by itself supplies neither that comparison nor a finite optimum.
Closure under intersection is plausible for independently optional
participants under fixed rules. A condition requiring at least one of
several participants limits that rationale.

I would accept the gain step for separable contributions whose worth is
retained in combination, or complementary contributions where another
participant makes a given addition more valuable, provided the combined
population is feasible. A fixed task gives the competing rationale.
If its entire value is that a message reaches its destination, either
of two reliable deliveries suffices and the second adds nothing toward
that end. This is a reason for substitution on that measure. It applies
to a whole population only if the proposed value is exhausted by a
similarly repeatable achievement. The separate worth of each bearer
would challenge that application. Even then, interaction costs could
prevent preserving the gain. Common membership of a fixed set of
indispensable individuals needs its own case in the binary setting.
The symmetry result sharpens the difficulty for a ranking that treats
all concrete individuals alike but still permits one to be absent.

I therefore retain both options for X1. Neither a general ban on
substitution nor unrestricted availability of intersections follows
from ranking. For example, an account requiring someone to perform a
task can admit either of two performers without admitting the task
performed by nobody. The restriction here concerns which populations
are available, whereas ranking omission lower keeps it available.
A personal choice and an impersonal realization rule using the same
comparisons face the same test. The two ranking profiles agree here by
construction. Neither model supplies an explanation of the particular
tie outcome or encodes an act of deciding. The next discriminator is an
independent reason why adding a second bearer retains positive value
when the first already supplies the relevant good, and why that
combination and the intersection are both available.
