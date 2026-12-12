# What would make a maximum in being a cause of every other bearer?

Analyst argument for #143 on 2026-12-12, attribution deferred.
[Definitions](../../TruthCore/Causality/MaximumCausation.lean) ·
[Proofs](../../TruthCore/Results/Causality/MaximumCausation/Solution.lean) ·
[Batch](../../specs/maximum-causation.toml) ·
[Attempt](../../corpus/attempts/a98a98de-42b5-41a2-9d03-064e5bc909db.json).

A maximum has esse and nothing exceeds it in esse. Even a unique
highest individual can have a limited causal role. The strongest
connected rival here grants that the maximum causes something. It
pays a precise price for denying the maximum universal scope while
retaining exclusion and composition. **Some maximum has to share an
effect with a supplier whose ancestry is disjoint from its own.**

## From one component to one source

Use one profile throughout. The nodes are all individuals in act at
esse. A directed edge is `ActualEsseCause` (`8163859b`). Both individuals
bear esse, they are distinct and the first causes the second's esse.
This selects the tenseless instance of `CausesIn`. Its mode remains open.
The general graph statement `eb88842a` is instantiated here on that
relation alone. No bridge to a world-local cause or an existence fact
enters the proof.

| Input to `universal` | Scope |
| --- | --- |
| `18561596` | Every maximum excludes a distinct cause of its esse. This even excludes candidates outside the graph. The proof uses the restriction to bearers. |
| `b4987085` | If an actual a causes b's esse and b is an actual distinct cause of c's esse, a causes c's esse. |
| `eb88842a` | Any two bearers can be linked by a finite sequence of edges traversed in either direction. |
| `9cd1588d` | For each pair of edges into the same bearer, the two suppliers can trace upstream paths to a common bearer. Either path may have length zero. The common bearer can vary by pair. |

Result `58f4f6e0` derives `da09703b`. Composition allows
[the chain proof](../../TruthCore/Results/Causality/Q44SourceSupply/Solution.lean)
to reduce every path with distinct endpoints to one edge. Classical
equality cases handle coincident endpoints. Now any two upstream paths
from the same node can be extended until they meet. This is confluence,
obtained here without the termination premise of
[the earlier local proof](../../TruthCore/Results/Causality/LocalSourceConfluence/Solution.lean).
Exclusion makes any maximum a graph source.
[The path theorem](../../TruthCore/Results/Causality/SourceWitness/Solution.lean)
then reaches that very source from every bearer. Composition gives the
required causal link for each distinct bearer.

The implication still holds vacuously without a maximum.
Given one maximum, the helper `converse` shows that `da09703b` itself
implies connectivity and joining. The maximum supplies every other
bearer and is its own ancestor by a path of length zero. Under
exclusion, composition and a maximum, the two graph demands together
therefore have exactly the force of the disputed causal principle.
Defending them by assuming one common giver would be circular.

This gives a separate option from
[`0609389b`](../../corpus/arguments/0609389b-ae65-46c8-beaa-2246041e35de.json).
It retains composition and requires neither a common identity source
nor ascent specifically from that source. The earlier conditional route
to exclusion via `cffad050` in
[`05324f28`](../../corpus/arguments/05324f28-b424-4fcc-9b26-ddc0ba11f145.json)
is available independently of universal causation. It demands ascent at
esse for every distinct cause, a stronger comparison than `8176a284`.
Exclusion can also be taken directly. The new result supplies exactly
the causal premise of
[`classicalSource`](../../TruthCore/Results/Causality/CompactGrades/Applications.lean)
on its `profileOf` data. Existence, the other causal and attribute
bridges and identification in `da3facd6` retain their separate burdens.

## What the rival must supply

Result `7430abf2` substitutes `2f9fb010` for joining. Some maximum
leaves another bearer to a third cause. The proof needs only the
failure of that maximum to supply the other bearer. Take the set
consisting of the maximum and all its recipients. Composition prevents
an edge leaving the set. Connectivity with the outside forces an edge
entering it. By exclusion this edge ends at a recipient. The maximum
and the incoming supplier therefore cause that same recipient's esse.
If their upstream paths met, they would meet at the maximum, which has
no incoming edge. Composition would put the supplier inside the set.

For the maximum chosen in this proof the shared effect is inside its
set, so it differs from the bearer outside. The conclusion `30f355a4`
quantifies anew over a maximum, a supplier and an effect. It states
no identity or difference with the witnesses of `2f9fb010`.

Here are all edges at esse in the tests `eee96668`. The standing
[profile](../../TruthCore/Causality/RootPositiveIntellectWillControl.lean)
ranks the four roles in descending order S, B, P, R. The letters mean
source, supporter, producer and recipient. Role names stay fixed when
causal assignments change. S remains highest in every row.

| Table | Edges | Failed input | Bearer left to B by S |
| --- | --- | --- | --- |
| Standing | S → B, P, R and B → R | None | None |
| Plural | S → R and B → R, P | Joining | P |
| Separate | S → R and B → P | Connectivity | P |
| Relay | S → B, P and B → R | Composition | R |
| Inverted | B → S, P, R | Exclusion | P |

The standing row directly checks universal scope by finite decision
and uses the converse to check the graph inputs. It tests consistency.
The plural row permits a common recipient even with two sources.
Every link there goes from higher to lower. In the separate row the
two causal pairs have no common effect. In the relay row there is one
source reaching everyone by paths. Counting only its immediate effects
denies it credit for R. The inverted row makes the highest individual
a recipient of a lower one. Each row after the first keeps the other
three inputs. The automated omission search could not represent the
profile field `essenceOf`. The Lean models supply the tests directly.

## Provisional judgment

The positive case is strongest for a single exercise of derivative
causal power. If the second supplier acts through power conferred and
applied by the first in producing this very effect, both have an upstream
path to the first. Such participation gives a reason for composition
as well. The [giver analysis](../../TruthCore/Causality/GiverIndexedApplication.lean)
identifies the missing specificity. A giver of the intermediary's being
need not be the giver applying it in this exercise. Extending this
rationale to all the edges required by `b4987085` is open.

The best reason to expect joining more widely is that two purported
complete explanations of the very same undivided act have to account
for the productive role of each contributor. If each claims to exhaust
the contribution while ignoring an indispensable contribution from
the other, each fails its own completeness claim. A common upstream
exercise through both would explain why both are involved. But the
plural rival can treat the joint production as basic and assign each
supplier a distinct required contribution. In a joint requirement,
removing either input defeats the result while the other can remain
intact. That gives the rival a concrete reason to resist the inference
from one effect to a shared supplier. This logical pattern also occurs
in [joint derivations](joint-existence.md). Those concern facts. Its
application to the supply of esse itself still needs an argument.

I would retain the conditional route and give neither account a
decisive advantage on these comparisons. In particular, observed
interaction or shared conditions of becoming would need a bridge
to causes of esse and coverage of **all** bearers to warrant connectivity.
The [ascent assessment](esse-comparative-ascent/esse-comparative-ascent-assessment.md)
also explains why dependence by itself gives no strict comparison of
intrinsic actuality. Reopen with evidence that one supplier applies
the other's efficacy whenever they confer the same act of being, or
a case in which independently sustained contributions together confer
that act. Test whether the evidence concerns production of the bearer's
esse or only an alteration of a bearer already in act.
