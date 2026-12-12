# Does each individual's worth leave anyone indispensable?

Analyst comparison for #2145 X1, #143 target `b19ffd92`. Attribution
deferred. [Terms](../../TruthCore/Explanation/ValueCapacity.lean) ·
[Proofs](../../TruthCore/Results/Explanation/ValueCapacity/Solution.lean) ·
[Records](../../specs/value-capacity.toml) ·
[Attempt](../../corpus/attempts/82a49931-738e-443b-bfd9-1fc5811ec0e6.json).

**A higher individual rank can secure a common member even when
populations cannot be combined.** What matters is how many individuals
rank at least as high and whether the advantage survives a change of
companions. Even strictly beneficial additions can leave everyone
replaceable.

## Counting possible substitutes

Take all finite sets of at most k members from a fixed roster, including
the empty set. The roster itself may be infinite. The same individual
can occur in different populations. Membership in each candidate agrees
with its displayed set (`83d86830`). Each individual gets a natural
number rank. The ranking of populations is separate.

* `3bb96ee8` says adding any missing member strictly improves a population
  whenever there is room.
* `7bd74f56` says replacing one member with a higher ranked individual
  from outside strictly improves the population.
* `9f8b41e8` says there is a concrete individual b such that at most k
  individuals rank at least as high as b. Count b, every equal and
  everyone higher, including individuals outside the concrete class.
  Formally `Fits` bounds every finite set drawn from this group.

A maximal candidate missing b would have to be full. Otherwise adding b
would improve it. Each member would rank at least as high as b, since
a lower ranked member could be replaced by b. Counting b as well would
give k + 1 such individuals. Thus every maximum contains b. No population
of size k + 1 need be available to count this set.

Result `4fa72fe6` applies `valueNecessitated` with REALIZATION_LAW_2
(`72b709be`) and existence through realization (`b29544e1`). At every
world something is realized, whatever is realized is maximal and an
individual exists exactly when some realized candidate contains it.
So b exists here and throughout the accessible worlds (NECESSARY_2).
The concrete predicate is supplied and the grounding relation arbitrary.
There is no inference to underivedness, uniqueness, personal agency or
God. No premise demands a unique outcome or a bound on divine power.

The [intersection argument](value-overlap.md) `c6e6b789` needs `Gains`
(`5669c89a`). For k above zero and accurate membership, beneficial
additions make this demanding. If a maximum omitted anyone, the gain
from empty to that singleton would have to extend to a strict improvement
over the maximum. Hence everyone would belong to every maximum
(`allOfGains`). The replacement argument allows omissions.

## Two converses

In `5b9b5a78`, `criteria` takes the same membership, addition and
replacement rules and REALIZATION_LAW_2 with a designated world.
Consider any individual b. If the count exceeds k and a maximum contains
b, some outsider ranks at least as high as b. A higher rank would
contradict maximality. This gives an equal substitute.

| Question equivalent to `Fits` | Further assumptions |
| --- | --- |
| Does every maximum contain b? | Exchanging a member with an equally ranked outsider preserves which candidates outrank the population (`Neutral`). The replacement is then maximal too. |
| Does b exist here and throughout accessible worlds? | Existence through realization, at most one realized candidate per world and `Exchanges`. Each single exchange of equals from a population realized here is realized somewhere accessible. |

For the second row, the accessible replacement excludes b. Exclusivity
prevents a second candidate at that world from supplying b. The argument
uses the single exchanges directly. It has no premise demanding neutrality or
realization of every maximum. Without an
accessible replacement, a member dispensable in the ranking may persist
in every realized population. If k is zero, the only population is empty
and nobody passes the count. The realization premise supplies a maximum
even when the roster has no bound.

## Change one comparison

The score `total` adds each individual's rank plus one. The lemma
`additive` proves that ranking by this sum gives both improvements and
neutral exchanges. Additivity suffices for those rules. The forward
argument uses only the two improvements.

In `Test.Comparison` take three individuals, each classified as concrete,
and k = 2. Worlds 0, 1 and 2 are mutually accessible. The selected world
is 2. Each realizes one pair. Existence agrees with membership, every
available addition improves the population and `Gains` fails throughout
the following comparison.

| Table | Contributions of 0, 1, 2 | Members omitted at worlds 0, 1, 2 | Finding |
| --- | --- | --- | --- |
| `fixed` | 2, 1, 1 | 2, 1, 2 | 0 is shared by all maxima. Each companion occurs and can be absent. |
| `varying` | 1, 1, 1 | 0, 1, 2 | Every individual occurs and can be absent. Bare X1 (`8828e960`) holds. |
| `repeatPair` | 1, 1, 1 | 2, 2, 2 | Same comparisons and same actual pair as `varying`. 0 persists despite the lack of a common member among maxima. Accessible exchange fails. |
| `synergy` | 2, 1, 1 and one extra for having both 1 and 2 | 0, 1, 2 | Bare X1 holds. All singleton values agree with `fixed`, but replacing 1 by 0 alongside 2 leaves the value at 3. |

The automatic omission search did not support `DecidableEq B`.
The `synergy` table tests omission of `7bd74f56` directly in Lean.
Each ranking uses one scale. In each table the second maximal pair
precludes invariant exclusive realization by `maximaCertificate` from
[the earlier symmetry test](value-selection.md). All causal entries in
these tables are empty. Following [the review of X1](../reviews/pr-2450.md),
bare X1 here concerns membership and varying existence. Taking the
ranking as an adequate explanation adds a further claim.

## Can either account explain this companion?

The [worked application](../../TruthCore/Results/Explanation/ValueCapacity/Applications.lean)
`companion` uses the two pairs in `fixed`. In the earlier decision frame
the first coordinate settles which pair occurs. The value ranking ties
them. The `GoodFavouring.tie` lemma behind `652f9917` rules out strict
favouring of the actual pair over every alternative for **any** content
whose strict preferences must follow the ranking. The result holds even
when content varies with the history. This is a Lean application outside
the frozen comparison.

| Account | Reason for including 0 | What could settle the companion? |
| --- | --- | --- |
| Personal choice maximizing the stated value | Replacing a lower ranked member by 0 improves the pair. | A choice between equals could vary even with the value comparison fixed. |
| Impersonal rule admitting only maxima | The same replacement improves the pair. | A variable input could distinguish two eligible pairs. |

The first coordinate illustrates what either extra input could do.
Neither an exercise of agency nor an origin for the input is encoded.
An account requiring a strict value reason for the exact outcome faces
the same failure on both readings.

## Provisional judgment on 2026-12-12

I give the conditional comparison weight for a task with a fixed number
of identical places and separable contributions. If each participant
delivers a different useful item, with no change to the other deliveries,
counting their benefits gives a reason for both improvements. If two
participants can also complete a task together that neither can do with
a replacement, exchanging the individually less productive one can lose
that additional good. The joint term tests this specific failure of
`7bd74f56`. It leaves the positive worth of each participant intact.

I see no basis here for extending a local limit on places to a limit on
whole populations. Extra participants could have other tasks. Nor does
a benefit from each participant establish the distribution of ranks,
the modal availability of exchanges or the value law itself. I retain
both the common member and bare X1 as conditional possibilities in this
comparison. A reason why particular individuals cannot coexist even
across distinct tasks would favor investigating those incompatibilities
directly. A reason that one contribution retains its advantage in every
admissible combination would strengthen the replacement argument.
