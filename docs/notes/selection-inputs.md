# What settles which population exists?

Analyst formulation for #2145, X1. Attribution deferred.
[Attempt 43334300](../../corpus/attempts/43334300-b926-427b-8501-68df46ddd0c8.json)
links the [statements](../../TruthCore/Explanation/ValueSelection/Inputs.lean)
and [proofs](../../TruthCore/Results/Explanation/ValueSelection/Inputs/Solution.lean).
The target `b19ffd92` asks for the same concrete individual at the selected
world and all worlds accessible from it. Bare X1 (`8828e960`) has some
concrete individual there and each such individual is absent somewhere
accessible. Its permissive law requires realization of at least one candidate
at each world, with every realized candidate maximal.

## The selector and its inputs

Consider two possible populations c and d. Both outrank z and omission,
and neither outranks the other. The [earlier test](value-selection.md)
asks whether the realized outcome itself respects every permutation
preserving and reflecting the comparisons. A more permissive proposal
allows a further input to change when c and d exchange places.

In `FixedInput` (`ed2c626a`), each symmetry of the ranking has a supplied
permutation of the inputs. The selector commutes with these changes.
Applying the permutation to the input and then selecting must give the
image of the original selection. This is `Fission1397.Equivariant`
(`af3c27e5`) on candidate populations. We add **one input that yields a maximal
candidate and stays fixed under every permutation in this family**. No group
law, actual supply of that input or link between the selector and
realization is assumed. The symmetries can exchange populations with
different members. They preserve the ranking alone.

Here is why one such input already matters. By `fixed_output` its output
is a fixed maximum. Temporarily realize this candidate alone at every
world. That auxiliary assignment is permissive, exclusive and invariant,
so `maximaCertificate` (`78808cbd`) makes every maximal candidate identical
to this one if maxima have equal lower sets (`c5c584d0`). This step needs
no membership assumption about the auxiliary assignment. Back in the
original account REALIZATION_LAW_2 (`72b709be`) now gives both
`ac744eb8` by `88e84bd7` and `ee77f0af` by `616e08bb`. The two consequences
share one argument for uniqueness.

With existence through realization (`b29544e1`) and a concrete individual
at the selected world (`56f68b40` on CONCRETE_AND_ABSTRACT_6), these feed
the existing common-member argument `2a2ba3d3` and then `7fd2415a` to
`b19ffd92` on that same account and predicate. The ranking with c alone
highest admits a constant selector on a single input. A reason to expect
such a selector for actual populations remains open. In particular,
restricting the data to a single input and demanding equivariance already
requires a fixed candidate. This supplies no independent evidence for
uniqueness among tied candidates.

## The cost of the bare alternative

Certificate `e9897534` goes in the other direction. Under bare X1 and equal
lower sets, **every** input yielding a maximal candidate under an equivariant
selector must move under some supplied permutation whose ranking symmetry
also moves its output. Otherwise a fixed maximum would give a single maximal
candidate. An actual concrete member of it would then exist everywhere by
`valueNecessitated`. This argument works even without assuming exclusivity.
The permutation may depend on the input. Movement under recoding alone
does not entail a change between worlds.

The distribution can still respect all those symmetries. For any probability
mass function on inputs, a permutation preserving its masses and commuting
with selection in the above sense carries the mass of each output to the
same mass at its image. The proof reindexes the sum over inputs. This is
a mathematical distribution, with no inference to physical chance.

In `Pair.table` the two inputs are a code and a signal, each with values
0 and 1. The four pairs are the worlds, all mutually accessible.
`Pair.read` selects c on agreement, d on disagreement. The ranking is
`better .actual`, the shared comparison of `rational` and `goodGeneral`.
The membership table is `Example.members`. Both individuals count as
concrete by stipulation in this control.

| Code | Signal | Population | Individual present |
| --- | --- | --- | --- |
| 0 | 0 | c | first |
| 0 | 1 | d | second |
| 1 | 0 | d | second |
| 1 | 1 | c | first |

Exchanging c and d flips the signal and leaves the code in place.
A symmetry fixing c leaves the whole pair alone. The uniform distribution
on pairs is invariant, and the induced distribution has exactly the maximal
candidates as its support. The realized population fails invariance.
The same model satisfies bare X1 at (0,0).

The choice cells from `Pair.frame` compare the very same pairs under
DETERMINATION_2 (`5a818c39`). A cell fixes the coordinates given to the
test. At every history, either coordinate alone and the empty selection
of coordinates each leave precisely c and d open. Both together fix the
outcome. Changing both coordinates preserves the outcome but leaves
the original cell. The full input therefore distinguishes more than
the outcome itself. By `SelectionScope.relocation` no invariant level
fixes that input cell. In contrast with the earlier sample control
`cf8e0adc`, each coordinate here matters with the other held fixed.
The automated omission search could not represent the permutation
parameter. The finite interpretation supplies the test directly.

## Provisional judgment on 2026-12-12

The permissive law excludes inferior outcomes by requiring maximality.
Symmetry alone would allow uniform mass over all four candidates.
The distribution in this table could predict frequencies given a suitable
model of repeated trials. Neither the law nor the distribution singles out
one of the two equally ranked populations. The strongest impersonal reply takes an actual draw as
a primitive event governed by a law. An intentional account can appeal
to an actual decision made for goods shared by the alternatives. Such
goods can justify pursuing either option. They give no preference between
the two here. Demanding an antecedent sufficient condition for the event
or decision would add a disputed premise to either account.

Both can meet the narrower test of fixing a result with further data.
A code and signal illustrate why that can be informative. Each can be
specified separately, and varying either with the other held fixed
changes the result. Yet someone who already knows the outcome can
reconstruct a matching signal for any given code. The table alone
therefore fails to certify independent evidence for the inputs or the
direction of explanation. This is a concrete objection to inferring
explanatory adequacy from the test, even when the cells distinguish
more than the outcomes.

No person, act, causal process or reason relation is encoded by the
coordinates. A winning comparison would need independent grounds to
identify the input and connect it to realization. For a draw, what fixes
the mechanism and supplies the draw apart from observing the outcome?
For a decision, what identifies the exercise and its efficacy apart from
the product? At a proposed sole foundation even the availability of
such data is open. If they require a prior concrete bearer, the bare
account owes a case for that bearer within its roster and the personal
account owes the connection between that bearer and its particular
exercise. Reassess upon a successful answer to either test on the same
population alternatives. No reason for preferring personal or impersonal
selection follows from this comparison alone.
