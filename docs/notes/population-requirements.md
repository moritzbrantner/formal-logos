# Which absences can we combine?

Analyst argument for #143 at `09e9333a`, 2026-12-12. Attribution deferred.
[Population rules](../../TruthCore/Modal/PopulationRequirements.lean) ·
[Proofs](../../TruthCore/Results/Modal/PopulationRequirements/Solution.lean) ·
[Grounding test](../../TruthCore/Results/Causality/RootRequirements/Solution.lean) ·
[Attempt](../../corpus/attempts/67ac9bd8-e03f-4ccd-9d05-08e17ab9e277.json).

## The test

Keep [the fixed roster](../necessary-individual-quantifiers.md) and literal
identity across accessible worlds. A menu is a set of individuals, one or
more of whom must be present. Some menus apply unconditionally. Others
apply only if a particular individual is present. For example, keeping c
might require keeping a or d. Both policies below use the same menus.

* **Soundness** (`6501b38c`) says that each accessible population satisfies
  the rules.
* **Thinning** (`e2e0bca9`) says that any subset of an accessible population
  satisfying the rules contains an accessible population. This licenses
  the omissions. It allows further losses and says nothing about adding
  individuals or combining their powers.

For each pair of accessible worlds, intersect their populations. Inside
that intersection look for a subset meeting all the requirements triggered
by its own members. Call such a subset viable. For **each** unconditional
menu ask whether **some** viable subset meets it (`90b8898b`). No one
subset needs to be specified for all the menus.

That test suffices for amalgamation given thinning (`fa477cbb`). Deleting
unsupported members is monotone as a function of the input population.
`greatest` applies
[`greatestFixedSubstate`](../../TruthCore/Latin/Aquinas/DeEnte/ClosedSupplierCone.lean)
to obtain one viable subset containing all the others. It meets every
unconditional menu, so thinning applies. Conversely, soundness makes a
common accessible population a viable witness for every menu (`8d06ff89`).
This explains exactly what to check under the two policies. A cycle can
be viable. No claim follows about which member explains another.

## A sufficient rule and its cost

One way to pass this test can be checked before supplying any worlds.
Follow chains of singleton requirements, including chains of length zero.
For each unconditional menu and each further menu triggered by any of its
members, recursively, require that any two members lead to a common member
of that menu (`a6e4771c`). The chains can pass outside the menu.
With soundness the common member survives on both sides. Restricting the
intersection to individuals in these menus leaves a viable witness
(`9cdf554b`). A menu triggered only by individuals outside this family
need not satisfy the condition.

Where a compulsory menu is finite, soundness, this directedness and one
accessible world already give a fixed occupant of that menu (`8d06ff89`).
Thinning contributes nothing to that inference. There is a related
pitfall with definite Horn clauses. Each has a set of required presences
as body and one individual as head. Suppose all accessible populations
are nonempty and closed under the clauses, there is a successor, and
thinning holds for every subset closed under those clauses. Without an
empty body clause the empty population would qualify. Hence a clause
already prescribes a specific individual everywhere accessible.

### Controls

Result `5dc58085` uses [the populations of #607](../../TruthCore/Models/PopulationClosureSeparation.lean).
Always require b. The only triggered rule is that c requires a or d.

| Accessible populations | Further rule | What changes |
| --- | --- | --- |
| abc, bcd, b | None | Directed requirements, soundness and thinning hold. The common population b omits c. No accessible population is exactly bc. |
| abc, bcd | Require c | Soundness and thinning hold. The intersection contains c but neither option for c. Survival and amalgamation fail. |
| abc, bcd | None | Soundness and survival hold. The singleton b is admissible but contains no accessible population. Thinning fails. |

The result also checks the [natural number tails](root-panel.md).
Require at least one natural number. Each n requires n+1. Both policies
and the directedness test hold. Each individual is absent somewhere.
The rules govern membership alone. No causal reading of successor
or of a choice between a and d is assumed.

## What happens with actual grounds?

[Take one particular rule assignment](../../TruthCore/Causality/RootRequirements.lean)
on the shared profile. Require someone from the actual concrete population.
Each actual concrete individual with actual concrete grounds triggers
the menu of **all** its actual concrete grounds. Use the same concrete
classifier everywhere (`ba85645e` with a constant classifier). Here and
below grounding means the direct existential relation of the supplied
profile at the base world (`a1b2e330`). At other worlds the test requires
only the individual's existence (`f1457903`). It says nothing about a
continued exercise of grounding, efficient causation or conservation.

Result `4ea30f2f` shows that soundness for these rules is exactly
[overlap and retention](retained-ground.md) (`0c641ea9`, `2c8359f1`).
It also separates three commitments.

* Given an actual concrete root n, directedness makes **every** actual
  concrete individual lead to n by a finite chain of singleton requirements.
  Apply the test to that individual and n. The only endpoint reachable
  from n is n itself. Thus n is the unique actual root, and the first step
  from each other actual concrete individual requires exactly one actual
  concrete ground. Overlap and retention then suffice for a necessary
  actual root without thinning.
* Given an actual root, actual reflexivity, overlap and thinning,
  **amalgamation is equivalent to a necessary actual root**. Each actual
  root alone satisfies the requirements. Thinning at actuality and overlap
  therefore admit a population consisting of just that root. Amalgamation
  with any accessible population must preserve it by overlap. Conversely,
  a necessary actual root alone passes the survival test in every pair,
  so thinning gives amalgamation. In this setting a necessary actual root
  also rules out any other actual root.
* A necessary actual root supplies survival for these rules even without
  thinning. In `44435c11`, [the fork](retained-ground.md) from
  `RetainedGround.alternation` has such a root. The recipient always has
  one of two intermediaries. Both are actual grounds of the recipient,
  and each can be absent while the other remains. Soundness holds.
  Directedness fails because the recipient has both grounds here.
  The two populations with different sole intermediaries have no common
  accessible subpopulation. Hence thinning fails too. The table counts
  all individuals as concrete, stipulates the grounding edges and leaves
  the generic cause relation empty. These failures concern the table.

The diagnostics distinguish a boxed occupancy claim (NECESSARY_17)
from the existence of a single individual throughout (NECESSARY_2).
[The application](../../TruthCore/Results/Causality/RootRequirements/Applications.lean)
allows **other** assignments of requirements on concrete populations.
Soundness, directed requirements and thinning give `09e9333a`.
Actual reflexivity then gives subtraction (`022a9a8e`) and a successor.
With closed populations, [compact selection](compact-suppliers.md)
(`d2c61b91`) follows. The application obtains `d516423a` with compactness
of the actual population, overlap, compactness of the relevant sets of
actual grounds, retention, descent among necessary individuals and excluded
middle. These last inputs remain explicit. No attribute or identification
with God follows from the population conditions here.

## Provisional judgment

The positive case for thinning is strongest where there is an account
of how to realize the remaining population. In a system built from
independently available parts, removing an optional device together with
its last power supply can leave the rest fully specified and realizable.
Mere dependence of the device on *some* supply leaves open whether
the device itself has to stay. If the specification requires service from
that very device, deleting both supplies defeats it. A common upstream
source can remain in either case. The same observations of switching
between supplies fit both policies.

This example explains why local omissions can be warranted and what
additional evidence would matter. It supplies no metaphysical instance
of independently available ultimate sources. A working device can stop
working while remaining present. Applying the test to existence requires
independent reason that the alternatives exhaust what can sustain that
individual, and that no further requirements block the proposed losses.
In particular, retaining some **actual** ground rules out complete
replacement by newcomers. Ordinary successful switching does little to
support that restriction.

I give little extra weight to amalgamation from the actual grounding
menus alone. Under the conditions above, thinning would already allow
each root in isolation, and directedness would rule out even the fork's
two simultaneous grounds. Neither cost follows merely from the
dispensability of particular additions. The strongest rival retains a
required recipient with replaceable suppliers. It has a positive reason
to block the joint loss when continued receipt is required and each supply
option can separately meet it. Its burden is to justify the requirement
and the range of options at the same existential scope. The rival can
coexist with a necessary actual root. To revise the verdict, look for a
specific account of the recipient on which it can be omitted together
with its suppliers while all independent requirements remain realizable,
or one that independently requires its presence throughout.
