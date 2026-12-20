# What could a record of the input tell us?

Analyst comparison for #2145, X1. Attribution deferred.
[Attempt 6e864ed1](../../corpus/attempts/6e864ed1-cebe-4132-a5c8-bcebe013e968.json)
links the [statements](../../TruthCore/Explanation/ValueSelection/Signal.lean)
and [proofs](../../TruthCore/Results/Explanation/ValueSelection/Signal/Solution.lean).

## What the two rules predict

Keep the [earlier](selection-inputs.md) ranking and membership fixed.
The maximal populations c and d have one individual each and no common
member. Both outrank the other alternatives. We can test a commitment
to follow a given code against a direct draw of a population. Think of
the code as specifying which population a signal of 0 designates. The
first rule follows that code and assigns the other population to 1.
The second treats the signal itself as the draw, always assigning c to 0.

| Code | Signal | Follow the code | Direct |
| --- | --- | --- | --- |
| 0 | 0 | c | c |
| 0 | 1 | d | d |
| 1 | 0 | d | c |
| 1 | 1 | c | d |

At the selected input (0,0) even full information gives the same
population. At code 1 an independently recorded signal gives opposed
predictions. An observed c at code 1 by itself leaves open whether the
signal was 1 under the first rule or 0 under the second.

Result `d1e7539e` gives the exact comparison for arbitrary input
distributions and auxiliary reports, which can differ between models.
Match each input of the first model to one of the second, keeping the
code and reversing the signal just at code 1. This is the unique match
preserving both public code and selected population. Their joint
distribution **including the report** agrees precisely when the input
masses agree at matched pairs and so do the reports wherever the first
mass is nonzero. The proof isolates the mass of each possible report,
then reindexes the sum in the converse direction.

With uniform inputs, every common report computed from code and outcome
passes this test of agreement. A fixed reading of the signal itself fails.
The distinction is between distributions. No access to repeated trials
or calibrated reports at a sole foundation is presumed. A report that
reverses its scale along with the rule can leave the ambiguity intact.

## Which individual could supply the signal?

Result `54bfe76c` reaches `b19ffd92` for any value account under three
open premises. Fix a world w and a signal value there.

- `8ccc1d31` requires each accessible world v to have a match u at that
  signal, either w or accessible from w. Every candidate realized at u
  must be realized at v. For a single realized population per world,
  varying other inputs at the fixed signal must allow all accessible
  populations.
- `edafca99` requires one concrete individual present at w and at each
  accessible world with that signal. A single concrete source of this
  signal throughout that range would suffice. The condition makes no
  claim about what the individual does.
- `b29544e1` identifies existence at a world with membership in some
  candidate realized there. Membership in each candidate is fixed.

The individual belongs to a candidate realized at u. That candidate is
realized at v, so the very same individual exists there. This uses no
assumption about the ranking, uniqueness of the realization or causes.
A necessary concretum at w gives no identification of God by itself.

If the signal is constant at w and all worlds accessible from w, each
v serves as its own match u. Coverage is automatic and shared presence
already requires the conclusion. In that case the argument adds no
independent warrant for a necessary individual.

The controls in `d1e7539e` take every pair as accessible and count both
individuals as concrete by stipulation. Both rules satisfy bare X1
(`8828e960`) at (0,0), using `inputCertificate` for the first table.

| Model | Coverage | Shared individual at signal 0 | Existence through realization | Necessary concretum |
| --- | --- | --- | --- | --- |
| Follow the code | Yes | No | Yes | No |
| Direct | No | Yes | Yes | No |
| First realization, direct existence table | Yes | Yes | No | No |
| First rule with the first individual also in d | Yes | Yes | Yes | Yes |

In the first row someone exists at each input. A single bearer cannot
accompany the same signal through both codes because the populations
are disjoint. In the second row, 0 always selects c. The third row tests
the membership premise by assigning the wrong individual at (1,0).
The last row changes both membership and existence, keeping the ranking
and selection fixed. It assumes the overlap that makes success possible.
In that row d and z have exactly the same members. Their labels still
denote distinct candidates and d outranks z. The control allows both
candidate identity and ranking to depend on more than membership.

## Provisional judgment on 2026-12-12

I would use a report obtained separately from the population and read
on the same scale under either rule to test these predictions. An
outcome-based reconstruction fails for a specific reason. It can always
absorb the reversal at code 1 in the uniform example. The uniformity
assumption matters. Unequal masses at the two code 1 inputs, fixed across
both models, would already distinguish their public distributions.

The comparison leaves personal and impersonal selection tied. A person
can honor the code to implement a prior commitment or choose directly
between tied goods. An impersonal mechanism can route a draw by that
same code or pass it through unchanged. These interpretations explain
why either mapping is worth considering. The tables establish neither
agency nor a physical mechanism. Each account still owes independent
grounds for the input and its connection to realization if it claims
this specific prediction. A primitive decision or draw can instead
settle a tie without supplying any such forecast.

The argument for a necessary individual gains force if the signal
identifies the exercise of one source across variations of the code.
Ordinary repetition of a signal value gives no such identity. Even with
that identity granted, a signal that already specifies its population
loses coverage in the direct model. I see no independent warrant here
for imposing both premises on either interpretation. Reopen with a
reason to identify the bearer across matching inputs and a reason that
the fixed signal leaves every relevant population available. For a
contingent concrete source, the further question is whether its existence
fact meets the [ancestry requirement](existence-ancestry.md) `a96fb7a4`.
The tables assign no reasons for existence.
