# Does lending a power make the lender a cause of the holder’s esse?

Analyst argument for #143, 2026-12-12. Attribution deferred.
[Definitions](../../TruthCore/Causality/GivenPower.lean) ·
[Proofs](../../TruthCore/Results/Causality/GivenPower/Solution.lean) ·
[Spec](../../specs/given-power.toml) ·
[Attempt](../../corpus/attempts/98bb89e5-0348-4add-863c-cc6e1f9f42a6.json).

**A supplier can need another’s loan even for possession of the
power while owing it no esse in the model.** The two can still be
indispensable to the same result. This leaves an alternative route
to [joining](joint-suppliers.md) if we can show which loans require
a cause of their holder’s esse.

## Following powers to their bearers

For each x with two distinct suppliers in the actual graph at esse
(`8163859b`), take one network of exercises directed to giving x
that act of being. A supplier may contribute directly and also
lend to another supplier by a different exercise. A loan here is a
[record of exercise](borrowed-exercise-741.md) with a nonempty
contributor set. All contributors occur in the row, and in the
actual row the record must also be exercised. A power is retained
if it is available in some allowed row without any lender for that
exercise. Otherwise it is borrowed. Both tests concern this network.
Retention allows another explanation for the capacity.
The general proof does not assume that actual exercise requires
the power, or that the actual row is allowed. As a result,
`Borrowed` by itself includes a power absent in all allowed rows.
The tests with conditional power check actual possession through
`PowerRequired` and admissibility through coherence.

Result `7986b439` gives `9cd1588d` on this graph from three premises.

| Premise | What it requires at x |
| --- | --- |
| Supply `b18fb4e1` | Each supplier has an actual exercise with an inductive derivation through actual lending records, starting from actual exercises of retained powers. Every contributor in a used record needs such a derivation. |
| One bearer `a1d3729c` | Any two actual exercises of retained powers in this network have the same bearer. The bearer can differ across recipients. |
| Cause of the holder `aa2b0cd6` | In each actual lending record for a borrowed power, at least one contributor’s bearer causes the holder’s own esse. |

The first premise explicitly selects the stopping condition of
`Supply` in terms of `OwnActive` (senses 3 and 1 of `e16b26b1`).
The [earlier path lemma](../../TruthCore/Results/Causality/DerivativeJointPower/Solution.lean)
`source_path_of_contributor_edges` needs every contributor to give
an edge. Here, at an exercise of a retained power, stop even if
there is an actual lender. Otherwise follow a contributor specified
by the third premise. The supply derivation shrinks at each such
step. Induction therefore gives a finite path upstream at esse to
a bearer exercising a retained power. Paths from two suppliers
meet by the second premise. Equal suppliers already meet.
No individual sufficiency for delivering x’s esse enters the proof.

With exclusion, composition and connectivity on that same profile,
[the maximum argument](maximum-causation.md) `58f4f6e0` now applies
to give `da09703b`. This still requires a maximum for an instance.
The graph is the one at esse throughout. As in [review #1972](../reviews/pr-1972.md),
a different grounding relation would need its own interpretation.

## What would justify the third premise?

Result `188e1fb8` offers one conditional answer. Suppose the
power for every exercise with an actual lender is available in
all allowed rows (`8ff01f13`). Suppose also that when no contributor
to an actual loan causes the holder’s esse, some allowed row has
no lender at all for the exercise (`13fca7cd`). That row would
witness retention, contradicting borrowing. It matters that the
row excludes replacement lenders too.

The [reverse diagnostic](../../TruthCore/Results/Causality/GivenPower/Applications.lean)
`withdrawalOfCause` needs no stability. Given the cause premise,
a record whose contributors do not cause the holder’s esse cannot
be for a borrowed power. The existing `retained_iff` supplies the
row without any lender. Thus under stability, withdrawal has exactly
the force of the cause premise. Defending withdrawal merely by
assuming that premise would be circular. The application `causalScope`
uses only the forward inference.

The best rationale for stability is a capacity belonging to the
holder by its constitution, tested only in variations preserving
that constitution. Withdrawal is credible for a separable input
that can be switched off without changing the holder and with no
substitute. The proof does not derive this separability from the
absence of an edge. A theory making the two invariably present
under a common condition must supply a reason for permitting the
withdrawal, even if neither causes the other’s esse.

## The same plural rival with a loan

Result `2c13da52` includes the earlier exercise controls
`7fc91934`. In their plural graph S and B give R its esse. B also
gives P its esse. S is highest in the comparison and misses P.
Focus on the test in which both contributions to R are indispensable.

The new rows keep those contributions exactly. Alongside any old
row, a separate switch records S lending to B for B’s contribution
to R. B can exercise only with the switch on. S can lend without
making its own direct contribution, and B can have the power
without exercising it. Each old row extends by turning the switch
on. Consequently removing either direct contribution can still
defeat delivery while the other remains. This separation matters.
Identifying S’s two exercises would lose the row in which B acts
without S’s direct contribution.

| Graph and allowed variation | B’s capacity for this exercise | What fails |
| --- | --- | --- |
| Plural, switch can be off when B is idle | Only with the switch on | Stability and the cause premise |
| Plural, switch always on | Only with the switch on | Withdrawal and the cause premise |
| Plural, switch can be off when B is idle | Always present | One bearer |
| Standing, switch always on | Only with the switch on | All route premises hold |

In the first two tests S alone exercises retained powers for R.
There is an actual lender and B’s power is present in the actual
row, so borrowing holds nonvacuously. In the third, B can keep its
power without a lender. The cause premise is then silent about B.
In the last, S causes B’s esse by the standing assignment, so the
condition calling for withdrawal does not arise. The model
illustrates compatibility. It supplies no reason to infer that
assignment from the restriction on rows.

An exercise record here gives the lender’s contribution to the
holder’s exercise. The loan alone need not suffice for the exercise.
The switches describe tests under fixed actual causal assignments,
without facts about other possible worlds. The interpretation of a
record as productive, the completeness of the network for this
recipient and the existence of independently variable exercises of
these kinds in the giving of esse all remain open. No direction
of causation follows from the switches.

## Provisional judgment

The strongest plural account here accepts a genuine contribution
from S to B’s efficacy. B has its own being and needs that input
only for the task of giving R its being. The first test gives this
proposal a precise cost. It allows B to lose that power while B’s
own esse is held fixed. This is intelligible for a power acquired
by an already existing bearer. For example, an unpowered tool can
keep its structure while lacking the supplied energy for a stroke.
The example distinguishes a capacity for receiving an input from
the resulting working power. It establishes nothing about the
production of esse. A basic law coordinating the two contributions
to R would still need an account of its applicability.

I would keep this rival live. The case for one bearer is strongest
if the contributions to R derive their efficacy from one exercise
of retained power through instruments. The rival can grant even
one such bearer without granting a common cause at esse. Neither
inductive supply nor the unity of the result resolves the issue.
I would revise this judgment if the power **for this contribution**
could be shown to belong to B in virtue of its very being and the
absence of any contributor causing B’s esse warranted withdrawal
without substitution. A generic power to act leaves the first of
these tests unanswered. An alternative next test is whether a
bearer having its own esse can receive a new efficacy of this kind
without a change in what accounts for that same esse.
