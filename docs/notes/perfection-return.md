# Can the source of someone's existence learn from them?

[Analyst formulation for #143](../../corpus/attempts/df4cd282-db10-45e7-b690-c4a031acd289.json).
Attribution deferred. The target is
`b26c10a0`, used in the [producer route](producer-transfer.md) to
`8626f8a5`. The [Lean declarations](../../TruthCore/Causality/PerfectionReturn.lean)
and [proofs](../../TruthCore/Results/Causality/PerfectionReturn/Solution.lean)
use one grades frame. The question concerns the cause of an actuality
(CAUSE_2), including mediated responsibility where justified. The [earlier
scope comparison](causal-perfection-transfer.md#scope-and-structural-properties)
explains why enabling the activity alone leaves that responsibility open.

## What changes if we exclude a return?

Take a cause of the esse of every other bearer of esse. Suppose it gives a
distinct recipient esse and the recipient has a perfection. Two rules make
different claims about this same pair and respect.

- Transfer `b26c10a0` says the source causes the perfection in the recipient.
- No return `8aa21d70` says the recipient does not cause the perfection in
  the source. It covers the case where the perfection is esse as well.
  It leaves exchanges between ordinary recipients unrestricted.

In the skill example, a teacher receives esse from the source. May that
teacher be the cause of skill in the source? Teaching makes the direction
of the question clear. It does not settle whether anything gives esse
or whether formal and eminent possession of skill can be compared.

The forward proof `6b897a4e` needs four further premises.

1. Preexistence at the universal source (`60176223`) gives the source
   the recipient's perfection. This uses one IN_ACT_4 predicate throughout.
   The stronger `64498e7e` is available via
   `universalPreexistenceOfPreexistence`.
2. Suppose anyone exceeded the source in this perfection. The grade
   premise `6c27657f` yields a maximal bearer, meaning someone who has
   the perfection and whom nobody exceeds. This bearer is distinct from
   the source by the proposed comparison.
3. By `7067553d` this bearer has esse, so receives it from the source.
   By the genus rule `d9fad785` this bearer gives the perfection to
   the source, contradicting no return.
4. Thus nobody exceeds the source. It is itself maximal, so the genus
   rule makes it a cause of that perfection in the recipient.

The Lean application `excludesSecondaryOnly` uses the existing
`mereConservation_excludes` to rule out the rival `e3da0672` under
these four premises and no return.

The proof needs no decision about whether a higher bearer exists.
It also does not need a unique greatest bearer. Both rules about maxima
range over all respects, including skill, and apply to the weak notion of
maximality just given. That is more than the respective esse instances
`e4e6b0cd` and `da09703b` in the producer route. The argument through
total causation and modes in `Round2PerfectionPrimacy.universalCauseTransfers`
uses a different set of premises.

The converse `523bd181` assumes that causing a perfection in another
entails being more such (`d5a94eb1`) and that each comparison is
asymmetric (`a4814f25`). Under transfer, a return would then give
opposing comparisons in the *same* respect. The esse-only instance
`cffad050` does not provide the two comparisons in skill. With all these
background premises in force, the two rules stand or fall together.
Using this converse to obtain no return would add no independent support
for transfer. Likewise, deriving `60176223` from transfer and possession
and then using it to recover transfer would be circular.

An alternative argument `b5231256` applies the explicit bridge
`e0088de9` from causing a perfection in another to causing it efficiently,
once for esse and once for the other respect. It uses `0566122f`, the
prohibition of mutual efficient causation even across respects. This
is a much wider prohibition than the one the proof needs. We can
consider both premises separately from the grade argument. In the
concurrent table we even take efficient causation to have the same
extension as CAUSE_2 and check both premises. This assignment supplies
no general justification for moving between senses. CAUSE_2 here
carries no time index. The efficient cause in `69c0b23e` acts here
and now. A teacher's earlier contribution to a lasting skill does
not by itself justify applying the bridge in both directions at one time.

The recorded route to `0566122f` through `47b151ca` and `c0d99549`
raises a further difficulty. The latter requires dependence for
being on an efficient cause in *any* respect. Dependence on a teacher
for a particular skill would have to involve dependence on the
teacher for existence. The distinction between teaching and sustaining
a person is precisely what this route must address.

## Where the proposal fails

The controls `8b935c1d` keep preexistence at the universal source,
actuality implying being, strict causal ascent within each respect,
and asymmetry. Both respects are actual in every role. Each negative
case instantiates the recorded rival `e3da0672` by giving a specific
secondary cause responsibility for a perfection the source does not give.
The rival requires a giver distinct from the source. It allows that
giver to be the recipient and does not require uniqueness. The examples
exhibit a separate teacher. The general exclusion works even for the
weaker condition in `e3da0672`.

| Interpretation | No return | Attainment given comparison | Genus rule | Transfer |
| --- | --- | --- | --- | --- |
| Concurrent, four roles | Yes | Both respects | Both respects | Yes |
| Secondary only, four roles | No | Both respects | Both respects | No |
| Three tiers | Yes | Both respects | Esse only | No |
| Unbounded skill | Yes | Esse only | Both respects | No |

The first two use the [same two tables](producer-transfer.md#two-answers-about-skill).
In the second the producer gives skill even to the source of its esse.
The skill ranking changes too. In the third, we put the existing
`tierMore` ranking on each respect of the conservation example `715bb19c`.
The highest individual supplies esse. Only the middle one gives skill
to the lowest. This preserves a maximum in skill while denying that
rank alone confers causal responsibility. In the fourth, zero gives
esse to all positive integers. Each positive integer receives skill
from its successor. Skill increases without bound. The rule about what
a skill maximum causes holds vacuously. These interpretations test the
formal assumptions, leaving the applicability of the examples open.
The automated omission search could not handle the time field in
the shared frame. The explicit Lean proofs supply the witnesses.

## Provisional judgment

The best case for no return starts with a source that is independent
even in its particular actualities. An effect that determines an
actuality of the source would compromise that broader independence.
The proof through efficient causation makes one precise account of
that commitment available. The [necessary actual root](producer-root.md)
only excludes actual concrete support under the selected grounding
relation. It gives no immediate ban on being taught. A source could
sustain the teacher's existence without depending on the teacher for
its own existence. This distinguishes the objects of dependence.
An argument that the source has no receptive capacity for a further
actuality would have to apply to this same source without already using
transfer.

Even granting no return, the tier model illustrates the main cost.
Skill comparisons track proficiency. Teaching also requires an activity
reaching the learner. Ranking alone records no such activity. A reason
to treat every highest degree as causally active in every other bearer
would need to explain that connection. A proponent can reply that the
relevant order concerns derivative participation. This would require
evidence that the degree order actually tracks participation in a
source's activity, including in the case of learning. Defining it by
the causal conclusion would supply no new warrant.

I therefore retain the argument as a conditional exclusion of the
secondary-only account under the full forward premises. I do not take
the grade argument to defeat the tier account on shared grounds.
Reassess if independent support connects maximality to the exercise of
causal power or connects actual rootedness to immunity from receiving
any perfection. Neither outcome by itself identifies the source as GOD_4.
