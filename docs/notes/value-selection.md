# Does a value ranking settle who exists?

Analyst formulation for #2145, X1. Attribution deferred. The target is
`b19ffd92`, one concrete individual present at the selected world and throughout
its accessible worlds. The rival `8828e960` has a concrete population there but
each actual concrete individual is absent somewhere accessible. Both concern the
same individuals across worlds. See [the stopping comparison](abstract-value-foundation.md)
for the separate question of reasons.

## The additional demand

Suppose a rule specifies exactly one complete outcome from the value comparisons
alone. Changing candidate names throughout should carry the answer along with the
names. If an exchange leaves every comparison in place, the output of such a rule
must survive the exchange. This motivates `ac744eb8` as a **necessary test** of that
proposal. It applies to the actual outcome at each world. A value principle might
specify only which alternatives qualify. Even when eligibility survives the
exchange, an individual draw or exercise need not. No premise about reasons implies
this test here.

The symmetry group comes from the binary ranking alone. Its action is on
candidates (`X`). It can send a candidate to one with different members.
The membership table and individual identities (`B`) stay fixed. A further
condition that appeals to the members can distinguish outcomes tied in the
ranking. Its warrant would have to be assessed with the further information
specified. Conversely, invariance at each world permits a change of decision
between worlds even when the ranking stays fixed.

## Lean results

[Research attempt](../../corpus/attempts/b216b16f-86d9-438e-b993-359c35fb3648.json) for the two results below.

[ValueSelection](../../TruthCore/Explanation/ValueSelection.lean) uses the X1
`ValueAccount` and Mathlib's `RelIso`. The ranking is a relation with no assumed
order axioms. The earlier `ImitabilityPlurality.RankingRespectsDescriptionSymmetries`
compares a supplied description to a ranking. Here the ranking is the input and
the realized population is the question. In the
[proof](../../TruthCore/Results/Explanation/ValueSelection/Solution.lean),
`unique_closed_fixed` applies because exclusivity gives uniqueness and
`InvariantRealization` gives closure. Under REALIZATION_LAW_2 each realized
candidate is therefore an undominated one fixed by every symmetry. If each
undominated candidate moves under some symmetry, the combination fails on
every nonempty world domain. The symmetry can depend on the candidate.
With no worlds the universal requirements hold vacuously. With worlds but
no realizations, exclusivity and invariance hold but REALIZATION_LAW_2 fails.

`necessaryConcreteOfInvariantMaxima` adds a conditional route to `b19ffd92`.

| Premise | Role |
| --- | --- |
| `72b709be` | Each world realizes something and realizes only maximal candidates. |
| `ee77f0af` | Each world realizes at most one candidate. |
| `b29544e1` | Existence at a world agrees exactly with membership in some candidate realized there. |
| `ac744eb8` | Every permutation preserving and reflecting value comparisons carries realized candidates to realized candidates at that world. |
| `3853f342` | One concrete individual belongs to every maximal candidate fixed by every such permutation. |

Restrict the candidate domain to those fixed maxima. The restriction loses no
realized candidate. This lets `valueNecessitated` establish that the common
member exists at each world. No uniqueness of the common member, productive
power, underivedness or personal character follows from the conclusion.
The proof leaves the profile's grounding relation arbitrary.

## How the models discriminate

`selectionCertificate` uses two worlds, each accessible from both, with two
individuals. Concreteness is a supplied predicate. It holds of the whole
roster in these examples. No link to CONCRETE_AND_ABSTRACT_6 is proved.
Outcome c contains the first alone, d the second alone,
z both and omission neither. The imported `GoodFavouring` table in scenario
`actual` supplies the first ranking. The other rankings are stipulated strict
comparisons. No ranking is derived from the size or worth of a population.

| Ranking | Test | Result |
| --- | --- | --- |
| c and d each above z and omission, no other comparisons | Exchange c and d | Every maximal candidate moves. The exclusive permissive law cannot also have invariant realization. |
| c above z and omission, no other comparisons | Realize c then d, or c twice | c and d are both fixed. Both assignments are invariant, exclusive and permissive. Only the second has a necessary concretum. |
| c and d each above omission alone | Realize z twice | z is the sole fixed maximum. Both individuals belong to it. No individual belongs to all maxima. All five premises hold. |

The first ranking also admits the two assignments in the second row when
invariance is dropped. In each pair, the ranking, membership, access, actual
realization and actual existence agree across assignments. Existence elsewhere
changes along with realization. The changing assignment uses exactly
`Control.prof Control.bareE` with both individuals concrete, as in X1 row 12.
The interpretation of that row's law fact as this particular ranking and rule,
and of its act fact as the realization of c, remains an open application. No
reason relation is recovered from the ranking.

In the first row the personal `rational` and impersonal `goodGeneral` profiles
give the very same comparison by construction. The obstruction applies to
either interpretation under identical constraints. These tables encode neither
a person nor an act of deciding. The second row shows why satisfaction of
invariance by itself does not establish that value uniquely determines a
population. Two fixed candidates can differ in where they stand relative to
the lower candidates without either outranking the other.

## Provisional judgment on 2026-12-11

The first row counts against a unique choice specified by comparisons alone
on the displayed ranking. A permissive account that treats actual realization
as a further contingent fact survives. It can even respect every symmetry on
the second ranking. Its unresolved task, if a contrastive explanation is sought,
is to say why c continues to be realized instead of giving way to d. Calling
the choice personal offers no comparative gain when only the ranking is
supplied. An independently identified exercise could supply further information.
The same opportunity stands for a further impersonal condition.

Common membership only among fixed maxima suffices under the other assumptions.
The last row shows how this can help when membership across all maxima fails.
There is no independent evidence here that actual concrete alternatives have
such a common member. Reassess if a reason for common membership can be given
without first assuming a necessary individual, or if a proposed rule identifies
additional features that settle one of the displayed choices. The models test
formal interpretations. They supply no evidence that those populations are
metaphysically possible.

## When the maximal candidates have the same lower set

[Attempt 571e8353](../../corpus/attempts/571e8353-95c6-4149-a1e8-0a0329d78c30.json)
tests a restriction on the ranking that rules out the second row above.
[Definitions](../../TruthCore/Explanation/ValueSelection/Maxima.lean) and
[proofs](../../TruthCore/Results/Explanation/ValueSelection/Maxima/Solution.lean)
remain analyst formulations.

The lower set of x consists of the candidates x outranks. Premise `c5c584d0`
asks every pair of maximal candidates to agree on their lower sets. It makes
no comparison between their populations. A reason to expect agreement is a
common scale on which a candidate ranks higher exactly when its score is
greater. More generally, suppose that whenever x outranks z, then for every y,
either x outranks y or y outranks z. If y is maximal the first alternative
is impossible. That proves agreement by applying the condition in both
directions. The score and general condition are each sufficient. Only
agreement enters the selection proof.

In the proof of `78808cbd`, `uniqueMaximum` exchanges the realized maximum
and another maximal candidate while preserving every comparison. No candidate outranks either, and they outrank the same candidates.
Under the earlier `72b709be`, `ee77f0af` and `ac744eb8`, the realized candidate
is maximal and fixed by every such exchange. Thus at any world with those
conditions it coincides with every maximal candidate. Given `b29544e1`, any
individual present anywhere is present everywhere. The conclusion excludes
`8828e960` for **every** supplied concreteness predicate. It also rules out
a witness to `c94b5446` on the same roster with the same `ExistsAt` and
accessibility relation. This concerns variation in
individual existence. No result forbids variation of all other facts.

The constant c assignment under `better .cBetter` satisfies the premises, with
one individual present and another absent at the selected world. The changing
assignment under `isolatedD` satisfies the other conditions with bare X1, since
c outranks z and d does not. These structural controls show the role of the
order premise. In the first, the fixed roster includes an individual absent
from the population at world false. Both the roster and the domain of worlds
are `Bool`. Neither control interprets an agent or establishes a possible
population in reality.

Result `2a2ba3d3` supplies the common member `3853f342` from the same
conditions and the population premise `56f68b40`. It instantiates the
concreteness predicate by `HasEsseInRe InAct esse` (CONCRETE_AND_ABSTRACT_6).
Which individuals meet this condition is a separate application. Membership
of the witness in the realized candidate now gives membership in every
fixed maximal candidate. On that same predicate and account, this feeds
`7fd2415a`. The selection conditions are shared throughout. Neither the
existence of a concrete individual nor the existence of a necessary
individual results from a comparison of value alone.

**Revised assessment, 2026-12-11.** For a proponent using one scale for
the whole population, the changing model with `isolatedD` is unavailable.
The alternative of an invariant rule of eligibility with an outcome that
need not be invariant survives even on one scale. In the first ranking above,
assign c and d the higher score and z and omission the lower score. The
changing assignment still realizes only maximal candidates. The further claim
that the ranking alone picks one outcome now needs an account of how to break
this symmetry. Incomparability is a different escape when distinct goods
lack a common measure. It is effective in the checked `isolatedD` example
because the two maximal candidates differ in their comparisons with z.

A personal choice subject to the same constraints also excludes **every**
contingent individual. It is the full selection argument's premises that
conflict with the existence of even one contingent individual on the same
roster, existence and accessibility data. A necessary individual by itself
can coexist with other individuals that are contingent. A proposal that an exercise selects freely among tied candidates
can deny invariance of the outcome, just as a permissive value law can.
No comparative preference between the accounts follows. Reassess upon a
defence of the common scale or of equal lower sets without a common scale,
and upon a reason for demanding invariance of outcomes from one account
that respects the other's proposed extra inputs.

**Application to the producer derivation.** The worked Lean lemma
`excludesProducerInput` in the same Solution applies `78808cbd` to a
`ValueAccount` and `arenaOn` built on the identical profile. Under
`c5c584d0`, `72b709be`, `ee77f0af`, `ac744eb8`, `b29544e1` and coherence
`dfee0762`, it excludes `ef6ba28b`. Coherence carries truth of the
individual's existence fact to its presence at the selected world, then
carries presence at the alternative world back to truth there. No reason
or producer principle is needed. This is a Lean application of the
certificate outside its frozen type. The producer derivation `b843d79e`
and this route cannot be counted as jointly applicable with those inputs.
