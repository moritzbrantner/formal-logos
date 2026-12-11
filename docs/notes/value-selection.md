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
