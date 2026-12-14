# What can success in a search tell us about the beginning?

Analyst comparison for #143, 2026-12-12, from `3c56c6663`. Attribution deferred.
[Lean questions](../../TruthCore/Explanation/AncestrySearch.lean) ·
[Proofs](../../TruthCore/Results/Explanation/AncestrySearch/Solution.lean) ·
[Records](../../specs/ancestry-search.toml) ·
[Attempt](../../corpus/attempts/bd9c3769-b26a-4959-91c0-3ed0ad707211.json)

**I would suspend judgment on a necessary beginning from the successes
alone.** The most informative positive finding here would be a verified
end of the chain. That would license a conclusion about transmission from
a source. It would leave the source's necessity a separate question. There
is also a serious case in the opposite direction. Given suitable
probabilities on measurable claims, continued disclosures can favor
explanations for all contingent existences while counting against the
descent premise used to reach a necessary individual.

## Same checks, different answers

Take the [ancestry premise](existence-ancestry.md) A (`a96fb7a4`) and
determination D (`e3912d37`). A asks for a nonempty path of reasons to
each contingent existence fact from the existence of a concrete individual
or a contingent existence fact. D asks, when there is a contingent
existence fact, for one with true earlier existence facts and inclusion
of its bearer in every solution of the source and transmission equations.
`ContributionDescent.forced_iff_path` connects this inclusion to
reachability from a source. N (`b19ffd92`) asks for a necessary concrete
individual. R (`d516423a`) adds that the witness has no actual concrete
ground at the selected world. Grounds elsewhere and uniqueness stay open.

In `finiteEvidence` (`74e9dba7`) all readings share a population indexed
by the natural numbers, individuals designated concrete throughout,
and three mutually accessible worlds. All are present at a. At b, 0
and 1 are present plus a supplied set K. At c, exactly those with index
at least 2 are present. Only existence facts occur, one per individual,
true exactly at presence. An immediate reason at a is a supplied
explanatory contribution between those facts. It need neither guarantee
the outcome nor describe a productive act. Actual grounding among
individuals has a separate input. The causal and temporal relations in
the auxiliary frame are empty. This restricts the interpretation. A
gap here could have reasons of another kind in a richer inventory.

For any finite set of recipients, learn the **complete** list of immediate
reasons for each i on the set. It consists of the existence of i + 1.
Even grant evidence of each checked recipient's possible absence.
`SupplierAudit.sameFiniteLists` gives one x at least 2 above all the
checks. Fix it across these readings. Both endings use the successor
below x, x itself above x, and no input to x. The regress uses the
successor everywhere. In this table grounds follow the same pattern as
reasons at a.

| Reading | K | Checks | x persists | A | D | N | R |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Necessary beginning | {x} | pass | yes | yes | yes | yes | yes |
| One brute contingent beginning | empty | pass | no | no | yes | no | no |
| Endless nonrepeating succession | empty | pass | no | yes | no | no | no |

The witness x can change when more checks are added. No single ending
fits all lengths. These are witnesses within a larger space of readings.
The table gives neither exhaustive alternatives nor equal probabilities.

* The brute account can explain the same products from the same
  contributor. A method that finds the contributor to each product
  can work perfectly on those products while leaving its starting
  contributor unexplained. The latter is exactly the exception
  `AncestryEvidence.OneBrute` and costs this account A.
* The necessary account removes that outstanding contingency. This
  matters if a proposed resolution has comparable independent modal
  support. The [comparative reason](foundation-preference.md) `39a625e4`
  then counts for belief in the persistent account because it removes
  a question without a loss of warranted coverage. `finiteEvidence`
  applies `FoundationPreference.sensitivity` on the two endings and
  checks that the preferred content holds exactly with R there. The
  equal-support assessment is supplied in the earlier investigator's
  table. The searches give no such assessment. Applying this comparison
  to the regress would require a further argument.
* The regress gives every individual an earlier reason. That is a
  positive feature for anyone who values answering each local demand.
  With no source the empty set satisfies the transmission equations.
  This defeats D here. A demand for source transmission discriminates
  against this account only with grounds to impose it in this domain.

Could the return of individual 0 establish who must be there? At b,
1 explains 0 and has no earlier reason in every reading. That role can
be filled even where x is absent. At c there are no links. The
[detector test](detector-return.md) `DetectorReturn.extensions` gives
`Uniform` in every reading. Each world shares an individual with a,
which contains everyone. This allows a power assignment for all
monotone population properties on each frame. Such modal compatibility
supplies no evidence of productive ability or the identity of a producer.

The [two aims of inquiry](inquiry-presence.md) are to avoid error and
answer correctly. By `InquiryPresence.inquiry`, on each of the five
questions even suspension survives alongside both categorical answers.
No single answer improves on another in every live case. Using
`DetectorReturn.loss` instead, the worst loss is 2 for either categorical
answer, 1 for suspension. I favor this precaution here because a false
affirmation and a false denial would each settle an unresolved premise
in error, and we have no defensible rates to discount either risk.
Worst loss ignores the gains from being right often. With justified
weights, the following rival standard can use those gains.

## What would change the verdict?

**A confirmed end.** In `terminal` (`cb661417`), learn the lists below
x and establish that the list at x is empty. Leave all higher lists and
all actual grounding open. Assent to D alone among its three answers
survives the two-aim test. A source reaches 0, whose absence at c makes
it contingent. Each further result uses the same x at least 2.

* Absence at b licenses denial of A by `AncestryEvidence.denial`. R
  remains unsettled because another individual, even x + 1, could be
  persistent and without actual grounds.
* Presence at b licenses N since this x is present at a and c by
  construction. A further gap at x + 1 can still defeat A. Endless
  grounds can still defeat R. Establishing an empty list of concrete
  grounds at x as well licenses R.

Thus the useful test concerns the beginning itself. In a larger frame,
presence at one other world would leave the rest of accessibility open.

**Continuing disclosures.** In `learning` (`1e2a03b3`) give a probability
measure to alternatives mapped to readings. Let Eₙ mean matching the
first n recipients and E∞ mean matching every length. With measurable
Eₙ and positive probability of E∞, the conditional share μ(E∞)/μ(Eₙ)
tends to one. Each reading in E∞ gives A and denies D by
`ContributionDescent.sourceOnPath`. If each check also establishes
contingency, E∞ excludes every witness for N and R. Without those
extra checks even all the reason lists together leave N and R unsettled.
One witness retains 2 at b, gives it an earlier reason but no actual
ground, and so separates the two relations. Equating or otherwise
linking those relations would require a further premise.

Use loss 0 for truth, 1 for error and k for suspension with 0 < k ≤ 1/2.
This gives positive value to answering correctly while keeping suspension
at least as good as an even gamble. Let B be the set of alternatives
where the joint answer holds, using A and denial of D, with denials of
N and R added in the version with contingency checks. Beyond some finite
depth assent to **every measurable event containing B** beats both rivals
in conditional expected loss. This covers B itself if B is measurable.
Measurability of the reports ensures measurability of E∞. It leaves open
whether B is measurable because other readings can give the same answer
without matching every report. The common lower bound comes from E∞,
so no combination of separate high probabilities is needed.

For such a measurable consequence, the [investigator argument](investigator-assent.md)
`InvestigatorAssent.reason` supplies force for believing that content
and none for the opposite from that same consideration, given its
accuracy standard, ordinary role and goal-relative force. The finite
answer space must represent the event exactly and assign it that
conditional probability. Other considerations could override it. No
actual belief, unconditional norm or truth of the answer follows.

**Sensitivity to the initial weights.** In `weights` (`89c3f890`), for
any proposed cutoff n give 19/20 to the necessary beginning at n + 2
and 1/20 to the endless succession. Fix this pair while updating.
Both pass the first n checks including contingency. At k = 1/10 the
example investigator has a reason for R even though its designated
actual point is the regress. At sufficient depth the denials of D and
R each win. There is no common finite cutoff across these examples.

Instead draw d from a geometric distribution with parameter strictly
between zero and one and use a persistent beginning at d + 2. Every
finite report still has positive probability. Every reading satisfies
D and R. The joint continuing answer holds nowhere. Its event is empty,
measurable and has conditional probability zero after each finite report.
Thus dropping the positive limiting mass assumption can destroy the
guarantee. The example gives no necessity theorem
for other ways of supporting the joint answer. Neither distribution
is offered as an estimate.

## What if reports can be wrong?

`reports` (`b3a3576e`) tests either claim C on the same readings.
The [individual test](../../corpus/definitions/e59028cf-6265-4a13-805f-ff49683ff319.json)
`item` allows additional immediate reasons wherever it asks for one.
Only the end calls for a complete negative finding.

1. Every individual has some earlier immediate reason. Even cycles can
   satisfy this test. It gives A and denial of D in this population.
2. Each i below x has i + 1 as a contributor, possibly alongside others,
   and x has none. For x at least 2 this gives D. If x is absent at b
   it also gives denial of A.

Assume measurable reports and measurable individual tests. Now C is
measurable as a countable intersection. For any report E with positive
probability let J = μ(E ∩ C) and
F = μ(E ∩ ¬C). These include the prior weights. **Assent to C beats
denial and suspension exactly when (1 − k)F < kJ.** For positive
priors on both sides and positive true-report likelihood, the ratio
of false-report to true-report likelihood must therefore be below
k/(1 − k) times the prior odds for C. At k = 1/10 the bound is F < J/9.
An absolute decrease in F is insufficient if genuine continuations
also go undetected and J shrinks faster. A single hidden link at x
can make an empty return look exactly like a true end. Repeating the
same inspection through the same obstruction need never expose it.

For nested reports with positive mass on reporting indefinitely, it
suffices that for every fixed item the probability of reporting while
wrong about that item can be made arbitrarily small. Then each failure
in the intersection has probability zero. The population is countable,
so the union still has probability zero. The eventual loss comparison
and conditional reason for belief apply to C and its measurable
consequences. No independence of inspections is assumed. A positive
mass of cases with an input at x hidden through every report of an end
there blocks this sufficient limit argument. Even then a particular
report can meet the loss bound if F is small enough relative to J.

**Application remains open.** A closed register with independently
verified coverage could justify an empty list within its scope. Test a
search method against cases known from a second record, including
withheld contributors and genuine stops, at varying depths. Estimate how
often it reports an end on each, and how often a genuine continuation
remains visible. The same selection by depth that hides hard cases
from the search can hide them from its calibration. Require independent
access to those cases before transferring the rates. The
[previous panel test](ancestry-evidence.md) already isolates contact with
an exception. Here both correct reporting and false positives matter.
No such register of existence facts, warranted odds on indefinite
matching, or method of tracking a bearer across all accessible worlds
is supplied. Reopen the verdict with evidence for those bridges or an
independent reason to require transmission from a source. The success
of local inquiry counts once throughout.

## Relationship to the earlier search

[`SupplierAuditLikelihood.PrefixComparison`](../../TruthCore/Causality/SupplierAuditLikelihood.lean)
already compares a fixed distribution over source depths with an endless
chain. Here `compatible` uses `SupplierAudit.auditFrame` on arbitrary
finite checks with an optional modal observation, and `terminal` takes
`TerminalMatches` directly. The new comparison allows arbitrary actual
reason and ground relations with independently varied presence at b.
`Unsettled` joins the existing permission and loss tests on any set of
readings. `Force` requires the question in that space and the investigator's
finite event to agree. `item` separates what a report says from the event
of receiving it. These distinctions let the same tests reach A, D, N and
R without assigning a probability to each answer separately.
