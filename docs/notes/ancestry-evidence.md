# When finding explanations favors ancestry

Analyst comparison for #143, attribution deferred.
[Statements](../../TruthCore/Explanation/AncestryEvidence.lean) ·
[Proofs](../../TruthCore/Results/Explanation/AncestryEvidence/Solution.lean) ·
[Attempt](../../corpus/attempts/644b17f4-4848-417d-ac5b-1b2ac40abb11.json)

## The disagreement

[Ancestry](existence-ancestry.md) (`a96fb7a4`) requires an earlier
existence fact on a path of reasons to **each** contingent existence
fact. The earlier fact must itself be contingent or concern a concrete
individual. A report that someone found a regularity, a reason of some
other kind or evidence for believing that the individual exists falls
short. Reasons here answer why something obtains (EXPLAINS_1). The
path can pass through other facts. No link has to guarantee the outcome.

The rival `OneBrute` gives one contingent existence fact no reason and
meets the same ancestry requirement everywhere else it applies. This is
one specific denial. A gap could instead have reasons lacking the
required ancestor, as in the [bare value profile](existence-ancestry.md#what-bare-x1-must-do).
The comparison is conditional on the specified pair. It offers no
probability for their disjunction among wider possibilities.

The restricted account has a rationale for its boundary. To explain a
product one can trace changes in already present contributors. A
foundation taken as the starting condition of those processes provides
such contributors. The very same tracing procedure presupposes the
starting condition when applied to a product. Applying it to the
starting condition itself would require a further process with earlier
inputs or another kind of explanation. This distinction supports the
rival's expectation of downstream success while leaving its positive
claim that the foundation has **no** reason open. The rival pays by
taking that contingent existence as given. The defender of ancestry can
press for an account even there, since why that individual exists
remains intelligible and the required path can be indirect. The
intelligibility of the question alone guarantees no path.

## What should change an accuracy-directed judgment?

Result `e62cae52` uses the Bayesian comparison of `82e41e84` and the
expected squared error of `49eb8702`. Fix an initial probability p
strictly between zero and one for the ancestry profile. Take a finite
random choice among indexed sets of questions, called panels. Each question
concerns an individual whose existence fact is contingent under both
accounts. Match individuals and meanings across accounts in applying
the test. Lean holds the target indices fixed and allows different
interpretations. The investigator learns just that the whole selected
panel was reported successful. An investigator who knows which panel
was selected has more information and should condition on that too.

Use the same sampling scheme and reporting method on both sides.
For each index specify its chance of a success report given coverage
and given a gap. Allow imperfect discovery and false positives. Assume
the first chance is at least the second. A method that checks path
witnesses and rejects missing links gives a rationale for this direction.
Giving the same chances under either hypothesis once panel and coverage
are fixed needs a separate defense. If one profile made paths harder to
find even downstream, these common chances would be inappropriate.

Let L be the likelihood under ancestry. With both likelihoods positive,
the rival's likelihood is L − d. Each panel including the brute case
contributes its selection probability times the difference between
the two reporting chances to d. All other panels contribute zero.
A single joint chance per panel allows dependence among searches.
Sampling weights are nonnegative and sum to one. The conditional
chances lie between zero and one. Normalization and the outer bounds
support the probability interpretation. For the sign of d the proof
uses nonnegative weights and the ordering of reporting chances.

- `AccuracyGain` holds exactly when some panel of positive probability
  includes the exception and is more likely to report success with
  coverage. In that case confidence goes up and keeping p incurs greater
  expected squared error than updating. At d = 0 the posterior stays p.
- `PreferYes` holds exactly when pL exceeds (1 − p)(L − d). This
  compares two answers to the question whether ancestry holds. Each
  incurs one unit of error if wrong and zero if right. An investigator
  seeking the smaller chance of error in a forced choice has a reason
  to give the first answer under that inequality. A sufficiently low p
  can still favor the rival despite an upward revision.

The benchmark gives symmetric weight to mistakes about the same
content. For confidence reports the error of departing from the
conditional probability increases by the squared distance, as shown
by `EpistemicAccuracy.regret`. This is a reason to follow the conditional
assessment **if** the distribution represents the evidence well. A
coherent guess about the chances cannot certify its own calibration.
The forced choice leaves suspension for the additional test below. [Actual inquiry](actual-inquiry-presuppositions.md) distinguishes
having such a reason from access to it and actual assent.

## Check on the route to a necessary root

In `0fa66168` every positive integer exists only at the selected world.
In both profiles the existence of 1 explains that of every larger
integer there. The first adds 0 at both worlds and its existence explains
that of 1. The second leaves the existence of 1 brute. All candidates
are designated concrete. Both profiles have coherent existence facts
(`dfee0762`), factive and locally well-founded reasons (`b0a92232`),
a contingent existence fact (`ef6ba28b`) and the support path premise
(`2aa97789`). The latter holds vacuously because there are no grounds.
Causes are empty too. These are stipulated roles for indices.

| Report of success with perfect checking | Likelihood under ancestry | Likelihood under the rival | Posterior for ancestry from equal initial chances |
| --- | --- | --- | --- |
| Test 2 through k+2 | 1 | 1 | 1/2 |
| Test those same individuals and also include 1 with chance 3/4 | 1 | 1/4 | 4/5 |

The second design sometimes omits 1 and its report can then be true
under the rival. The numbers illustrate the comparison. They are no
estimate of any real search program. The first profile gives a necessary
actual root (`d516423a`) by `ExistenceAncestry.actualRoot` (`5797c524`).
The second has no necessary concrete individual present. The two
`tests` relations target the same premise used by the well-founded
(`a1c77aeb`), local descent (`d06d58c5`) and transmission (`ecd8ed55`)
arguments. This gives one check of their shared premise. The
epistemic preference supplies none of their ontic premises.

## Ancestry against its denial and suspension

[Applications](../../TruthCore/Results/Explanation/AncestryEvidence/Applications.lean)
extends the comparison beyond a single brute case. By `denial`,
the exact negation of `a96fb7a4` is a contingent existence fact with
no incoming path of the required kind. It can have reasons. There
can be many such facts. The absence of any reason would suffice.

In `againstDenial`, assign weights summing to one to a finite family
of interpretations conditional on denial. Each interpretation may
locate its exceptions differently. On the common target roster and
reporting protocol, all profiles satisfying ancestry give the same
likelihood because every panel is covered. Choose any one as the
affirmative representative. In the mixture on the other side the
report never lowers the probability of ancestry, and raises it
**exactly when** a denial profile of positive weight has some exception
on a panel of positive probability with a strict reporting difference.
Finding one such profile need not distinguish ancestry from the
best protected denial profile individually. A rival that places
every exception outside the tested domain still predicts success
just as well as ancestry. Giving that rival all the weight on the
negative side eliminates the gain.

This comparison covers arbitrary individual patterns of denial.
A probability judgment against denial as a whole requires a defensible
distribution over the alternatives, including inaccessible exceptions.
No finite list is declared exhaustive. A different target ontology or
a disagreement about which targets are contingent needs a justified
mapping before the common sampling assumption applies.

For a posterior q and a cost k of suspension independent of the answer,
take 0 < k ≤ 1/2. Then suspension costs at most the error expected
from a fair guess. This reflects a goal of returning correct answers
while making a mistake worse than returning no answer. Someone
concerned only to avoid error can set k to zero, in which case neither
fallible answer beats suspension. No particular positive k follows
from the bare aim of truth.

`answerCosts` compares the same endpoint errors to k. The affirmative
answer strictly beats denial and suspension when and only when q > 1 − k.
Denial strictly beats both when and only when q < k. Suspension strictly
beats both for k < q < 1 − k. Boundary equalities give ties.
`workedCosts` applies these comparisons to the likelihoods above.

| Search and starting probability of ancestry | Posterior | Strict preference |
| --- | --- | --- |
| Downstream only, 1/2 | 1/2 | Suspend below k = 1/2. All three tie at 1/2. |
| Wider, 1/2 | 4/5 | Accept ancestry above k = 1/5. Suspend below. |
| Wider, 1/10 | 4/13 | Deny ancestry above k = 4/13. Suspend below. |

The last row shows how contrary background evidence reflected in
the initial assessment can survive the same favorable report. These
are applications of the stated loss comparison. Actual epistemic force
still requires an investigator who has the evidence, a justified
calibration, and a reason to follow the selected accuracy standard.

## Provisional assessment on 2026-12-12

Relative to the [earlier assessment](existence-ancestry.md#provisional-judgment-on-2026-12-11)
at `78aa263f1`, I retain local support for ancestry where contributors
can be traced. I give downstream success alone no preference between
these accounts when they predict it equally well. The manuscript
example starts from independently identifiable participants and
addresses production. A method limited to such cases could miss a
brute starting condition on every trial. Even at the disputed case a
procedure that counts every proposed answer as success would have equal
reporting chances. The proof isolates both failures without assuming
that either describes actual investigators.

A stronger test would specify targets before seeing successes, preserve
failed searches, and independently check whether a proposed path for
a candidate starting condition involves an earlier individual in the
required sense. Demonstrated reach and discrimination there would
increase the weight I give this evidence. A success-only archive
supplies no sampling denominator. Repeated reports from one search
supply no reason to multiply likelihoods as if independent. I have
no basis here to assign actual prior odds, coverage or reporting
chances at a foundation. The direct option for ancestry, the separate
[producer argument](existence-ancestry.md#the-weaker-route) and the
restricted rival remain open.

## Related tests

`ContributionDescent.graph` (`663d6bb6`) supplies the eligibility
condition and `PSRSelfApplication.BruteAt` supplies the exact local
denial. `InquiryClosure` (`a3d7403d`) asks what survives changes in
reasons for necessary facts. Here the disputed fact is contingent.
`RestrictedBruteness` (`8b2f53c3`) tests multiplicity with a separate
token and cause vocabulary. This test makes no claim about a distinct
cause of esse. `SupplierPanelLikelihood` (`8f9e70c0`) counts observed
rays with a common and a local random condition. Here the sampling
unit is a whole panel and the tested property is ancestry.
`BayesianRefinement` (`031d314d`) compares expected accuracy before a
two-outcome check. This test evaluates the specific success report.
