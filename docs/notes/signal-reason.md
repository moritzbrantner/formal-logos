# A reason for a contingent signal

Analyst comparison for #2145, X1, on 2026-12-12. Attribution deferred.
[Definitions](../../TruthCore/Explanation/SignalReason.lean),
[proofs](../../TruthCore/Results/Explanation/SignalReason/Solution.lean)
and [attempt](../../corpus/attempts/a3dd4b8b-6a28-4c87-8c99-3d07d073ff29.json).

## Which signal does a reason favour?

The [companion table](value-companion.md) fixes two tied populations.
Both contain the common member. Only c includes the companion. Keep
the ranking and the population assigned to each input by each rule
(`refinedInputs`, `c5bf903c`). Ask what a consideration bearing on the
populations recommends about the signal before learning its value.

Result `57691abb` applies `FavouringSelects` at each fixed code. To compare
the signals, compare the populations they would select under **that same
code**. Any restriction of the given strict ranking fails to favour either
signal, by the tie test in `652f9917`. The ranking cannot distinguish c
from d even if the preferred signal need only be favoured over its rival.

Now suppose there is a further reason to include the companion. This
ranks any population containing that individual above one lacking it.
Its content is fixed by membership, without consulting the realized
population. In this interpretation the extra fact holds automatically
because c includes the companion and d does not. Treating that
difference as a reason requires an additional judgment. The ranking
that makes c and d equally eligible stays unchanged.

| Selection rule | Signal favoured at code 0 | Signal favoured at code 1 |
| --- | --- | --- |
| Direct | 0 | 0 |
| Follow the code | 0 | 1 |

Both signals are available at either code. A fixed asymmetric preference
between signals gives the same verdicts throughout only in the direct
row, where always preferring 0 works. In the coded row, pursuing the
same end gives opposite recommendations under the two codes. The
consideration is fixed across all histories. Its application to the
signal uses the code. A fixed code leaves one history in which the
recommendation is followed and another in which it is missed. No claim
of a shift in frequencies follows.

## What admitting the reason accomplishes

Result `9a4fd4bc` keeps all the earlier facts and reason assignments. In
`proposed`, a new fact reports that c is preferred to d under the extra
comparison. Admit that fact as a reason for the report **signal 0** when
the fact and report hold and the comparison favours that signal. This
admission is stipulated. The original table has no such reason even if
we can perform the same comparison externally. Feeding the original
tied ranking into the proposal also leaves the report unexplained.
The table contains no distinct report of signal 1. The first test
compares both recommendations, the second tests the reason for the
actual report alone.

At (0,0) use the preference for inclusion. It holds throughout. Take
it, the common existence fact, the law and, for the coded rule, code 0
as inputs. The first step supplies signal 0 from the preference, with
code 0 as an enabler when coded. The second keeps the earlier record
for the companion with the common existence fact as contributor, the
law and signal report as enablers, and code 0 as another enabler when
coded. Every listed prerequisite is true and supplied. Thus `6a7cefe9`
holds **in this table**. The second step preserves truth throughout.

At (0,1) every input still holds. The first step fails to preserve truth.
Changing the records alone cannot repair this. With actual resources
and truth preservation throughout, `missingInput` (`a74388e4`) traces
the companion's absence to an input false there. None qualifies.
Full supply concerns derivability from admitted records. A guarantee
requires a further constraint on them.

The eligible contributor, the restriction of existence inputs to
sources and full supply give `e3912d37` by `ofJoint` and `ofContributors`.
The original path from common existence through realization to the
companion remains. It supplies ancestry for the sole contingent
existence fact. Existence facts agree with existence, and no necessary
individual has an actual ground here, so the extra path condition of
`ContributionDescent.actualRoot` holds vacuously. This gives `d516423a`.
The model already places the common individual in both populations.
The new reason supplies an enabler. It earns no separate credit for
a necessary root or for identifying one as God.

## Provisional judgment

The strongest case for the added consideration is that including the
companion makes a good available to a recipient who otherwise receives
nothing. This could count in favour of c even if the considerations
on balance leave c and d tied. The table records membership alone.
**Open** are the good to that recipient, whether its availability is a
reason to include them, and whether such a reason guides production.
A bare value law restricted to the given ranking cannot use this extra
preference to decide the tie. A commitment to realize the recipient's
good and an impersonal disposition to realize it can each use it.

I give the preference credit for explaining which signal would serve
that end if the code and end are independently supported. It falls
short of explaining why the source followed that recommendation on
this occasion. The same end and code survive at (0,1), and admission
as a reason already depends on the report being true. That is a
specific limitation of the evidence for guidance. It does not show
that a reason must guarantee its effect. Both accounts can take the
exercise or draw as primitive and deny that stronger demand.

An independently recorded reversal in which signal is preferred after
reversing the code would distinguish the coded response from a fixed
preference for 0. A single observed signal would not. A process could
use the same code to direct a propensity toward inclusion. To compare
that with a personal commitment, seek evidence for how the code is
acquired and applied. For example, deriving what to do under a new
convention from an understood description would weigh against a
mechanism restricted to fixed responses to the old codes. A mechanism
with the same ability to interpret instructions would require a
stronger test. No such intervention, report or access to the source
is established here. I find no advantage for either interpretation
from this comparison alone.

## What must a process retain to revise a recommendation?

Analyst [comparison](../../corpus/attempts/f2d42b15-e126-40a5-a8d8-5197d37bd183.json)
for #2145, X1. Attribution deferred.
[Result 0a5ac515](../../TruthCore/Results/Explanation/SignalGuidance/Solution.lean)
tests the profile condition in the [cognition criterion](../../corpus/statements/3b40009e-1c56-4cce-86ba-1980fd2cb9a7.json).
The [two tasks](../../TruthCore/Explanation/SignalGuidance.lean) vary the
code and the additional preference independently. Suppose the balance of a
recipient's benefits and burdens changes sign. Take priority 0 to favour
including that recipient and priority 1 to favour leaving them out. This
reversal is a test input. The original tie is unchanged. The tables supply
neither welfare facts nor the judgment that they count this way.

Start at (code 0, priority 0). In either task compare the two signals by
the populations they would select under the current code. Applying
`response` (57691abb) to the two comparisons gives signal 1 exactly when
code and priority differ.
A recommendation is available before a report. A process could still
miss it. Neither task changes the production record in `proposed`.

| Current pair | Recommended signal | After setting priority to 0 | After setting code to 0 |
| --- | --- | --- | --- |
| 0, 0 | 0 | 0 | 0 |
| 0, 1 | 1 | 0 | 1 |
| 1, 0 | 1 | 1 | 0 |
| 1, 1 | 0 | 1 | 1 |

**Reversals.** Each instruction reverses either the code or the priority.
A process can ignore which one it receives and flip a single bit each time.
It recommends correctly after every finite sequence. Reversing both in
sequence restores the bit while reversing the priority. No criterion on
that state alone recovers the priority. Even independent variation and
perfect tracking can therefore leave the process unable to tell whether
the reason for inclusion still obtains.

**Assignments.** Each instruction now specifies the new value of just one
coordinate. From the same state try the last two columns separately.
The first response gives the previous code, the second the previous
priority. These readings hold at every reachable state of every deterministic
program accepting the same strings as the register, with acceptance read
as recommendation 1. Loading the four pairs reaches four distinct states.
The register itself suffices. This forces a distinction available through
future responses, with no requirement of two physical registers or of
introspection. A stream of reversals can test every pair while missing
this difference. In particular, setting a coordinate to its existing value
requires the process to leave the recommendation alone.

The proof takes transition tables from `ChineseRoom.Models.wholeManProgram`
and `rulebookProgram` (b8b02b40). The earlier example read only the first
coordinate of the former. Here the comparison uses both and the single bit
flips on **either** input. `CorrectionCriterion.characterization` (0590fe21)
tests recovery of priority. The [earlier task](noncognitive-semantic-grounding.md)
(870e9a57) asked which content a pair of success conditions can determine.
The [routing test](supplied-inference-and-intellect.md) (5ac90bb6) used an
override of a specified internal port. The new lower bound concerns
every implementation with the given behaviour, even without internal access.

### How much does that tell us about a source?

For both tasks the recommended signal is ranked over its alternative by
construction. Holding the code fixes which population each signal delivers.
At fixed code a change of priority reverses both the additional comparison
and the recommendation. Thus the formal `GoodGeneral` test passes in either
task precisely when at least one candidate signal is absent as an input at
some transcript. The candidate signals differ from the instructions. If both
candidates are always presented, neither task passes. Whether the comparison
is a value judgment and whether the profile belongs to the source as its
own favouring are open. Reading a signal from a program does not supply
either premise. What grounds objective goodness remains open.

I would give successful assignments more weight than reversals as evidence
that a respondent retains the distinction between an end and its means.
Someone committed to the recipient's good has a reason to preserve the code
while reconsidering the end and vice versa. A simple impersonal alternative
stores the last assignment of each kind and issues the recommendation by
comparing them. It handles even previously unseen strings in this alphabet.
Both proposals need a link from circumstances to the relevant priority.
An impersonal value law could take the two coordinates as arguments together
and dispense with storage. The bound concerns successive updates without
fresh access to the unchanged coordinate. It gives no argument that a
timeless source must change state or have parts. Bare X1 still lacks the
extra comparison.

My provisional judgment remains parity on personal guidance. Neither test
establishes that a source accepts instructions or can be probed this way.
Even a successful assignment test would leave open whether the respondent
grasps the consideration or receives the result of its assessment elsewhere.
Evidence that the source itself assesses the recipient's situation would
matter here. For instance, holding a supplied priority fixed while varying
independently established suffering could test a mechanism restricted to
that priority. In the [earlier guidance test](causal-perfection-transfer.md#counterfactual-guidance-and-self-application-against-imitability-exemplars-2026-11-27-provisional-2145)
(1587c760) raising an initially outweighed reason alone can distinguish a
profile blind to it. A mechanism that also assesses suffering would require a
further criterion for the same bearer's apprehension. The existing individuation
argument (1895c9f3) needs recognition of the contained item. Distinct states
for settings establish neither containment of a candidate nor recognition.
This comparison supplies no additional warrant for the step to intellect
through 30c6f4c5 and fad1a1ac.

## When a report repeats, has the harm increased?

Analyst [test](../../corpus/attempts/c64992b5-c7e5-4563-8dfc-036ca9950176.json)
for #2145, X1, on 2026-12-12. Attribution deferred.
[Definitions](../../TruthCore/Explanation/RecipientReports.lean)
and [proofs](../../TruthCore/Results/Explanation/RecipientReports/Solution.lean).

Keep code 0 and a presumption favouring inclusion throughout. The
presumption counts for one unit. Each distinct benefit the companion
would receive, here an episode of pleasure, counts for two units
in favour of inclusion. Each distinct harm the companion would suffer
counts for two against. These weights model equal increments with
the presumption deciding a balance. No welfare level is assigned to
someone who never exists. The original ranking of populations still
ties them. This comparison concerns the additional reason alone.

Consider two histories. Both report the same benefit. One reports pain
A, the other pain B. The next report concerns pain A in both.

| Earlier pain | Earlier recommendation | What the next report adds | Revised recommendation |
| --- | --- | --- | --- |
| A | Include | Nothing | Include |
| B | Include | One more harm | Omit |

The example assumes the reports identify episodes correctly. Repeating
a report of A gives no additional suffering to count. Distinct episodes
of equal severity can each matter to the recipient. This gives a reason
to preserve their identity even for someone who doubts that benefits
can compensate for harms at the rate stipulated here.

**Assessment.** In `323d082f` the recommendation tracks the weighted
comparison. The reason to avoid harm passes `GuidedByOutweighed` at
one benefit and one harm. Raising this reason alone can reverse the
recommendation. The proof applies `guidanceOfTracking` from the module
of `1587c760`. The original presumption stays fixed. The output of
this assessment supplies the resulting preference (the argument of
`SignalGuidance.priority`) for `SignalGuidance.comparison` (`0a5ac515`)
at code 0. Only the recommended signal passes the earlier favouring
test. Reading the unchanged presumption alone cannot do this.

**Retention.** In `357244ff` two histories give the same recommendations
under every common continuation exactly when they report the same set
of benefits and the same set of harms. For the difficult direction,
take any episode number and a finite set covering that number and
both histories. Report every benefit and harm in that set, leaving
out just the episode under test. If testing a benefit, inclusion now
indicates that it was already reported. If testing a harm, add a fresh
harm as well. Omission now indicates that the tested harm was already
reported. The proof uses Mathlib's `Language.leftQuotient_accepts_apply`
to relate possible continuations to a program state.

Thus every deterministic program matching the recommendations on all
finite strings distinguishes both sets. Even single reports of harm
reach distinct states for distinct numbers. Storing totals alone fails.
The earlier four settings sufficed when a priority was supplied anew.
Here a procedure storing sets and comparing their sizes suffices for
an unbounded range of episodes. No specific internal storage layout
or ability to describe its own states follows.

### Which descriptions refer to one episode?

Now let numbers in the reports stand for descriptions. Two maps supply
the identity of the episode each description picks out, one map for
pleasure and one for suffering. The respondent still counts each episode
once. Result `9fac4d1b` asks what we can recover about the maps from
recommendations on all finite inputs, holding the weights fixed.

* One report of pleasure and two of suffering give omission exactly
  when the latter describe different episodes. This tests any pair of
  descriptions of suffering.
* If two distinct episodes of suffering can be reported, hold them fixed.
  Two descriptions of pleasure now give inclusion exactly when they
  describe different episodes.
* If only one episode of suffering can be reported, a single episode
  of pleasure already outweighs it. Treating every description of
  pleasure as a different episode gives exactly the same recommendations
  as treating them all as descriptions of one. This agreement disappears
  when every description of suffering also picks out a different episode.

Thus two pairs of maps agree on every recommendation exactly when
they agree on identity for suffering and, if at least two episodes of
suffering can be reported, also on identity for pleasure.
Agreement on which descriptions pick out the same episode fixes the
number of distinct episodes in any finite list. In the last case even
the number of pleasures can be dropped once we know whether there are
any. This explains the asymmetry. The presumption inclines the decision
toward inclusion when the two counts are equal.

The tests recover distinctions within this family of rules. They cannot
recover the names of the episodes, certify that the maps are correct or
tell us how a respondent arrived at them. Two independent descriptions
can pick out the same pain even if their wording differs. Evidence
linking them to one occurrence would test a rule restricted to counting
different wordings. The formal maps already supply a verdict about
identity.

### What changes in the case for a personal source?

If the reports give the complete facts of each alternative, the comparison
tests variation in those facts. If they give partial evidence, the very
same test measures revision of an estimate. Every finite history admits
extensions favouring either signal (`323d082f`). Even truthful reports
need a reason to take the list as complete or to bound what is missing.
And when only the reports change while the recipient's actual good stays
fixed, the no-variation clause of `b5fe7a87` already excludes dependence
on that fixed ranking. This distinction matters especially for a source
proposed to know the complete alternatives without learning by reports.

The profile meets `GoodGeneral` for the stipulated ranking. Here the
control is constant because the code and presumption never change.
We stipulate that neither candidate signal is a present input. This
requires a distinction between the reports and the candidate actions.
Whether this exhausts what must be fixed about the end is open.

Does the need to distinguish episodes increase what must be
apprehended? The individuation argument
`1895c9f3` concerns the candidates being favoured. Applying its module's
`favouredIndividuated` and `realizationAllowsSeveralFavourings` gives
an exact contrast. Under item realization the two items must differ. The two
signals themselves already suffice as items in the formal realization
because the relation between them can vary with the entire history.
This assignment supplies no locus for real items in a source. The need
to distinguish reports in successive updates gives no corresponding
bound on parts of a timeless source.

My provisional judgment is that the repetition test would favour
assessment over following a fixed presumption for inclusion alone.
A respondent relaying the changing priority computed by another
assessor would match every recommendation. The test leaves open
who assesses the reports and gives neither personal nor impersonal
assessment an advantage. A personal source could count
each harm once for the same recipient, however often described.
An impersonal law could compare the two sets directly. Its price is a
determinate account of which descriptions pick out one episode, why
each counts for this recipient and why this balance guides production.
A personal account also needs those first two judgments and a link
from judgment to action. Neither account gets them from matching the
recommendations. Bare X1 lacks even the additional comparison. No
source is shown to face these inputs or to implement this procedure.

A further test of memory alone would repeat the obstacle. What would
change the judgment at `d1fb6414` is a reason why determining that two
descriptions concern one occurrence from the circumstances requires
the same bearer's apprehension. A useful next test would compare how
each account corrects a mistaken identification when one report is
withdrawn, allowing both access to the grounds for the correction. A
new map supplied with the verdict would leave the question untouched.
The route from `3b40009e` through `30c6f4c5` and `fad1a1ac` remains
conditional.
