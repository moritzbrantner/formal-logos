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
