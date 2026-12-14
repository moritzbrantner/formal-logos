# Did the pain stop?

Analyst comparison for #2145, X1, on 2026-12-12. Attribution deferred.
[Definitions](../../TruthCore/Explanation/EpisodeCorrection.lean),
[proofs](../../TruthCore/Results/Explanation/EpisodeCorrection/Solution.lean),
[examples](../../TruthCore/Results/Explanation/EpisodeCorrection/Examples.lean)
and [attempt](../../corpus/attempts/2908c82f-0088-406a-b834-c64a2d5d9870.json).

## Grounds for changing an identification

The [earlier comparison](signal-reason.md#which-descriptions-refer-to-one-episode)
started with a map. Now two descriptions record the same recipient
in pain at different times. Count uninterrupted pain as one episode.
Any intervening period of relief separates the endpoint pains. Give
both respondents the same finite sequence of intervening slots, each
with a reading of pain, relief or no observation. Only the two endpoints
contribute reports of suffering to the decision. Include one pleasure
and keep the same one unit for inclusion and two per episode on either
side. This is a test of the two descriptions, even if other episodes
would matter to a complete assessment.

Consider three intervening slots. The older readings are pain, relief,
pain. A report of pain takes precedence in the middle slot. Suppose
it is withdrawn, say because the observer used the wrong clock.
The respondents receive the withdrawal and retain the older readings.
Nobody tells them whether to separate the episodes. Change just the
older middle reading to see what the withdrawal contributes.

| Older middle reading | Initial answer | Answer after withdrawal | Recommendation after withdrawal |
| --- | --- | --- | --- |
| Relief | Together | Distinct | Omit |
| Pain | Together | Together | Include |
| Missing | Together | Undecided | Suspend |

For any finite record, one report of relief settles separation among
all completions that respect the readings. To settle continuity, every
slot must report pain. With neither condition, fill missing slots first
with pain and then with relief to get opposite answers (`dadc9cb5`).
A record without interior slots yields continuity by convention.
The test assumes that slots exhaust the interval and a reading settles
the whole slot. A sample taken once per hour would leave the time
between samples unobserved. Even a perfectly accurate sample could
therefore leave an intervening break open. Whether a return after
relief counts as a new harm for this recipient also needs justification.

There is a reason to try this criterion. A second description of
continuous pain adds no further onset of suffering. Relief followed
by renewed pain does. If each onset is a burden for this recipient,
the extra onset can matter even at the same total duration. But a brief
reprieve also removes some suffering. Under these weights it can
double the charge for the two endpoints while shortening total pain.
That is a reason to withhold the balance as a general measure of
welfare. Neither account gets a verdict about the actual good just
by correcting the count.

The table generalizes to withdrawal at **any one** slot after an
initial verdict of continuity (`674b9920`). That verdict forces every
other slot to report pain. Withdrawing one report can give grounds
for separation only by uncovering the older reading of relief.
Discarding a reading and leaving a blank gives no such grounds.
We stipulate precedence and withdrawal. Their justification is open.

## What has been corrected?

`bef3858e` calculates the recommendation from the answer, leaving it
unset on suspension. For each slot, an unbroken trace and one with
relief only there look identical under the priority report of pain.
Even given which report will be withdrawn, no rule seeing just that
display can recover the right decision on all traces. With complete
accurate older readings a fixed rule can. It needs no new map, count
or verdict. A relay supplied with the verdict would match the output
but depend on someone or something else for that step.

This proof applies the classification theorem `0590fe21` and the map
comparison `9fac4d1b`. The latter compares two extensions to every
description, numbering all sufferings together or each separately,
with pleasures numbered separately. Only the two endpoint descriptions
have been assessed here. The other labels in those extensions have
no evidential significance. The memory result `357244ff` deals with
appending reports of already numbered episodes. It does not answer
what an earlier reading hidden by a withdrawn report would show.

Now suppose the same subject actually endorses exactly the answers
given at the two times. With this additional premise, `674b9920`
applies `SameMatterRevision` (CORRECTION_3). Revision from together
to distinct occurs exactly when the displaced reading reports relief
and there actually was relief somewhere in the interval.
The latter condition is separate. If the older report was false and
pain was continuous, the very same switch introduces error. Even
when a break really occurred, it could have occurred elsewhere.
In the worked `contrast`, the same shift of endorsements meets the
revision test for relief in the middle slot or only in the last slot.
It fails with continuous pain. Keeping the original endorsement
also fails even with real relief and the same displayed recommendations.
These are assignments of endorsement and fact, with no inference
from a program to the existence of an endorser.

## Does the comparison favour a personal source?

A personal assessor can take the earlier judgment back because a
period of relief rules out the continuity it asserted. The assessor
can give the recipient a reason for counting the second harm and
withhold judgment when the record cannot settle it. The strongest
point for this account is the unity of the acts. The subject who
endorsed the first claim can acknowledge the error as its own,
identify the defeated ground and reconsider its bearing on the
recipient. If these are actual endorsements, there is a direct
reason to attribute understanding to that subject. Inferring such
endorsements from the switch would assume a disputed step.

An impersonal rule can retain the displaced reading, restore it at
withdrawal and test for a break. A report of relief at any one slot
decides the answer. Without such a report, a missing slot prevents
it from assuming continuity.
This explains the differing responses under one rule. It still owes
an account of why this standard of episode identity bears on the
recipient's good and why the balance guides realization. A personal
account also owes those connections. Bare X1 supplies neither the
comparison procedure nor an account of endorsement.

I give the retained grounds real weight over a response that simply
reverses on withdrawal. I find no advantage for either account on
the change of recommendation. The facts about the recipient are held
fixed during revision. Neither a change in real value nor a learning
process in a timeless source follows. The judgments concern episodes.
The items at `d1fb6414` in this application concern the **candidate
signals**. Even an
assessor's actual correction would still need a reason to identify it
with the bearer that favours a signal and to attribute apprehension
of that candidate to the bearer. This leaves `3b40009e` and the route
through `30c6f4c5` and `fad1a1ac` conditional.

Further displays of the same readings would leave that gap intact.
I would revise this judgment if the source's own operation of favouring
required owning an assessment as true of this recipient, with a reason
to exclude an impersonal comparison producing the same responses.
The relevant test concerns what belongs to the source even with the
complete facts fixed and no error or learning. The present example
gives no reason to make a divine source a fallible observer.
