# Does removing the drive reveal what the source contributes?

Analyst comparison for #143, 2026-12-12, from `8d9f2a503`. Attribution deferred.
[Terms](../../TruthCore/Causality/MatchedExercise.lean) ·
[Proofs](../../TruthCore/Results/Causality/MatchedExercise/Solution.lean) ·
[Applications](../../TruthCore/Results/Causality/MatchedExercise/Applications.lean) ·
[Records](../../specs/matched-exercise.toml) ·
[Attempt](../../corpus/attempts/919a74cb-9cf2-45c8-b291-7a6d1c78270e.json)

**Recover the enabling conditions while leaving the drive off.**
A stroke that still fails gives evidence of a productive contribution
if the working inputs are otherwise intact and the inventory of
enablers is reliable. A second release mechanism can defeat that last
inference. Even the productive reading leaves a choice about assigning
responsibility through an intermediary.

## From a lost stroke to a contribution

In [the ancestry comparison](ancestry-transfer.md), input 3 of
`4fa57ac9` says every maximal bearer at esse causes the esse of each
other actual bearer (`da09703b`). Its exact denial permits a single
missed recipient. In [the fork](direct-root-supply.md) only the
source is maximal. The two assignments agree on the source causing
the being of both intermediaries. Both intermediaries cause the
being of the recipient. Does the source do so too?

Pick one intermediary, one stroke and one result. Require a productive
step from that stroke to that result in the actual record. Unlike the
[earlier test of composition](exercise-composition.md), this criterion
asks what one can learn from a change of **occurrences**. It does
not require composition of bearer-level causes.

`criterion` (`0d0d7d9b`) starts with `Matched` (`e1786d53`). The stroke has
inductive supply and an input distinct from it actually occurs. Both
disappear in an allowed comparison. Every other initial input and every
enabler of every exercised group is present there. Assume coherent
records and that the members of each exercised group jointly suffice for
its effect in all allowed scenarios. Each of these assumptions is open.

Drop every exercised record using the selected input as a contributor.
Keep the original initial inputs for this calculation. A derivation
surviving the cut still gives occurrence in the comparison for each
event other than the selected input. No surviving record needs that input
as contributor, and its enablers are present. Induction therefore lets
us apply joint sufficiency at every step. Since the stroke is missing,
no such derivation supplies it. The cut is a test of records. The
source and intermediary need not be distinct in the general theorem,
and the comparison by itself says nothing about bearer persistence. Now
[`ancestryFromLosses`](../../TruthCore/Results/Causality/ProductiveDeletion/Solution.lean)
gives an actual productive path from the selected bearer to the stroke.
[`jointCredit`](../../TruthCore/Results/Causality/ExerciseContribution/Solution.lean)
gives both bearers credit for the very result in its assigned respect.

This is why the two sense bridges on `a70871da` relate scenario
sufficiency (`800637b5`) to exercised records (`ff8bf1d7`) and inductive
supply (`c9d479bb`). All-member sufficiency alone would leave the
contributor roles unidentified, as in the
[earlier distinction](../reviews/pr-2452.md). Coherence keeps the
productive steps actual. Only event paths are concatenated. No
well-foundedness, causal order of bearers or export to grounding follows.

## What a successful comparison rules out

`controls` (`7e263213`) keeps source and agent present throughout. The
agent has local power. A known gate enables the stroke. When drive and
gate are both off the stroke disappears in all three mechanisms. Restore
only the gate. The last two columns assume the result realizes the
recipient's esse and the record lists the complete inputs to it.

| Mechanism | Role of drive | Stroke after restoration | Maximum causes recipient under immediate policy | Under path policy |
| --- | --- | --- | --- | --- |
| Relay | Works with local power | Absent | No | Yes |
| One latch | No input to stroke | Present | No | No |
| Two latches | Further release condition | Absent | No | No |

Every occurrence agrees between the relay and two-latch cases for
**all** settings. Only the relay passes `Matched`. In the two-latch
account the comparison removes an enabler. A local store of work
released by a second catch explains how the drive can be indispensable
without contributing the work. The initial local power is held present
even when no stroke occurs. A case for an extra catch would need
evidence of that release function. The formal possibility alone carries
no weight against a known transmission of work.

The agent's stroke and the other intermediary's input both contribute
to the actual result by stipulation. The result remains present at all
settings. Its sufficiency clause therefore holds automatically and
supplies no evidence for that final step. This finite record describes
the selected production, leaving open how the result is present when
the stroke is absent. Neither the switches nor the events are modal
worlds. A test requiring absence of the recipient itself at some world
cannot work in this fork, where it exists at every world.

## A load test when work can be traced

The [worked comparison](../../TruthCore/Results/Causality/MatchedExercise/Applications.lean)
`Load.preference` applies
[`sharpRange`](../../TruthCore/Results/Causality/ReceiptAllocation/Solution.lean)
(`18548e6e`) at the boundary of **this stroke**. Count interchangeable units
of a conserved input. Balance opening stock, the named drive receipt and
all other receipts against useful stroke output, remaining stock and
losses. Include the cost of operating the release in the last category.
Treat stock left over and losses together as everything diverted from
this stroke. Allow any allocation reproducing the totals. Each positive
input to the stroke counts as a productive step and conversely. This is
an explicit calibration of both recorded inputs, with the gate open and
the stroke lost when the drive is removed. Count an input received
before the window in opening stock, even if it originally came from
the drive. Disregard timing and storage constraints within the window.

Suppose at least one such reading fits. When useful output alone exceeds
opening stock plus other receipts, every allocation spends some of the
named input on that stroke. Under the two accuracy aims, assent to the
source acting through this stroke is then the only permitted answer
among those readings. The shortfall and calibration do the work here. The failed stroke
limits which records we compare. No prior decision to label the drive
as productive enters the accounting test. Both policies can accept
that the drive feeds the stroke while differing on the final result.

`Load.twoLoads` keeps two units of opening stock, two from the drive,
no other receipts and one lost unit. The setting with the drive removed
and gate held open gives the same failed stroke in the rival records.

| Useful output | Stock left | Named units used in the stroke | Verdict on acting through the stroke |
| --- | --- | --- | --- |
| 2 | 1 | Either 0 or 1 fits the displayed records | All three answers permitted |
| 3 | 0 | At least 1 required | Assent alone |

At the lower load the total spent, including the loss, exceeds opening
stock. Both named units can still go to the loss and closing stock. A
total cost including release therefore cannot stand in for expenditure
on the stroke. At the higher load even using all local stock for the
stroke leaves a deficit. The inference depends on identifying the
outlets, excluding unrecorded inlets and tracing consumption to this
particular exercise. None of these balances is a measurement here. They
are silent about powers that are not consumed in use and about esse.

## Which answer does the evidence favor?

`Fits` (`7b158d6c`) tests the same `CAUSE_2` relation in both policies.
Immediate attribution counts exactly the bearers of productive inputs
to the terminal record. The path policy counts exactly those with
nonempty productive paths to its effect. Both exclude mere enablement
as [the sense requires](../reviews/pr-2400.md). This is a tenseless
cause in a respect, distinct from giving at a time and from the
[world-indexed existence field](../reviews/pr-2431.md).

Apply the [two aims of accuracy](inquiry-presence.md) to the assignments
fitting the selected mechanism and policy. A correct answer avoids error
as suspension does and also answers correctly. In the relay under the
path policy this selects assent to input 3 alone. Immediate attribution
selects its exact negation in every row. The same negative verdict holds
for two latches under the path policy. Allow both policies for the relay,
or both indistinguishable mechanisms under the path policy, and no
answer strictly dominates either rival in every surviving assignment.

In [the worked applications](../../TruthCore/Results/Causality/MatchedExercise/Applications.lean),
`bothPolicies` applies `scopeTest` to positive weights on both assignments.
Suspension is strictly preferable under unit loss for error and zero for
success when its cost k lies strictly between zero and the smaller weight.
`atInput` links the same test to `threeWay` (`d0fc0d2b`). In the two
ancestry rows only the assignment fitting the relay under the path policy
satisfies input 3. The brute exception misses the first intermediary.
Thus the event for input 3 coincides in that example with the event for
`8626f8a5`. For the earlier investigator with success at least as likely under
ancestry, posterior ancestry weight q, share 0 < t < 1 for the extended
assignment within ancestry and 0 < k ≤ 1/2,
the report supports assent exactly when qt > 1 − k and denial
exactly when qt < k. Suspension beats both exactly when
k < qt < 1 − k. The
calculation supplies no probability for either mechanism. It concerns
the ancestry report alone. The extension to the conclusion depends on
the names stipulated there.

## Provisional judgment

I favor credit through a working intermediary when the question is who
supplied the work actually done. In a coupled drive, a load on the output
can call for work at the input through the transmitting parts. Describing
one more such part can locate where the work crossed it without displacing
the source of that work. Immediate attribution instead answers who acted
at the final interface. It has a real advantage when that interface can
use stored power after disconnection. The present drive may then do
nothing beyond releasing the store. To apply the load test, vary the load
with release held open and check the work drawn from each input, including
depletion of local stores and losses. A demonstrated local supply of the
whole output with only release work at the drive would reverse the
preference for crediting the drive with that output work.

I would suspend on `da09703b` from this evidence. In `work` the same
relay fits attribution through intermediaries for the other respect
while the maximum misses the recipient at esse. Work can vary in an
already existing subject. [The effect distinction](actuality-esse-research.md#10-can-a-producer-withhold-being-from-the-very-actuality-it-produces)
therefore matters to both policies. No inventory here identifies a
terminal record for an individual's being as such. To change the
assessment, show that an intermediary supplies that very actuality,
identify what it exercises in doing so, and trace the origin of that
input independently of the conditions allowing its use. Where
substitutes prevent loss, [trace the exercised record](exercise-alternatives.md)
instead of requiring disappearance. Defend attribution for that effect
and the scope over all maximal bearers and recipients separately. The
other inputs to `3072e9df`, including naming, retain their own burdens.
