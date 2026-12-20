# Does sustaining an intermediary make the source a cause of what it supplies?

Analyst argument for #143 on 2026-12-12. Attribution deferred.
[Definitions](../../TruthCore/Causality/ExerciseComposition.lean) ·
[Proofs](../../TruthCore/Results/Causality/ExerciseComposition/Solution.lean) ·
[Batch](../../specs/exercise-composition.toml) ·
[Attempt](../../corpus/attempts/5b445eb7-abb8-4765-b6d6-8b2a4bce7890.json)

**The origin of the power matters even if someone lends to the very
stroke.** Suppose A gives B its being and B gives C its being. Keep
both links, the occurrence of B's stroke and its productive role fixed.
In the local power example B exercises through a power which takes
no productive input from A. In two other rows A supplies the power
separately or contributes alongside the stroke. Both rows give A
credit for C under the path interpretation. Only the separate gift
of power in that pair makes A act through the stroke.

## What has to cross the intermediary?

Use one q3 profile and one exercise account. `ActualEsseCause`
(`8163859b`) relates distinct actual bearers at esse. It is tenseless.
An event represents an indexed realization and need have no duration.
`Step` selects an actual contributor in an exercised record.
`Credit` (`7b20df90`) follows one or more such steps from some event
of a bearer to some event of the recipient in the given respect.
The first path can end at B's being while the next begins at B's
exercise. Concatenation at B alone would change events mid-proof.

Result `e8e45f52` derives composition `b4987085` from four open inputs.

| Input | What it asks |
| --- | --- |
| `923d881e` | Coherent exercise records. For each actual link at esse, one exercise with inductive supply contributes by a nonempty path to the recipient's esse. |
| `c1040ea9` | Each actual giver reaches every occurring event of that recipient at esse. |
| `eeee8e40` | For two successive actual links, every entry on B contributing by a nonempty path to C's esse is itself at esse. |
| `4c32ba60` | Productive path credit licenses causation in the same respect. The existing premise covers all respects. Only the instance at esse enters the proof. |

An **entry** (`d9aa3415`) is an event of B with a derivation of supply
after removing every record consuming any B event as a contributor.
Keep the same intrinsic inputs. The cut leaves enablers alone. This is
independence of a derivation from those contributor roles. B still
exists and acts.

Apply [the entry lemma](../../TruthCore/Causality/BorrowedRegionEntry.lean)
to the supplied exercise. It finds an entry with a path of supplied
steps to that exercise, allowing equality. Every co-contributor has
supply in the original records. Coherence makes each step actual.
The entry contributes to the same result. By the entry restriction
it is at esse. Uniform receipt gives a path from A to this exact entry,
so A reaches the result. If A was B itself, the second link already
suffices. The argument allows alternatives and cycles in the records.

The [earlier application test](actuality-esse-research.md#11-does-the-giver-act-through-the-secondary-agent-in-this-effect)
starts with a path to the stroke and a final single step (`91b81949`).
Here the outgoing path can be longer. The first path is obtained by
tracing supply back to an entry. The [deletion test](exercise-alternatives.md)
in #2316 concerns the contribution of the bearer's existence to its own
exercise. Here the cut ranges over **all** B contributors, and the proof
finds a surviving input even when many records supply the exercise.
It makes no inference to strict or weak grounding.

## The cost of denying credit

Result `dc389548` drops the entry restriction. If A lacks credit in the
profile, there is an entry **outside esse** which A cannot reach by
any recorded productive path.
Its mark reaches a supplied exercise in every solution of the mark
equation (`1e889025`, via `2322a02b`). Entry and exercise both contribute
to the same event at C. The entry may itself be the exercise.

Either the entry is intrinsic in this account or there is an exercised
record for it with every contributor borne outside both A and B. Each
such bearer receives credit for C. That record could have no contributors.
A contributor could belong to C if the profile allows self-causation.
This gives a concrete test for an account assigning B alone credit
for C. With nonempty contributor lists it must allow an intrinsic input
on B if it retains the other assumptions. Intrinsic here means that
supply starts there in the selected context. It leaves the bearer
dependent and the earlier history of the power open.

## Same exercise, different origin

Result `efbcd241` keeps six occurring events. A supplies B's being.
That being enables B's stroke. B's power contributes to the stroke
and the stroke to C's esse. The last event is stipulated to realize
esse. A's drive occurs throughout. The profiles take path credit as
their causal relation. Each stroke has an actual lender (`Lent`) and
inductive supply (`Supply`). The control compares these conditions
without inferring a modal classification of the power from either.

| Row | Supply of B's power | Uniform receipt | Entries at esse | A through stroke | A credited for C |
| --- | --- | --- | --- | --- | --- |
| viaBeing | From B's being | Yes | Yes | Yes | Yes |
| localPower | Intrinsic | Yes | No | No | No |
| separateGift | From A's drive | Yes | No | Yes | Yes |
| joint | Intrinsic, with A's drive also contributing to the result | Yes | No | No | Yes |
| split | Intrinsic, counted as a second event at esse | No | Yes | No | No |

Composition agrees with the last column in these profiles. The split
row is a test of indexing. It does not show that one subject has two
acts of being. With a single actual esse event per bearer, a path
ending at some such event reaches the one at issue. A profile covering
distinct occasions would have to justify carrying attribution across
them. The automated omission search could not represent `essenceOf`.
The table follows from the Lean records directly.

## What if A supplies a separate power?

Replace the restriction to entries at esse with `66233964`. For each
pair of links A to B and B to C, require that A reach every independent
input of B outside esse on a productive path to C's esse. The path
from A must end at this very input. This permits an independently
supplied power because independence here excludes B's contributions
from one derivation and leaves A's contributions available.

Result `009ccdb6` applies excluded middle (`ee4ab504`) to A causing
C's esse. If the link is missing, A differs from B since B has that
link. Then `ea97ee75` gives a particular input outside esse which A
does not reach. The replacement requires a path from A to precisely
that input. The missing link is impossible. The negation here is
Lean's ordinary negation (`NEGATION_1`, as in [the earlier scope
review](../reviews/pr-2430.md)). The argument says nothing about
a semantics with gaps. Expanding `ea97ee75` via `dc389548` retains
supplied exercises, uniform receipt and the export of credit.

The replacement is **strictly weaker**. If all relevant entries are
at esse, no inputs remain for the new condition to test (`53cfa3ea`).
In the separate gift row `b5933d24` checks the new condition while
the old one fails. It also checks the joint row, where composition
holds even though A never reaches the independently supplied power.
So the new condition is sufficient with the other premises and is
still unnecessary for composition. The two routes share their
assumptions about productive transmission.

## Provisional judgment

I favor mediated credit where the working power can be traced to the
giver. A spring charged by a particular winder can do work through that
retained charge after disconnection. The winder's contribution survives
the sufficiency of the local charge and release. A separate support
can keep the device in place while an independently charged spring
does the work. The charge, its origin and the engagement of that spring
explain the division of roles. Neither observation transfers a claim
about a change to the existence of the thing changed. See the
[distinction of effects](actuality-esse-research.md#10-can-a-producer-withhold-being-from-the-very-actuality-it-produces).

The strongest case for the entry restriction concerns a cause whose
productive actuality is precisely its received act of being. For each
event of B outside esse on a productive path to C's esse, the proponent
must rule out both intrinsic supply and every complete derivation from
records that use no B event as a contributor. Finding B's contribution
in one record leaves other records open. [Result 84b8b55f](exercise-alternatives.md#which-records-were-exercised)
illustrates this with a cut at the bearer's existence. Here, if two
exercised records supplied the same power, one from B's being and the
other from A's independently supplied drive, the latter would
survive the cut even though B's being contributed through the former.

The ordinary contrast between an uncharged and a charged
device supports investigating this origin. It gives little reason to
exclude every distinct operative principle. Even the separate gift
row lets A supply the operative power while violating the restriction.

I therefore retain composition as a conditional route and give the
restriction to entries at esse little general warrant. I prefer the
weaker condition for investigating cases with a known giver of the
power. Its demand on **each** prior giver remains open. Even where
one supplier equips B to act, a second could supply B's being without
equipping B for that act, as in the
[giver comparison](../../TruthCore/Causality/GiverIndexedApplication.lean).

The strongest rival assigns
B a determinate efficacy of its own. Dependence on A for there being
an agent supplies a condition for acting. To extend this to production
one must identify what A supplies in the realization of that efficacy
or in the result itself. The rival in turn owes an account of why B's
efficacy can confer C's very being. A change to an already existing
subject does not meet that burden for either side. Reopen with an
account of one actual case where B's productive contribution terminates
at esse and the provenance of its operative power can be distinguished
from a mere condition of its use.

Composition enters [the maximum argument](maximum-causation.md)
at `58f4f6e0` for `da09703b`. Exclusion, connectivity, joining, a
maximum and the further bridges to `8626f8a5` retain their own burdens.
Against `4175ae277`, the displayed support for `b4987085` now rests on
the four inputs of `e8e45f52` in place of `7648194d` and `e74de400`. The latter
route remains available. The restricted composition rule `7648194d`
inherits conditional closure from `b4987085` by transcription. Going
back through that restriction provides no independent support.
No correspondence between concrete grounds and productive steps
follows here.
