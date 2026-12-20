# Does a surviving alternative hide the bearer's contribution?

Analyst formulations for #2316, attribution deferred.
[Definitions](../../TruthCore/Causality/ExerciseAlternatives.lean) ·
[Proofs](../../TruthCore/Results/Causality/ExerciseAlternatives/Solution.lean) ·
[Attempt](../../corpus/attempts/03e0d15a-7652-4312-ad7a-de89079f8f37.json)

**Yes, even with every supplied contribution exported to weak partial
ground.** The [earlier deletion argument](contractive-borrowed-power-1378.md#does-loss-of-the-exercise-identify-the-role-of-existence-2316-2026-12-11)
requires the loss of all derivations of the exercise when records using
the bearer’s existence as a contributor are removed. A second exercised
record can preserve supply. For the return to the exercise, one
contribution reaching the right endpoint suffices.

## What does the record system require?

At a fixed world, mark the positive existence label of the bearer.
A label is marked exactly if it is that input or receives a mark from
a contributor in an admitted record for it. To transmit a mark, **all**
contributors in that record must have inductive supply at the original
stops. Only one needs to carry the mark. An enabler can be present at
every occurrence and transmit nothing under this rule.

The [contribution descent](contribution-descent.md) test places inputs
at graph sources to study reasons for existence. Here the input can
itself receive supply. We apply its `Forced` test to the
`SuppliedStep` graph for one label at a time. This also distinguishes
two uses of the same word “input”. The sole initial mark identifies
the contribution being traced. The stops supplying all the participants
can be elsewhere.

[Result 2322a02b](../../corpus/results/2322a02b-e69a-4e06-bfdb-58085e7959a6.json)
gives an exact test for one pair of labels u and t.

- All solutions of the marking rule mark t from u exactly if a finite
  path of supplied contributions reaches t from u. Equality counts.
  The positive existence and exercise labels have different tags,
  so this application requires a nonempty path.
- Equivalently, every consistent PLG presentation exporting each supplied
  step to weak partial ground derives weak partial ground from u to t.
  The forward argument uses identity and weak transitivity. It works
  without consistency.
- When a solution omits t, assign rank one to its marked labels and
  zero to the rest. No supplied step goes down in rank. We can include
  all those weak steps and the strict full ground of u by the singleton
  t in one consistent presentation. Rank soundness excludes the return.
  This construction concerns one pair. It need not preserve additional
  ground commitments or realize all desired reversals together.

This is a limit on what the export alone implies. A particular
presentation may already include a further reason for the return.

## Which records were exercised?

[Result 84b8b55f](../../corpus/results/84b8b55f-1102-4d97-9d8a-f9d9893b2187.json)
fixes one necessary concrete bearer, its selected self-edge, the exercise
token, every admitted record and every occurrence. The essential label
alone is a stop and supplies positive existence. The exercise has two
records. Both include the essential label as contributor and the
bearer's existence as a member. One counts existence as an enabler,
the other as a contributor. The first is always exercised.

| Second record | Supply after cutting records with existence as contributor | Contribution from existence in every solution | One consistent PLG assignment |
| --- | --- | --- | --- |
| Exercised too | Survives | Yes | Weak return |
| In reserve | Survives | No | Exercise strictly grounds existence, no weak return |

Both rows use `Exercise.exercisedGroups` and satisfy coherence. The
first has an `ExerciseContribution.Step` from existence to the exercise.
The second lacks that step. Its admitted but idle record would give
the wrong answer if counted. These are stipulated uses of the records.
The assignments of exercise and the PLG presentations differ. A single
scenario records occurrence, so there is no evidence here of a backup
succeeding after failure, or of two physically independent powers.
The first row could describe overlapping decompositions of one act.
The formal test requires a contributor role in an exercised record.
It does not count how many processes there are.

## When can deletion expose the contribution?

[Result a61da81a](../../corpus/results/a61da81a-ce4a-4f0a-9e84-29702e1904f9.json)
allows a preliminary restriction to some of the original records,
keeping the stops fixed and preserving **every** originally supplied
label. Then cut records using u as a contributor. Losing the supplied
target t implies a nonempty path from u along which no effect is a
stop. Intrinsic supply at an effect can hide the path from this test.

If the supplied steps have no finite cycle, the path condition
suffices. Keep only the chosen record at each successive effect along
the path. If this damaged supply to one of that record’s contributors,
the effect would reach that contributor and the step back would close
a cycle. Thus the restriction preserves supply before the cut. In the
first row we can simply set aside the record using existence only as
an enabler. These restrictions select derivations. The
[isolation question for two suppliers](joint-suppliers.md) asks for
admissible variations in who operates. No such variations follow here.

[Result e9cbd2e7](../../corpus/results/e9cbd2e7-dfdc-46cb-8f7e-ab4073a72ed1.json)
shows why cycles matter. If any such restriction exposes u as a
contributor to t, u must have supply even after we cut every record
using t as a contributor. The reason is that t itself still has a
derivation after this second cut. The loss of that derivation on
cutting uses of u still traces to an input u. Consequently, demanding
loss in both directions at the same stops would already exclude this
case before testing any PLG axiom. Strict partial ground does not
include that deletion requirement.

In the feedback example the exercise receives supply from the essential
label and supplies positive existence. Existence also contributes to
the exercise. This is a direct supplied step to a label outside the
stops, yet no restriction can expose it. The cut of uses of the
exercise removes the only supplying record for existence. The PLG
presentation permits weak partial grounds both ways. It fails strict
contribution and gives no instance of productive self-creation.
This example tests formal feedback on fact labels only.

## Provisional judgment

[Result eb1bfb64](../../corpus/results/eb1bfb64-4edd-459e-81c1-cb0306a935ab.json)
gives the new transmission premise `40a50663` from the loss premise
`2799c3f0`. The row with both records
exercised separates the converse. Prefer the
weaker premise for tracing a contribution. Requiring all alternative
accounts to disappear would discount a second recorded contribution
even when it is exercised and its effect and joint inputs are supplied.
A mark test and a path test on the same records offer one reason.

[Result c6c32d21](../../corpus/results/c6c32d21-76fb-4892-81fc-563049f52409.json)
uses `40a50663` with the same occurrence match `0f2d357f` and weak export
`644408d9` to reach `e25ee66e`. The match concerns a concrete bearer
necessary relative to w, existing and supporting itself at v. There
is no requirement that w accesses v. The mark premise applies to every
occurring token with a bearer present at its assigned world. The match
alone guarantees neither distinct labels for different occurrences
nor an actual constitutive role for the bearer. For the self-support
ban `7ff89ef4`, `88cd2e74` still needs consistency `53e14bb5` and strict
contribution `f5d8fdb2`. No premise is thereby established.

An independently tracked contribution could warrant the first row.
For example, the [work allocation test](actuality-esse-research.md#what-selective-loss-establishes-2026-11-25-1934)
can discriminate delivery to the working contact from operation of
an interlock when the other inputs have independently bounded output.
This traces work. It tells us nothing comparable about the constitution
of a bearer by an exercise. In a process account the organized activity
itself individuates the bearer. Counting the resulting bearer as a
constitutive input to that very activity would already assume the order
at issue. The rival selecting an essential fact instead of any exercise
(`f6c30939`) challenges even the match. Both remain open.

Reassess on a case that identifies a performance supplying the very
existence of its bearer, with independent grounds for assigning a
constitutive role to that bearer's actuality in the performance. A
discriminator must concern what realizes the performance, since the
presence of its bearer and the survival of the outcome agree in
the two rows. Further deletions on these same records cannot warrant
the assignment of exercise itself.
