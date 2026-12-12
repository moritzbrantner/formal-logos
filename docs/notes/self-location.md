# Am I the one whose instruction governs?

Analyst formulation for #143, attribution deferred. Evidence at
`c2d2ab0d3` plus this [vocabulary](../../TruthCore/Causality/SelfLocation.lean),
[proof](../../TruthCore/Results/Causality/SelfLocation/Solution.lean),
[specification](../../specs/self-location.toml) and
[attempt](../../corpus/attempts/07d2e7cf-5eee-4932-a515-18c41e675940.json).

The joint case of the [end-setting comparison](end-setting.md) gives
every subject the same grounded descriptions. Add two yes or no
answers to “Does the governing end switch in my comparison?”
These are the data in `603c9040`. The descriptions can pick out
the giver even when those answers leave open “Am I that giver?”

The schedule specifies which instructions switch together. A subject
could have the whole schedule as common information without knowing
which rows are its own. Giving the subject the sets of switchers
**in its own comparisons** would change the result.

## Identifying the giver by description

`3a73b930` supplies `721c403d` under four open premises. Use the same
efficient total giving of esse (`a2c88ad4`) to an actual participant
as before. Each comparison pairs two assignments to all candidates.
A switch means going from the other end to the first. The executor
is fixed across a comparison. The governing end can switch even if
the executor delivers a fixed result.

1. Direction (`298dc2a1`) makes every giver's instruction agree with
   the governing end for every admitted assignment and executor.
2. The protocol (`253d59dc`) supplies two comparisons per subject
   for each such recipient. Both assignments are admitted and
   the subject switches in each comparison.
3. Isolation (`27459598`) says no other candidate switches in both
   comparisons of any such giver. It ranges over **all** candidates,
   as required by the [review of the description argument](foundation-comparison-review.md#independent-semantic-challenge-of-821bc92cb-and-repair-b7a0458d2).
4. Reading (`9687af07`) requires that for each such giver in
   `PURE_ACT_1` with the selected determination, some executor
   works for both comparisons. Whenever the governing end switches
   there, the giver actually apprehends with cognitive basis that
   there is at least one giver and all givers switch.

In each comparison of a giver the end switches, so all givers
switch. Treat each resulting set of switchers as a derived
assignment with positive verdict. The two sets for a giver isolate
that individual. `EndSetting.uniqueBeforeUptake` excludes two givers
even before Reading. Thus the comparisons indexed by any giver of
this recipient are the same ones. Reading supplies the restrictions
for `EndSetting.accessFromDirection` (`a7cba7fd`) on these derived
assignments. These are mathematical inputs to that proof. There is
no claim that they belonged to the original trials.

The [giver argument](giver-access.md) (`5ded0875`) still needs
recipient `8bc0c8d1`, preservation `191395d0`, purity `44e39691`,
fidelity `d3d9cd29`, integration `67e8878d` and reference `bbc437f6`
to reach `00d02e10` from access. The descriptive and centered
contents have separate apprehension and basis relations here.
Following [review #2422](../reviews/pr-2422.md), `NOESIS_2` requires
a true, actually apprehended, cognitively grounded content about that
very bearer. It permits descriptive reference. The step to
`29818edd` via `01a7d598` still takes `593d7307`, `75974d26` and
the recognition premise `8ba44d60`.

## Locating the subject

`f6f4bdd6` assumes direction and the protocol. Fix the participant,
**a particular giver** g and an executor. This test needs neither
isolation nor unique giving. The positive answer to comparison i
means “the end switches in **my** comparison i.” Its truth at
candidate a is evaluated using a's comparisons. A statement that
the end switches in a named office's comparison can instead go in
the passive information, which can include a common transcript.
This difference in evaluation is the proposed first-person reading.
Whether a real thinker grasps anything in that way remains open.

By `track`, the answer holds at a exactly when g switches in a's
comparison. Both answers hold at g. Among candidates with g's
passive information, ask whether g alone has both positive answers.
By `CorrectionCriterion.characterization` this is equivalent to
exact classification of identity with g from the combined data.

For `Locates`, keep just those positive answers g actually apprehends
with cognitive basis. The remaining candidates reduce to g exactly
when no other subject with the same passive information switches g's
instruction in all those comparisons. This tests the information in
the subject's own grasp. It grants no closure of thought under
inference and no actual judgment “I am g.” Centered contents here are
sets of subjects, so two tests with the same extension express the
same content. A finer account of presentation could distinguish them.

## A delegate can get both answers

In `603c9040` the source stays an actual root and efficient total
giver to the producer. Keep the joint descriptive model of
`GiverAccess.tests` (`2e5be333`), including its stipulated cognition.
Every candidate has exactly the same grounded descriptions. The
source sets the end. A comparison can coordinate several instructions.
The first comparison of the source switches source and supporter,
the second switches source and recipient. Each individual assignment
separates one candidate other than source from the rest. Two original
assignments always leave at least one other candidate with the same
two instructions as source (`noPair`). Thus `90e29bce` fails here
even though both sets of switchers together isolate source.

Use the role called recipient as executor. The table gives whether
the end switches in the two comparisons assigned to each subject.
Only the supporter's second comparison varies.

| Subject | First | Second if supporter repeats | Second if supporter acts separately |
| --- | --- | --- | --- |
| Source | Yes | Yes | Yes |
| Supporter | Yes | Yes | No |
| Recipient | No | Yes | Yes |
| Producer | No | No | No |

The repeated pair models the delegate's request being accompanied by
the principal's matching switch each time. The comparison records
coordinated instructions. It leaves open who causes whose instruction.
With repetition even both grounded answers added to the shared
descriptions leave supporter and source together. Without repetition
an exact criterion exists, yet the first grounded answer alone still
leaves both. Taking up the second answer excludes the supporter too.
In either plan the source has `NOESIS_2`. No physical causation, success of
execution or change of subject is inferred from the table.

### What extra information suffices?

In the [applications](../../TruthCore/Results/Causality/SelfLocation/Applications.lean),
`repeatedWithComparison` adds just the answer to “Did the same set
of candidates switch in my two comparisons?” Of the two subjects with
both positive verdicts, that holds for the supporter alone. This extra
distinction restores exact classification.

More generally, `ownSwitchers` takes the sets of switchers in the
subject's own two comparisons as data. For an actual participant and
a fixed giver g, check whether every candidate who switches in both
comparisons equals g. By the protocol the subject itself switches in
both. By isolation the test succeeds when the subject is g. This gives
an exact classifier without any assumption about direction, responses
or actual uptake. To apply it in thought one still needs access to the
relevant sets as one's own and the comparison with g.

### Does the subject grasp the conclusion?

The [self-ascription test](../../TruthCore/Results/Causality/SelfLocation/Applications.lean)
takes the case without repetition further. At source both centered
answers are grounded. Each answer admits a second subject. Their
intersection is precisely the set of givers to the producer.
The source still lacks apprehension of that set as a centered
content in `grasps`, which allows just the two answers. Adding the
conjunction in `combined` preserves every earlier grounded answer
and supplies this very content with a stipulated basis at source.
This is analogous to integration of descriptions in `67e8878d`.
The latter would need a separate application to centered contents.
These application lemmas have no separate comparator entries.

The automatic omission search stopped at `q.toProfile.essenceOf`.
The comparisons are direct Lean constructions. The structural search
for Reading returned `SourceIntellectControls.subjectGroundedApprehensionPreserved`.
That theorem uses transfer and a realization rule for some apprehended
content. It supplies no restriction to the candidates who switch.
`EndSetting.recordCriterion` varies the setter with the executor and
assignments given. Here the setter stays fixed while the subject
determines which pair of assignments enters the test. The complete
data criterion and actual apprehension have different inputs.

## Provisional judgment, 2026-12-12

I favor a limited claim about practical understanding. Someone
correcting the attribution of an instruction has a reason to compare
cases where different colleagues join in. If the standard tracks
the same contributor across those cases, the comparison has a
specific advantage over repeated agreement. Its force depends on
excluding other contributors who always switch together and on
understanding that the standard follows the instruction. A
coordinator who forwards requests to a principal can understand
the response to each request quite accurately. The principal's
regular agreement explains why the coordinator would observe the
same switches even while lacking final authority. A comparison in
which the principal holds its instruction fixed would test that
explanation.

This supports testing the attribution when divergent assignments
are available. I find no reason here to require a pure-act giver
to entertain such assignments, to know a universal restriction on
all givers, or to identify itself by this procedure. The protocol
idealizes even the ability to assign instructions to every candidate.
It supplies neither an ability to vary one's act in reality nor a
first-person grasp of doing so. An impersonal supplier can leave
all the cognitive work to the recipient, disputing transfer as in
the [earlier assessment](giver-access.md#provisional-judgment-2026-12-12).
These comparisons leave that dispute and the warrant of the
recognition premise unchanged.

Reopen if the source itself must correct a mistaken attribution by
taking responsibility where a delegate must refer the very same
case onward. The reason for requiring that correction must survive
holding all descriptive reports and successful delivery fixed.
Conversely, an account allowing the same competent response in
both roles would remove that reason for self-identification.
