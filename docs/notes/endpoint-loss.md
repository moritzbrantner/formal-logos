# Which individual's existence made a difference?

Analyst tests for #143 at `5d6bd5768`, 2026-12-12. Attribution deferred.
[Definitions](../../TruthCore/Explanation/EndpointLoss.lean) ·
[Proofs](../../TruthCore/Results/Explanation/EndpointLoss/Solution.lean) ·
[Applications](../../TruthCore/Results/Explanation/EndpointLoss/Applications.lean) ·
[Attempt](../../corpus/attempts/8cd45f59-5c92-45de-acb9-cc79860f98e5.json)

**Joint absence can identify a path only with evidence about direction
and what the comparison preserves.** The same observations can support
the reverse direction under a different assignment of inputs. Even
a sound test by accessible absence cannot identify the contribution of
a necessary individual's existence.

## What to check

Take the [ancestry premise](existence-ancestry.md) `a96fb7a4`. Fix two
distinct existence facts. Ask whether a nonempty path of reasons at the
selected world leads from the first to the second. Each step answers why
a fact obtains (EXPLAINS_1). No transitivity, production of esse or
individual sufficiency is presumed.

Use [tags](existence-designation.md) evaluated on those individuals.
Before inspecting losses, specify which inputs could affect each output
and which comparisons leave the process for that output undisturbed.
When such an output disappears, list every candidate input that was
present and disappeared in the same comparison. The open requirement
`Fits` is that each list contains **some** actual reason for that output.
The reason can differ between trials.

* `25813ab3` justifies this requirement for one class of records. All
  admitted records have true prerequisites and effects here and carry
  the truth of all members together to the effect at accessible worlds.
  For each selected output true here, one admitted record has enablers
  that persist in this comparison. Its contributors are candidates and
  actually explain that output. If none of those contributors had been
  lost, the record would still give the effect. Each condition matters
  to this rationale. A disabled interlock can halt a process with its
  working inputs intact. A rule for what usually happens can fail on a
  trial even with all inputs present. Reading a correlation as an
  explanatory role would beg the question.
* `dad6babb` checks what the lists themselves identify. A fitting
  relation exists exactly if every admitted list has a member. Require
  this first. Mark the initial fact. Add any output with one list all
  of whose members are marked. The inductive rule marks the distinct
  target exactly if **every** fitting relation contains a path from
  that initial fact to the target. For the converse, allow a link
  whenever marking its input implies marking its output. Each unmarked
  output has an unmarked candidate on every list, so this relation
  fits. It cannot reach an unmarked target from the mark. The converse
  concerns unrestricted relations. Such a witness need not meet extra
  demands like well-foundedness.
* In `isolated`, at one accessible comparison only the designated
  starting fact may be lost outside the tested outputs. Require
  well-founded descent through candidate inputs from the target.
  If the target was present and disappears, the rule marks it. Any
  lost but unmarked output would have a lost but unmarked candidate
  input, violating descent. This part takes no proposed reason links.
  The step to actual reasons still needs fit.

Here `DerivativeJointPower.Supply` implements induction over lists of
alternative candidates. In `JointExistence.missingInput` the derivation
uses every prerequisite of a factual rule and finds some missing input.
Here the identity of the input is specified in advance. Demanding the
mark on every candidate protects the conclusion under rival choices of
which missing input actually explains the loss. It gives no reason for
treating all candidates as joint causes.

## A matched test

In `2a40d548` the same two individuals, called donor and target for
reference, are present together or absent together. Two tied candidates
contain both or neither. Exactly one is realized in each world. The
middle fact reports realization of the populated candidate. A further
condition can be present or absent independently. Both individuals and
both other facts are present here. Compare two accessible empty worlds.

The initial test treats the middle and target facts as outputs. The
middle has the donor and the other condition as possible inputs. The
target has the middle and the other condition. The entries below say
whether the proposed reasons fit these lists, given the selection of
outputs for testing.

| Reasons here | Other condition lost too | Other condition retained |
| --- | --- | --- |
| Donor → middle → target | Fits | Fits |
| Other condition → middle → both individuals | Fits | Fails at the middle |
| Target → donor and middle, target brute | Fails | Fails |

The full table of truths is identical. There is no copied link from
an old designation. The first assignment has records carrying truth
across worlds. It gives [coverage](ancestry-evidence.md) for the target
and lacks it for the donor. The second explains the target through
realization without a path from an existence fact. The bare X1
population law is shared. Only the second row specifies this particular
explanatory role for realization. The last row meets `OneBrute` at the
target, with ancestry for the other contingent existence fact.

The condition that survives in the second comparison rules out its
being the **lost** input. There is still a substantive dispute over
whether realization was an undisturbed output of a stable rule. A
permissive value order allows either tie to be realized. Holding a
consideration favoring one outcome fixed need not fix which occurs.
In `unprotected`, test only the transition from realization to target.
The value assignment now fits both comparisons. A primitive choice by
an individual could vary for the same reason. Neither side gets a
deterministic rule for free.

In `reversed` the target is itself a primitive input. Test the donor
and middle instead, each with the target and the other condition as
candidates. On the very same comparison retaining that condition, the
brute assignment fits and gives a path from target to donor. Nothing
explains the target. This identifies the disputed evidence more
precisely than exempting every output, which would let anything pass.

## Implications for belief and the root

`20d12ae7` gives a path and coverage for the singleton target under fit
and successful marking. Restrict proposed reasons to those starting
from contingent facts. The restricted relation still fits because
every lost input was true here and false at an accessible world. Thus
the designated starting fact must itself be contingent. With faithful
designations, its individual cannot be necessary.

`localAssent` applies the [accuracy comparison](investigator-assent.md)
to the path **and** the starting fact's contingency together. Use a
finite probability space of interpretations with measurable singletons.
On a set of probability greater than 1 − k the endpoints must be
distinct, the actual reasons must fit and the test must succeed. Charge
a mistake one, a correct answer zero and suspension k ≤ 1/2. The
probability of error on the conjunction is below k. Assent beats both
denial and suspension. Under the investigator's stated accuracy aim,
standard, ordinary role and goal-relative force rules it has a reason
in favor and no opposing force from this consideration. The bound
allows correlated errors. Reliability of the test as interpreted by
the investigator remains open. With costless suspension the strict
bound cannot hold. Where the interpretations disagree, the
[existing answer thresholds](ancestry-evidence.md#ancestry-against-its-denial-and-suspension)
allow suspension or denial depending on the evidential weights.

In `sourceLimit`, keep agreement, determination, ancestry, a contingent
start and the support path premise of `b647e4b1`. Its necessary actual
root conclusion `d516423a` follows. The source on the selected path is
necessary and the selected endpoint contingent. **No fitting test of
this form can mark that endpoint starting from that source.** Detecting
another path would be compatible with this result. A test that disables
one contribution while the individual persists could bear on its
exercise. To establish a path from its existence would require an
additional link.

## Provisional judgment

I favor a local inference when evidence fixes the direction independently
and shows that the comparison really isolates a received contribution.
For the [manuscript example](existence-ancestry.md), dated production
records could establish that a scribe worked on this copy before its
completion. A missing signature could instead indicate lost attribution.
Even verified work on this copy would leave the further questions whether
that scribe's existence explains that work and whether the copy itself
would be absent without it. A substitute able to finish the same copy
would also defeat a simple loss test without erasing the original work.

I retain suspension on universal ancestry from this evidence. No
record here establishes an independent order of inputs at the first
population, a stable process at that boundary, or the required error
bound. The matched cases show why the truth table cannot supply those
facts. This does not favor denial. For the necessary source the next
test should trace an independently identified contribution through
changes in its exercise while the source persists, then examine what
establishes that existence itself contributes. The
[exercise records](exercise-alternatives.md) illustrate the remaining
difference between a contributor and an enabler. Assigning the role
on the strength of the very path at issue would add no warrant.
