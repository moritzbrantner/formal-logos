# What should an investigator affirm while asking the question?

Analyst argument for #143, 2026-12-12. Attribution deferred.
[Lean statements](../../TruthCore/Explanation/InquiryPresence.lean) ·
[Proofs](../../TruthCore/Results/Explanation/InquiryPresence/Solution.lean) ·
[Argument records](../../specs/inquiry-presence.toml)

## A reason to answer yes

Try to doubt that any thinking is going on. Attend to the present
questioning, even if the answer, the history of the exchange and the
identity of the thinker are all in doubt. Taking the question seriously
is itself an episode of thought. A delusion about the subject matter
can leave that activity intact. This is the first-person case in
[the earlier inquiry assessment](actual-inquiry-presuppositions.md#continuation-inquiry-supplies-a-truth-about-its-own-actual-occurrence).
It supports `e81971f1` for someone actually doing this. Neither a
transcript nor the ability to produce a sentence establishes that
the performance has occurred.

Why go beyond rejecting a denial and actually assent? For a question
already under consideration I favor two aims. Avoid error and arrive
at a correct judgment. When a fixed alternative does better on at
least one aim without losing on either, in **every** case the
evidence leaves live, exclude the inferior answer. This gives credit
for resolving the question. An error-only rule would treat getting
every answer right and declining to answer any question as equally
successful. It can suit a task of avoiding false assertions. It
leaves out the very success the investigator seeks in trying to
find out whether something is so. I would reconsider this comparison
if the answer were unavailable, if there were competing costs or if
the investigator had grounds to doubt the classification of the
activity as thinking.

Result `f962ea85` applies the rule to affirmative and negative answers
and suspension, with all three available. It uses
`ParetoDominance.CertifiedDominated`. For a nonempty set, assent is
the sole permitted answer exactly if the question has an affirmative
answer throughout. A single live case on either side suffices for
**all three** answers to survive when the other side is also live.
That permissiveness limits the rule as a theory of uncertain
judgment. Here it isolates a reason for assent independent of
probability weights. A rule for what to affirm need not describe
what anyone believes.

Consider a skeptic who allows a stored question to be replayed after
the investigation has ceased. The same words can accompany either
presence or absence of thought. With only this evidence suspension
survives. Preserving the very activity of questioning while varying
its external objects gives a different result. In Lean, `Performs`
is a supplied predicate for that activity. The selected case has
a performance and each performance counts as an occurring thought
in its case. `InquiryPresuppositions.observedEpisodeOccurs` supplies
the witness. No claim follows about an unperformed denial, a bare
sensation, the truth of the questioner's other beliefs or a machine's
experience.

## Which existence claims inherit that reason?

* The occurrence test `f962ea85` reaches assent to some existent
  (`43253cd8`) under representation `13b5b929`. The population test
  `f08252b7` starts with this same target specialized to existence at
  the selected world. It reaches `56f68b40` with `0436de86`, using
  the [adopted reading](cogito-esse-1113.md) of real existence in
  act at esse. These are the earlier transitions `46c875b1` and
  `5a8cda5c` applied within each assessment. Neither argument
  requires a persisting self. The bearer route remains available.
* A process account can take the episode itself as real while denying
  it needs a separate subject. I favor admitting at least the token
  or an actual realization. Two simultaneous attempts at the same
  question can cease separately while its content stays unchanged.
  Their occurrence requires more than the availability of that
  content. This consideration favors a real instance without settling
  its individuation. The map in `13b5b929` alone could point every
  episode at an unrelated existent. An application must show how
  the selected inventory includes the performance. A theory with
  occurrences as primitive truths and no corresponding candidates
  can withhold this bridge. It owes an account of those token
  differences, and can supply one by indexing primitive occurrences
  separately. The test gives no reason to reject such an indexing
  merely because it lacks subjects.
* For `b19ffd92`, result `67e29238` keeps `dfee0762`, `e3912d37` and
  `a96fb7a4` from `02ea5861`. It substitutes actual concrete
  population and excluded middle (`ee4ab504`) for accepting any
  contingent existence fact (`ef6ba28b`). It composes
  `necessaryOrContingentFromActual`, `failure_transport` and
  `ContributionDescent.necessaryConcrete`. The witness can change
  in the contingent branch. Across assessments even the necessary
  witness can vary. Within each one it stays fixed across accessible
  worlds. Excluded middle concerns truth in a fixed interpretation.
  The investigator need not know which branch applies.

The [application `fromInquiry`](../../TruthCore/Results/Explanation/InquiryPresence/Applications.lean)
makes the preference explicit. For each of these questions about
population and necessity, under its respective premises, answering
yes does better than answering no and better than suspending in
every assessment that retains the performance. The second comparison
does not assign a probability to the first conclusion.

The omission search for `56f68b40` could not translate fact truth
in `arenaOn`. The [worked test `Example.representationTest`](../../TruthCore/Results/Explanation/InquiryPresence/Applications.lean)
starts from the existing `AssertionRetorsion.controls` case with
an occurring thought but an empty existence extension. Keep that
occurrence and add the representative in the second assessment.
Both satisfy the local contract, agreement of existence facts,
ancestry and determination. The latter two have no contingent
instance. Assent to occurrence alone survives on its question.
All three answers survive for population and for necessary
existence. This comparison shows what omitting representation
allows formally. It leaves the intended inventory open.

I favor the agreement premise for facts chosen precisely to say
that this same individual exists. That rationale fails for a
description whose satisfier changes between worlds. I see no
comparable reason from performing inquiry alone to accept either
ancestry or determination. `f08252b7` requires both throughout the
live assessments for its modal inference. An investigator who grants
the reality of the performance can still dispute whether there must
be a predecessor or a contribution traceable to a source. The
[regress with contingent members](contribution-descent.md)
illustrates the latter dispute.

## An all-necessary regress

Add `2aa97789`, linking support of a necessary individual to a path
of reasons. Result `528a9e47` takes the same fact premises and
excluded middle. If `d516423a` fails, there is no contingent existence
fact. Every actual concrete individual is necessary. With acyclic
actual concrete grounding, every such individual starts an infinite
chain of distinct actual concrete grounds. An empty population would
make this last condition vacuous.

The successor interpretation has a nonempty population. Each
individual receives support from the next and the very same edges
give reasons for existence. The reasons are true and the support
path premise has actual instances. The conditions triggered by
contingency hold vacuously. A defender can take the entire necessary
order as primitive and offer the uniform rule for every local
dependence. This gives an answer for each member conditional on
its successor. It does not derive the actuality of the order from
independent inputs. The example establishes formal compatibility.
It gives no positive evidence that actual grounds are arranged this way.

The worked application `Example.sharedInquiry` varies just one
edge, used for both grounding and reasons. Both cases have the same
episode represented by 0, with no bearer assigned. Removing the
edge from 1 to 0 leaves 0 a necessary root. Keeping it gives the
successor regress. In both cases the investigator's evidence for
occurrence and population is the same. Assent to necessary concrete
existence survives as the sole answer. On the question of a
necessary root **all three answers survive**, including suspension.
The two assignments neither identify the episode with the root by
argument nor give evidence for these particular grounds.

The exact extra condition is that **if** every actual concrete
individual is necessary, then some actual concrete individual has
supply in the sense of `ActualConcreteSupply`. Under the stated
background this is equivalent to `d516423a`. The proof uses
`supplyRootEquivalence` (`89605d34`). A source itself can be the
recipient, so invoking that condition alone would assume the point
at issue. I would revise the present tie on the basis of inquiry
alone if the performance provided a reason why, even in a necessary
order, at least one recipient cannot have an endless chain of
distinct grounds. With acyclicity that would exclude the entire
rootless case. Necessity of an individual by itself settles neither
that question nor the identification of any root with God.

## Does losing belief reasons cost the argument its first witness?

[Worked comparison](../../TruthCore/Results/Explanation/InquiryPresence/Doubt.lean) ·
[Attempt](../../corpus/attempts/f035ec0e-6947-4e27-ba25-6e91669235a0.json) ·
[Earlier warrant assessment](actual-inquiry-presuppositions.md#4-a-direct-ground-is-not-an-arbitrary-stopping-point)

**For someone actually doubting, I favor assent to the existence of
something concrete** in the sense of `56f68b40`, given a domain that
admits actual instances of thinking and counts real existents as in
act with respect to existence. This is the first premise of
[`fc46b7f9`](../../corpus/arguments/fc46b7f9-32d0-416d-8f72-5bc908992f30.json).
I give greater weight to the actual episode than to any theory about
how one checks reasons. Trying to doubt again supplies a further
instance. A recording of the same words does not. This makes an
actual occurrence a candidate for what exists here even if we cannot
identify a continuing subject.

**What the credential challenge changes.** Retain some warranted
belief. Require a surviving basis for each warranted acceptance and
let every surviving supporting basis give its subject a reason to
believe its content. Then `b3ddb7c4` yields at least one belief reason
(F6). The reason holder must be present here (`ada25623`) and
classification must hold (`0436de86`) to use `b50727e1`. The
[credential comparison](credential-repair.md) gives a joint model
of warranted acceptance and both basis rules with universal
credentialing, presentation
and well-founded priority (`cb9fe0e9`). With excluded middle, `5945b928`
locates a credential with reasons but none prior to the certified
instance. The population step in `withPopulation` needs no credential
policy. Universal credentialing, presentation and well-founded priority
together with a prior reason for every credential of an active instance
rule out all belief reasons and hence warranted belief under the two basis rules
(`134bb9d9`, `25e0c5b2`). Someone who accepts warrant from a reliable
process without a basis available to the subject can contest the
first rule. The omission controls in `warrantControls` leave the
reliability question open.

**If that route fails**, the bearer-free route from occurrence
(`46c875b1`, `a4c8b0ce`, `5a8cda5c`) remains available given
representation (`13b5b929`) and classification. The second trial worker
restricted representation to realizers of this doubt and combined it
with the existing `populationFromDoubt` route. We do not infer strict
weakening or exhaustive coverage. The inventories below use one
episode, so the existing representation rule suffices.

The worked example `Doubt.comparison` applies `f962ea85` to **different
witnesses**. It holds a performed and realized doubt fixed. The
candidates are the subject and the episode. Each row specifies its
entire local inventory. The assignments are stipulated. Classification holds by construction.
Reason-holder presence is vacuous in rows two and three.

| Admitted here | A reason to believe some content | Episode represented here | Something concrete here |
| --- | --- | --- | --- |
| Subject only | Yes | No | Yes |
| Episode only | No | Yes | Yes |
| Neither | No | No | No |

Across the first two interpretations alone, **assent is the only
permitted answer** under the two accuracy aims. No one candidate exists
in both. Adding the last row permits assent, denial and suspension.
This compares answers from outside the interpretations. It supplies
no internal reason to an agent with no belief reasons. A reason to
suspend is outside that predicate.

The last row accepts an occurrence while admitting nothing at the
world where it occurs. One can index occurrences as primitive truths
without quantifying over the tokens in the inventory. Both readings can distinguish performing from
replaying. That distinction alone cannot settle which inventory to use.
For the unrestricted question of what exists, I count actual processes
among the candidates. I see no independent ground here for excluding
them. The model supplies no evidence for that exclusion. I would reopen this assessment if the
performance were in doubt, if an account of the target domain excluded
both that episode and its subject, or if the relevant instances failed
classification. A counterexample elsewhere defeats the universal
classification premise but can leave both specific witnesses intact.
The parent argument uses that universal premise separately. Before
carrying the event reading further, test its remaining universal claims
in a domain that includes episodes. This comparison settles neither
those claims nor the conclusion about God.

The [joint test](direct-root-supply.md#grounding-an-episode-and-causing-its-exercise)
now answers the compatibility question affirmatively for one explicit
assignment. The live dispute there concerns attribution of the exercise
even when every party admits the episode.
