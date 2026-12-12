# Does learning about ancestry count in favor of God?

Analyst comparison for #143, 2026-12-12. Attribution deferred.
[Definitions](../../TruthCore/Logic/AncestryTransfer.lean) ·
[Proofs](../../TruthCore/Results/Logic/AncestryTransfer/Solution.lean) ·
[Records](../../specs/ancestry-transfer.toml) ·
[Attempt](../../corpus/attempts/349d62d2-aa41-48af-a196-8de8ac135225.json)

## The condition that matters

Suppose a successful search raises the probability of universal
[ancestry](ancestry-evidence.md) `a96fb7a4` from p to q. Among interpretations
granting ancestry let t be the share by probability satisfying `8626f8a5`
(GOD_4 exists). Let u be that share among interpretations denying ancestry.
If these shares stay fixed, `acrossProfiles` (`bf264e9f`) gives the change in
confidence in GOD_4 existence as **(q − p)(t − u)**. It rises exactly when
t exceeds u. Equal shares leave it unchanged. It falls if u exceeds t.

The proof splits the same event on a finite space before and after the
report. It assumes calibration to a comparison whose likelihood favors
ancestry. Equal reporting chances within each side give a rationale for
stable shares. The controls below calculate every posterior weight under
such a protocol. If a method finds a path more readily in one causal
account than in the other, the shares may change too. One must then
investigate the reporting differences. The proof assigns no odds to a
worldview and assumes no universal link in either direction between
ancestry and God.

Under the [assent rule](investigator-assent.md), use a unit loss for error,
zero for a correct answer and cost k for withholding, with 0 < k ≤ 1/2.
At the investigator's preference for accuracy, with the ordinary role and
goal-relative force rules, belief has a pro tanto reason from this
consideration exactly above 1 − k and denial exactly below k, applied
to q t + (1 − q) u. The result gives no warrant for a unique k.

## One report on three interpretations

In the fork of `7479bde1`, a source grounds two intermediaries, either of
which grounds the same recipient. Source and recipient are necessary.
Each intermediary is absent at one accessible world. All four are present
at the selected world. The episode of inquiry is represented by the second
intermediary. The report concerns the **first**. The fixed tags return
answers about each individual at every world. In these controls the
existence of each ground explains the existence of the individual it
supports. We assign those links on both old designations and tags. Neither
tagging nor inquiry by itself supplies the links.

| Interpretation | What explains the target's existence? | Source causes the recipient's esse | GOD_4 applies | Success likelihood |
| --- | --- | --- | --- | --- |
| Mediated | Existence of the source | Yes | To the source | L |
| Immediate | Existence of the source | No | To nobody | L |
| Brute exception | Nothing | No | To nobody | l |

The last interpretation drops incoming grounds, causes and simple priority
at the target and keeps the remaining immediate links. No path of reasons
ends at that existence fact. It retains a necessary source elsewhere.
Thus this test concerns an ancestry gap even with a necessary individual
available. It gives no evidence that a root is needed to interpret inquiry.
The bare ontic cause field is empty throughout. Causes at esse belong to
the grades frame. The first two interpretations differ over whether the
source is also a cause through its intermediaries. Only the mediated
interpretation meets the universal rule in input 3 of `4fa57ac9`.
Both meet input 10, the conditional from the full GOD_1 description
to GOD_4, vacuously in the immediate case. We stipulate who bears the
name in each case. Failure of input 3 in general would leave the naming
question open.

`pairTest` (`52a8093d`) first restricts the comparison to the mediated
interpretation and the brute exception. Apply `InvestigatorAssent.stages`
to this pair. The source has no incoming reason and its existence explains
the target's, giving determination there in the mediated account.
The necessary recipient has support with a path of reasons.
Inductive supply holds already at the source. Thus the proof can supply
even the consequent of the conditional about an entirely necessary
population, whose antecedent fails here. The success report is fallible
on the exception. From equal prior weights, L = 1 and l = 1/19, it gives
the 19/20 weight in the original skew model. The same consideration
supports concrete presence, coherence of the tags, ancestry, necessary
concrete existence and the full verdict `2b155dfb` at k = 1/10.
Ancestry and GOD_4 existence both fail at the selected point of weight 1/20.

`threeWay` (`d0fc0d2b`) admits the immediate interpretation with positive
prior weight. Both accounts with ancestry cover exactly the tested panel.
For the same report they have equal likelihood, so their relative weight
does not change. By Bayes' formula the three posterior weights are q t,
q (1 − t) and 1 − q. Here u is zero by construction. The probability of
GOD_4 existence rises exactly when L exceeds l. Now `stages` still gives
the reasons for ancestry and necessary concrete existence when q exceeds
1 − k. Its last sufficient condition fails. The immediate interpretation
satisfies ancestry while rejecting input 3. Instead apply `92412215` to
the joint risk. Outside ancestry charge 1 − q once. Within ancestry only
input 3 can fail, contributing q (1 − t). Their sum is 1 − q t.
This gives the whole verdict exactly when q t exceeds 1 − k, even though
the immediate interpretation, where the conclusion fails, is selected as
actual. That exact threshold for the verdict depends on the specified
assignments. A reason to believe a conclusion need not generally support
each premise of a particular proof.

## Three answers from one calibration of ancestry

`trialAnswers` (`2dabeac8`) keeps the report, rates, prior for ancestry and
cost of the first test. Every row raises confidence that GOD_4 exists.
Every row gives a reason to assent to ancestry at q = 19/20.

| Mediated share t within ancestry | Posterior for GOD_4 existence | Strict preference on GOD_4 existence |
| --- | --- | --- |
| 99/100 | 1881/2000 | Assent, including the full verdict |
| 1/2 | 19/40 | Suspend |
| 1/10 | 19/200 | Deny |

These are controls. The likelihoods and allocations are illustrative.

## Provisional judgment

A search capable of exposing a real exception gives a reason to update
toward ancestry upon success if it reports gaps as successes less often
than it reports genuine paths as successes. Tracing a contributor to the
intermediary can work equally well if the intermediary originates its own
later contribution. The record of that search ends before the disputed
exercise. This is a positive reason to expect parity on this report
between the immediate and mediated accounts. The immediate account must
explain the exercise locally. The mediated account can credit the source
if the [exercise itself](exercise-composition.md) depends on it. Evidence
that the source supplies what makes the intermediary exercise its power
would bear on this difference.

I would withhold on GOD_4 existence from this report alone. I lack an
independent reason to estimate reporting errors at the contested target,
to give mediated causation the required share, or to accept the
[naming bridge](whole-description.md) for a real source. The prices of
suspension matter too. Refusing any increase in expected errors can
leave a fallible answer incomparable with withholding even when it
increases expected correct answers. The positive case here takes
resolving questions to be worth a specified risk. To revise the verdict,
test whether the very exercise contributing to the recipient would remain
available given the intermediary but without supply of its contribution
by the source. Then test the full description against the grounds for
applying GOD_4. Any wider comparison must also allow for u and for
differences in how the report is produced. No ontic premise is discharged.
