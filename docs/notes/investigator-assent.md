# When does the mediated argument give a reason to believe?

Analyst formulation for #143, 2026-12-12. Attribution deferred.
[Inputs and standard](../../TruthCore/Logic/InvestigatorAssent.lean) ·
[Proofs](../../TruthCore/Results/Logic/InvestigatorAssent/Solution.lean) ·
[Records](../../specs/investigator-assent.toml) ·
[Attempt](../../corpus/attempts/a51a99f6-304e-42c6-ae52-a76b65221d91.json)

## What would justify assent

Take an investigator trying both to get this question right and to
avoid false answers. A correct answer costs zero, a wrong one costs
one and suspension costs k, positive and at most one half. Equivalently,
taking suspension as the baseline, a correct answer gains k and an error
loses 1−k. This allows different priorities for avoiding error. It gives
the same reward to a correct denial as to a correct affirmation.

On this standard an investigator can have a defeasible reason to believe
that GOD_4 exists even when a premise could be wrong. Result `92412215`
derives this verdict (`2b155dfb`) from the following commitments.

* Each singleton in the finite space is measurable (`96b7a0aa`), so
  the probability comparison can cover every event.
* The probability of failure of a shared condition S plus the sum of
  individual premise failures **inside S** is below k (`f48fe996`).
  Use one probability measure over a finite set of interpretations.
  The actual point need not be the most probable. S can be the whole
  space. For example, when two estimates both require the same
  instrument to work, charge a malfunction once and then count each
  error while it works. Residual failures may overlap, so the bound is
  sufficient. It can overestimate risk.
* The investigator aims at accuracy and treats the evidence as favoring
  each assessable answer exactly when that answer beats its opposite and
  suspension in expected loss (`f756d4b6`). The rule concerns one body of
  evidence applied to the event questions. The specified event contents
  must hold at the chosen point exactly when the corresponding events occur.
  This checks the content map at that point. Whether it preserves the
  intended meanings across all alternatives is an application condition.
  The controls use the events themselves as contents.
* A consideration counts as a reason on the ordinary analysis
  (`eaee221f`) and has pro tanto force under the [goal-relative account](epistemic-authority.md)
  (`0c1a5185`). Even this account, which can deny authority for an
  investigator indifferent to accuracy, grants force here.

The conditional gives a reason **for each premise**, their conjunction
and the conclusion of the [mediated argument](direct-root-supply.md)
(`4fa57ac9`). The same consideration lacks force for their opposites.
Other evidence can outweigh it. This concerns the categorical answer
to each question. At any probability below one for the conclusion,
keeping that degree of confidence has strictly smaller expected squared
error than certainty (`EpistemicAccuracy.regret`, in `49eb8702`).
Giving an answer need not mean raising one's confidence to one. The verdict uses the ordinary consideration-based analysis.
It makes no claim about the separate thin relation `Frame.Reason`
without the further presentation premise `1b74e22c`.

### Where the argument enters

Each alternative supplies a complete profile, base world, grades,
component relation and extension of the name on fixed carriers. The
alternative is distinct from a world accessible **within** that profile.
The event map `inputs` follows the premise order of `3072e9df` exactly.

| Input | Event |
| --- | --- |
| 0 · `d516423a` | Necessary actual root |
| 1 · `ee4ab504` | Excluded middle, fixed here by classical logic |
| 2 · `86efed1a` | Simple priority gives an actual concrete ground for distinct individuals |
| 3 · `da09703b` | Every maximum at esse causes the esse of each other bearer |
| 4 · `0436de86` | Existing at the base implies actuality at esse |
| 5 · `ba3f021c` | A distinct cause at esse of an actual concretum reaches it by a grounding path |
| 6 · `e4e6b0cd` | Comparison at esse gives a maximum |
| 7 · `7067553d` | Actuality requires being |
| 8 · `b26c10a0` | Universal causation at esse transfers to perfections |
| 9 · `09c6d5f0` | No component is first |
| 10 · `1ec205ed` | Full nominal description GOD_1 warrants applying GOD_4 |

The proof calls `DirectRootSupply.godExists` at each point satisfying
the intersection. The last event is the same open naming conditional.
The [description test](whole-description.md) matters here. Where all
earlier inputs hold, confidence in naming already bears on whether the
identified root itself satisfies GOD_4. One cannot price that step as
a harmless change of wording, or infer the full attribute package.
The error bound uses the finite intersection result
`ThresholdBelief.support` (`2aab3e6d`). There is no multiplication of
probabilities and no separate probability premise for the conclusion.
The same reasoning applies to each of several disputed assessments
whenever each meets the conditions.

## How far does the standard itself deserve acceptance?

A false answer can misdirect every subsequent inference relying on it.
Indefinite suspension forgoes even answers that would survive stringent
checks. Someone trying to get answers right has a reason to take both
losses seriously. Averaging the errors under a warranted assessment
tracks how often each answer goes wrong in the represented alternatives,
while an investigator's preference for a comforting result need not track
anything about those alternatives. This gives the standard some force
for a settled question considered on its own. It gives no unique k.
An inquiry with a cheap decisive check still available should also
consider waiting for it. No such information gain is modeled here.

A serious alternative orders policies by expected true and false answers
separately. As `ParetoDominance.accept_incomparable` shows (`c436bc35`),
when an event has probability strictly between zero and one, answering
adds both expected successes and expected failures compared with silence.
The two aims alone leave those options incomparable. The loss of
suspension supplies the missing tradeoff. An investigator who insists on
never adding expected errors can reject it without inconsistency.
Also, pro tanto reasons need no further justified belief about each
reason in this proof. A demand for such credentials faces the separate
[credentialing question](../../TruthCore/Logic/EpistemicCredentialing.lean).

### Tests and present assessment

`c426cd19` applies `DirectRootSupply.tests` (`7479bde1`) to the two
assignments with immediate simple priority. Both have a necessary root.
Of the eleven premises only input 3 varies. In the immediate account
the source supplies each intermediary and the intermediary supplies
the recipient. The source lacks the further causal role. Nobody bears
the name by stipulation and the naming conditional holds vacuously.
In the mediated account the source has that further role and is named.
The co-variation of the conclusion and input 3 is specific to these
assignments. Denying input 3 in general does not entail atheism.

The earlier `skew` measure gives one point weight 19/20. At k = 1/10,
placing the mediated assignment there favors assent even if the other
point is actual. Interchanging assignments favors denial. In the first
assignment of weights every positive k below 1/20 makes suspension
better than both. These numbers test the rule. They supply no evidence
for the weights. Separately, for every allowed k, a uniform lottery
favors each ticket losing although they cannot all lose. The proof
uses `ThresholdBelief.uniformBoundary` at a stricter threshold. This
blocks generalizing from separate favorable verdicts alone. It does
not identify these premises with lottery tickets.

**Provisional judgment.** The rule makes the positive case precise for
a truth-directed investigator who accepts its tradeoff. I find its
application to the whole argument unresolved. Supplying an instrument's
present exercise can explain why a source gets credit for a mediated
effect. Supplying the instrument's existence alone leaves open whether
the exercise originates with the intermediary. This is a real difference
for input 3, since that premise demands causal reach to every other
bearer. I would look for a reason why, at esse itself, every relevant
exercise depends for its contribution on the same source. The
[exercise analysis](exercise-composition.md) identifies what an
independent contribution could leave out. Even a favorable answer needs
a defense of input 10 and a joint assessment including the other inputs.
An evidence-based bound surviving both challenges would move me toward
assent. The model supplies neither such a bound nor a reason to favor
denial. For now I would suspend on the strength of this route alone.
