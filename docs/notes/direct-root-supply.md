# Does a cause of existence have to ground its effect directly?

Analyst comparison for #143. Attribution deferred.
[Conditions](../../TruthCore/Causality/DirectRootSupply.lean) ·
[Proofs](../../TruthCore/Results/Causality/DirectRootSupply/Solution.lean) ·
[Records](../../specs/direct-root-supply.toml) ·
[Attempt](../../corpus/attempts/60dd080a-4461-408f-bbec-d3b3b7a369d8.json).

## Conditional answer

For the cause correspondence in the description argument, it suffices
that every distinct cause of an actual concretum's esse reaches it by
a nonempty finite path of actual concrete grounds.
In `3072e9df` the sole change to `bf674f5f` is from one actual concrete
grounding edge (`cb1cdea9`) to one or more (`ba3f021c`). Both rules start
at the very cause and end at its actual concrete recipient. Each step
requires a concrete source present at the selected world. The first step
therefore supplies actuality even for a cause whose existence was not
given. The last step rules out any such path into a root. Conversely,
each edge is a path (`8b0977d2`). Thus `rootIff` preserves exactly the
roots when we temporarily take paths as edges. The original profile
keeps its edges unchanged. The source check uses `actualOfPositiveGroundPath`.
The earlier `ConcreteSupportActualPaths` concerns support at another
world for a necessary target. Here even a contingent actual concrete recipient
qualifies and no edge between worlds is transported.

Apply `ProducerRoot.godExists` in this auxiliary profile. The same
necessary actual root (`d516423a`) remains available, and every distinct
simple prior still supplies a one-step path (`86efed1a`). The grades
argument retains excluded middle, existence to actuality, the ascent
from grades to a maximum at esse and the rule that each maximum causes
the esse of every other bearer of esse. A maximum here has esse and
nothing exceeds it. A distinct maximum would therefore have a path into
the root. The remaining premises still concern actuality implying being,
transfer of every perfection of the other bearers from the universal
cause, exclusion of first beings from components, and the full naming
premise (`1ec205ed`). Only the existence conclusion is registered.
Neither a bare root nor ancestral reach alone supplies those premises.
Take the path premise directly to test the weaker option. Expanding it
via the direct one adds no independent support.

## Where the difference matters

With excluded middle and the direct rule, the remaining grades,
actuality and causal premises at a necessary actual root already force
`fd70e443` before naming (`f24293d0`). The root grounds every other
actual concretum by `necessaryRootCommonGround` restricted to esse.
Any necessary actual concrete recipient with an actual concrete ground
differs from this root. The root therefore supplies a necessary actual
concrete ground. Its grounding role in accessible worlds is left open.
The recipient's presence at the base is a separate hypothesis.
`ActualConcreteGround` checks the source's presence, and `NecessaryAt`
checks existence only at accessible worlds. The base need not access
itself.

In [the fork](population-paths.md), `alternatingPaths` identifies a
necessary root yet rules out this conclusion. At the base the source
grounds each of two intermediaries, and each grounds the recipient.
In each alternative just one intermediary survives. The source and
recipient always exist. The population paths relate **worlds**. The
new paths relate **individuals at the base**. The former secure the
root under their own assumptions and confer no causal interpretation
on the latter.

`7479bde1` checks the following assignments on that fork. The source
outranks the others at esse. It and the recipient also share another
perfection, so the transfer rule has a case beyond esse when the source
is universal. One intermediary is a component of the recipient.

| Reach of causes at esse | Simple priority | Outcome |
| --- | --- | --- |
| Immediate steps plus source to recipient | Immediate steps | All inputs of `3072e9df`. The source bears the name. The extra principle that each distinct cause of an actual concretum's esse is simply prior (`b50fb858`) fails. |
| Same | Also source to recipient | `b50fb858` holds. Priority gives a path, while `86efed1a` fails. The full description argument applies in the auxiliary profile. |
| Immediate steps only | Immediate steps | Both direct correspondences and `b50fb858` hold. The maximum fails to cause the recipient's esse. All other inputs of `3072e9df` can hold with the name applying to nobody. |

The first and third assignments have nontransitive simple priority.
In `scope false` the source precedes each intermediary and each
intermediary precedes the recipient, but the source does not precede
the recipient.
No order law for priority occurs in the registered argument. Adding
`b50fb858` to `86efed1a` restores the direct cause rule
(`directOfPriority`), hence the original supply problem. The second
assignment shows precisely which priority correspondence it gives up.
The finite omission search for the causal rule stopped at the unsupported
`G.toCausalityFrame.history.now` field. The checked cases use the Lean
definitions on the existing fork. The name is interpreted by stipulation
in each test. The empty extension satisfies the naming conditional
because no maximum has universal scope. These are formal separations, with no finding that any assignment
is metaphysically actual.

## Warrant and the limit of mediation

The best reason to allow a path is the distinction between exercising a
power through an instrument and making the final contribution oneself.
When an intermediary has only the power currently supplied by the
source for this very effect, removing that supply while fixing the
other conditions disables the intermediary's contribution. A source
can thus account for an exercise through a replaceable instrument. A
generator feeding a load through either of two converters illustrates
the distinction. Replacing a converter preserves the generator's role.
A maker who supplied a charged battery in the past can disappear while
the battery continues powering the load. Production history alone would
misclassify that case.

In the tests CAUSE_2 always means causing a bearer to have the specified
perfection. Its extension varies at fixed grades. Both respects enter
one frame. `UniversalCauseTransfersPerfections` continues to require
the universal source of esse to cause each actual perfection of every
distinct effect whose esse it causes.

The example concerns operation. To apply it to existence one must show
that a distinct cause at esse exercises its power in this world's
concrete supply of the recipient's being and that the selected steps
trace the exercise to its endpoint in finitely many stages. This is
plausible for an account on which each intermediary acts instrumentally
in that very supply. The example establishes neither the existence of
such an instrument of being nor that every cause admits this resolution.
No inference from a path to CAUSE_2 or to explanatory sufficiency is
used. No asymmetry or well-foundedness of grounds is needed.

A serious alternative grants the source responsibility for the
intermediary's existence while assigning the recipient's existence to an
exercise originating with the intermediary. Supplying an agent and
supplying what the agent does differ when its exercised power varies
while its own existence remains fixed. This distinction gives a reason
to resist extending causal responsibility by mere concatenation. Its
application at esse remains open. On the third assignment the cost is
the universal causal rule at the maximum (`da09703b`), even with the
same grades. The path bridge itself survives.

Provisionally the mediated account better accommodates instrumental
action than a demand for a direct ground from every cause. Its advantage
for existence depends on identifying an exercise that actually supplies
the recipient's esse. The strongest next test is to fix the intermediary's
existence and vary the source's contribution to that exercise. Evidence
that the source only sustains the agent would favor the restricted
account. Evidence that its contribution enters every available exercise
supplying this recipient would support mediation in that case, leaving
the scope of the maximum and the naming rule open.

## Grounding an episode and causing its exercise

Analyst comparison for #143, 2026-12-12. Attribution deferred.
[Conditions and examples](../../TruthCore/Causality/EpisodeGround.lean) ·
[Proofs](../../TruthCore/Results/Causality/EpisodeGround/Solution.lean) ·
[Decision](../../TruthCore/Results/Causality/EpisodeDecision/Solution.lean) ·
[Records](../../specs/episode-ground.toml) · [Decision records](../../specs/episode-decision.toml).

**Yes, one domain can do both jobs.** The
[worked application](../../TruthCore/Results/Causality/EpisodeGround/Applications.lean)
checks all thirteen premises of `fc46b7f9` together with the representation
of a thought by an existing episode, then applies the original argument.
Here every supply of being counts as grounding. In the same file,
`localBearing` restricts the episode's grounds to the subject. It
checks that the other twelve inputs still hold together with
`66697f2b` and that the original direct correspondence fails. The source,
subject, stimulus and episode all exist here. Only the source exists at
the other accessible world. The episode counts as a component of the
subject taken with its activity. These are stipulated assignments. The
[earlier occurrence argument](inquiry-presence.md#does-losing-belief-reasons-cost-the-argument-its-first-witness)
already supplies population on its reading. What happens to the rest of
the argument if we grant that much?

### Which assumption about grounds does the inference need?

| Rule at the selected world | What follows |
| --- | --- |
| The very cause of an actual concretum's being grounds it (`cb1cdea9`, distinct cause throughout). | A path of positive length from that cause (`ba3f021c`, by `8b0977d2`). |
| There is such a path. | The effect has some actual concrete ground (`66697f2b`, last edge, `58242285`). |
| The effect has such a ground. | An actual concrete root present at every accessible world has no distinct CAUSE_2 at esse (`aeeacbf7`, by `e1e06c36`). |

The middle condition `66697f2b` leaves the ground's identity open.
It requires neither actuality of the cause nor distinctness of the
ground from the effect. The final rule suffices. A different maximum
would cause the root's being by `da09703b` and `0436de86`. Ascent to
a maximum at being therefore gives the root itself as unique maximum.
The priority rule excludes a distinct predecessor. Transfer and the
component exclusion still do work in obtaining the full description.

* Result `0832c191` replaces the path in `3072e9df` with `aeeacbf7`,
  keeping the necessary actual root and the other inputs.
* Result `867097e2` replaces direct correspondence in `fc46b7f9` with
  `66697f2b`, keeping the other twelve inputs including the stronger
  causal rule across genera. Here `underDependence` makes `66697f2b`
  and `aeeacbf7` equivalent given contingent grounding and excluded
  middle. Count this as one assumption.

Both conclude `8626f8a5` via the same naming rule `1ec205ed`.
This requires a bearer of the predicate GOD_4. Uniqueness of the
maximum does not establish uniqueness of all bearers of that name.
No evidence for the naming rule or the divine intellect has been added.

In `3e67ec08` only the subject grounds the episode. The source causes
the being of every other item. Subject and stimulus also cause the
episode's being. When the source grounds subject and stimulus, every
effect has a ground, yet the stimulus grounds nothing and cannot reach
the episode. The source itself still reaches it via the subject.
Remove the two source grounds and the necessary root stays uncaused
while the subject has a cause and no ground. This second separation
costs contingent grounding. Neither example satisfies the separate
claim that every such cause has simple priority. Grant that claim and
the priority rule recovers direct correspondence (`directOfPriority`).

**Omitting the protection altogether fails.** In `54f3961f` two
always present roots tie as maxima and each causes the other's being.
The remaining assumptions of both new routes hold. The empty predicate
satisfies the naming rule because uniqueness fails. An asymmetry
requirement on causes would exclude this example. This checks a gap in
the inference and supplies no reason to believe in mutual supply.

I favor the weaker demand when grounding records what locally bears
an actuality. A stimulus can initiate an activity while its subject
sustains it. Requiring a ground for the episode accommodates that
division of work without requiring the initiator to be its bearer or
an ancestor in that order. This consideration reaches the example.
Extending it to all effects of esse requires that the grounding relation
capture some concrete basis for each. The path and direct rules each give this much wherever
they have support. But a necessary root has no such ground by
definition. The example of a locally sustained episode gives no reason
to exclude an external cause at just that point. The tied case shows
why persistence alone cannot settle it. I leave the universal application open.

### Does causing the episode's existence settle who causes the act?

The same index can denote the episode under its existence description
and the subject under its exercise description. Unlike the contributor
test `4609290d` or the history route `1975c7ec`, this proposal asks about
credit across descriptions of one effect. It needs no path of productive
inputs. The index itself imposes no law on CAUSE_2.

* Coverage `ae24fe9a` supplies a token in act at esse distinct from
  bearer and universal cause for each other bearer's actual non-esse
  respect. It includes standing features. Representing one thought
  does not supply these tokens.
* Credit `879803d9` carries a cause's responsibility for the token's
  existence to the bearer's corresponding actuality under the stated
  distinctions. With coverage and excluded middle this yields transfer
  `b26c10a0` by `1a018c5c`. Restrict credit to universal causes and,
  with coverage, excluded middle and `7067553d`, it is **equivalent**
  to transfer (`attribution`). Invoking that restricted rule to justify
  transfer would return us to the starting question.

If the two descriptions pick out the very same particular effect and
causation credits production of that effect irrespective of description,
a change of description gives no reason to withdraw credit. The
strongest alternative distinguishes sustaining an occurrence from
determining what its subject does. A continuing supply can leave the
content of the response variable with the stimulus. That matters if
the second question asks what determines that response. It gives no
counterexample to shared production of one fixed effect. Conversely,
coincidence on one event index cannot settle which question CAUSE_2
answers. Granting the first reading already grants the credit
rule in that case. Its conditional defense adds no independent support
for general credit, especially for standing features.

### What changes the investigator's answer?

`c62ad3cd` applies `f962ea85`. Avoid error and give a correct answer.
Exclude an answer when another does at least as well throughout the
admitted cases on both aims and better somewhere. Both comparisons
vary whether the source grounds the participants. The first credits
the source for the exercise and allows either verdict on the stimulus.
The second also admits credit to the stimulus alone. The episode's
causes at esse stay fixed.

| Question | Source credited | Stimulus alone also admitted |
| --- | --- | --- |
| Is the necessary root protected? | Assent required | Assent required |
| Does every caused effect at issue have a ground? | All answers permitted | |
| Does credit extend for every eligible cause? | All answers permitted | |
| Does transfer hold for universal causes? | Assent required | All answers permitted |
| Must every predicate satisfying the naming rule have a bearer? | Assent required | All answers permitted |

The first assent to root protection follows in the worked application
`selection`. The same proof checks that among these cases **crediting
the source selects exactly the cases where transfer holds**. Thus the
first column assumes the transfer verdict. Its consequence for the
naming rule adds no independent reason to prefer that column.

Blank cells are outside the reported decision theorem. All answers
means assent, denial and suspension each survive. In particular,
with the source alone credited transfer holds despite failure of
general credit. With the stimulus alone credited even the empty
predicate satisfies the naming rule because the source fails to cause
the exercise. The specific predicate “is the source” still has a bearer
by construction. This test concerns sufficiency of the rule. It cannot
establish rational assent to God's existence. The tied maxima lie
outside both sets. No decision test here justifies excluding them.

**Next test.** What individuates the causal target? Test a proposed
criterion for sameness of effect against a change in what determines
the response with sustaining conditions fixed. Require a reason why
the criterion applies to both descriptions without assuming credit or
transfer. The episode index alone cannot do this. Returning to
[maximum causation](maximum-causation.md) to prove `da09703b` would
settle nothing between these cases. Even the stimulus-only assignment
already grants it through the genus rule.
