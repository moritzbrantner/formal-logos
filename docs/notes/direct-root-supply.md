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
