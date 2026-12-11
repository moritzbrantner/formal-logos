# Which existence facts must figure among the reasons?

Analyst formulation for #2145 and #143. Attribution deferred.
[Lean statements](../../TruthCore/Explanation/ExistenceAncestry.lean),
[proofs](../../TruthCore/Results/Explanation/ExistenceAncestry/Solution.lean)
and [attempt](../../corpus/attempts/2e4745a5-fecf-4853-832e-0d7ba93bf6bb.json).

## The weaker route

[The producer argument](abstract-value-foundation.md) has two different
aims. To identify a producer, it matters whether a reason records what an
individual does. To reach a necessary concrete individual by descent,
what matters is whether the chain includes an earlier existence fact of
the right kind. This can be tested even if no cause has been identified.

The proposed premise `a96fb7a4` says that for each contingent existence
fact there is a path of one or more reasons from an existence fact of a
concrete individual or from a contingent existence fact. Earlier
means upstream in this path at the selected world. The reasons may pass
through facts of any kind. One path suffices. The stipulation alone
allows cycles and leaves the truth of reasons open.

`ofProducers` (`9583c98a`) supplies that path from the joint premises
`b0a92232`, `769f6038`, `9fbbce8d` and `82eeeb3c`. It uses the factivity
clause of the first premise. In particular, if the reason guaranteeing
the outcome is an existence fact, that fact must be contingent.
Otherwise the producer's existence is two steps back. This is a joint
implication. No single premise is being registered as a stronger sense
of the proposed law.

| Conclusion | Requirements besides `a96fb7a4` | Argument |
| --- | --- | --- |
| Necessary concrete existence `b19ffd92` | Existence facts agree with existence at every world `dfee0762`, globally factive reasons well-founded at the selected world `b0a92232`, some contingent existence fact `ef6ba28b` | `e1b7babb` |
| A necessary actual root `d516423a` | Same requirements plus the [path from some actual concrete ground of each supported necessary concretum](producer-root.md) `2aa97789` | `a1c77aeb` |

Both use classical reasoning and select an existence fact minimal among
true ones that are contingent or concern concrete individuals. In the
second case a ground would give a still earlier eligible fact. The same
individual exists at every accessible world. Its lack of actual concrete
grounds is established only at the selected world. The argument for
GOD_4 (`123c8c5d`) can start there with its additional premises intact.
No agency or effective production follows from the interpretation of a
path alone. The concreteness predicate remains supplied. In particular
its calibration to existence in reality still needs a bridge.

## What bare X1 must do

`bareGap` (`445bc3a1`) applies to **any** bare value account `8828e960`
with the same coherence and factive well-founded background. Some
contingent existence fact can have only the existence facts of
nonconcrete individuals existing here and at every accessible world
among its earlier existence facts, if any (`3a46fb5e`). The conclusion
does not specify that the selected individual is concrete. There might be reasons of many
other kinds. Every concrete individual present is contingent, so any
earlier existence fact of a concrete individual would contradict
minimality among contingent existence facts. The premise `dfee0762`
connects the contingency of each individual to that of its existence
fact. The worked application `excludesAncestry` checks the resulting
conflict between the gap and the proposed ancestry requirement on
any coherent profile. Relation `d9aac450` records this alternative.

This constraint comes from the population and contingency clauses.
The ranking and realization law make no contribution to that step.
An account allowing a necessary concrete individual, even one whose
existence is explained by a value principle, escapes this argument.
The result makes the same demand on any account sharing the population
and contingency clauses under the same explanatory assumptions.

## How the principles separate

`checks` (`53586066`) tests the following assignments at world `false`.
In the first two, the concrete individual present at both worlds has
no actual grounds. The other exists only at the selected world. The
support path requirement therefore holds vacuously. There are no
assigned causes of esse.

| Profile | Pattern of reasons | Boundary |
| --- | --- | --- |
| Mediated | The first individual's existence explains a further fact which guarantees and explains the other's existence | The ancestry demand and the guarantee in `769f6038` hold. The exercise premise `9fbbce8d` fails. |
| Direct | The first individual's existence explains the other's existence directly. The further fact is absent. | The ancestry demand holds. The guarantee fails. The exercise premise holds vacuously. |
| Bare X1 | A law explains a contingent realization fact which guarantees and explains the individual's existence | The guarantee and coverage of contingent facts hold. The ancestry demand fails, as does necessary concrete existence. |
| Infinite regress | The existence of individual n + 1 explains the existence of individual n | The ancestry demand and guarantee hold without necessary concrete existence. Well-foundedness fails. |

The first three have factive reasons that are well-founded at the selected
world and provide reasons for every contingent fact there. The bare model
uses the population of `changing isolatedD` from the
[selection comparison](value-selection.md) with the reasons of row 12
in the producer comparison. This identifies the frame in a single
example. The ranking is supplied separately from the law fact, so the
example leaves the interpretation of that fact open. The regress uses
the population of `PSRStrength.causeOnly` and assigns successor reasons
at the selected world. All individuals there are absent at the other
world. It demonstrates that the ancestry premise by itself allows an
infinite regress even with a contingent population and factivity.
The automated omission search could not represent a truth assignment
projected from this arena. The explicit bare model supplies the
omission of `a96fb7a4`.

## Provisional judgment on 2026-12-11

Existence explanations can depend on individual existence without
specifying a sufficient cause. In accounting for the existence of a
particular manuscript, for example, the presence of its scribe may
help explain its production even if the same scribe could have done
something else. This motivates allowing earlier existence facts without
a guarantee on each link. It gives the ancestry requirement a concrete
application where the relevant contributors are independently known.
An observation that two individuals exist together would give no
explanatory order. A reason path records a sequence of explanatory roles
without making explanation transitive or identifying it with grounding.

The most serious challenge to extending this requirement concerns what
makes the first concrete population obtain. Recorded production starts
with individuals already present. At the level of a whole population,
a rule governing which configurations can obtain can distinguish
outcomes by their properties without taking any member as already given.
The row 12 assignment for bare X1 uses that distinction and treats
realization as a contingent fact. Bare X1 alone leaves the representation
of realization open. This row specifies how the explanation could then proceed without an
earlier individual. Its law allows different realizations, leaving open
why this one obtains. The direct rooted profile faces the corresponding
problem because the same individual exists in the absence of the outcome.

I provisionally favor the weaker demand over an insistence on identifying
a producer for every contingent reason in this argument. It retains the
descent while allowing indirect and individually insufficient reasons.
Its unrestricted application and well-foundedness remain open. Local
success in tracing explanations back through individuals does not decide
whether all such paths have to reach a first individual. I would revise
this assessment if an independently supported account showed how a
selection rule explains a particular realization without an earlier
individual, or why that role always requires a concrete bearer. Either
test must apply equally to a primitive personal choice and a primitive
impersonal realization.
