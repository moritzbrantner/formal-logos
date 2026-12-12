# Can two candidates for the root exist together?

Analyst comparison for #143. Attribution deferred.
[Definitions](../../TruthCore/Causality/RootCoexistence.lean) ·
[Proofs](../../TruthCore/Results/Causality/RootCoexistence/Solution.lean) ·
[Applications](../../TruthCore/Results/Causality/RootCoexistence/Applications.lean) ·
[Attempt](../../corpus/attempts/478fc165-ff5d-4685-945c-285683c2a8e6.json).

## A conditional argument for one necessary individual

Suppose an actual root exists (`dc397705`). It is concrete, exists here
and has no concrete existential ground present here. The restriction
to the selected relation matters. There is no inference to the absence
of abstract reasons. We compare numerically identical individuals
across the worlds accessible from here.

| Premise | What it requires |
| --- | --- |
| Local existence and uniqueness `26d6b671` | Each accessible world has exactly one such root of its own. |
| Stability `3325b2bb` | A root here or at an accessible world remains a root at each accessible world where it exists. |
| Possible coexistence `78da0e12` | Each root here can exist with each accessible world's root at some accessible world. The meeting world may vary. |

Take any accessible world. Its root and ours can meet. Both remain
roots at that meeting, so uniqueness there identifies them. Thus our
root exists at the world we chose. Result `9cef874e` proves
`d516423a` constructively. Even reflexivity of accessibility is unnecessary
when existence here is supplied separately. No assumption about a ground
of each contingent individual enters this proof.

There is an exact limit. Given uniqueness and existence both here and
locally, stability and coexistence together are equivalent to one and
the same individual being a root throughout. Given stability, coexistence
alone is equivalent to necessary existence of the actual root (`5106ed8f`).
Invoking a necessary source to warrant coexistence would beg the question.

## What might warrant stability?

In `byIdentity` the local argument uses a population and the exclusion
of universal dependence within the whole local roster, with excluded
middle. Existence implies act in esse. A bearer in act at esse with distinct represented
essence and esse has another actual cause of its esse, and such a cause
of a present concretum grounds it. So a root has identical values. At most one
bearer in act has this identity (`a576300f`). This uses the
[existing uniqueness proof](../../TruthCore/Results/Aquinas/DeEnte/RootInterface/Solution.lean)
separately at each world.

Now suppose the equality of those values passes to the same individual
wherever it is present in the accessible range. The individual then
equals that world's root. This gives stability without requiring the same
population, grade assignments or causal edges across the range. If having
existence as one's very nature is constitutive of one's identity, this
transfer has a rationale. If the assigned values just record whether a
bearer happens to receive existence under current conditions, that rationale
fails. Counting a contingent lack of a supplier as a feature of the
individual's nature would already settle the disputed step. The local
uniqueness premise likewise needs an account of why two bearers could
not differ primitively while each has the internal equality.

`Example.application` applies this argument and the
[classical attribute and naming rules](root-description.md) to one
interpretation with the four causal roles and a contingent recipient.
At the other world the recipient is absent. Only the source has matching
values. All other roles count as composite. These assignments differ from
the earlier [retention example](retained-ground.md). The same profile
at the actual world is used throughout the new application. In particular
the [exercise tests](joint-suppliers.md) give joining for its unchanged
causal graph. Exclusion, composition and connectivity then give the
[universal cause rule](maximum-causation.md). The standing exercise
example proves intersection for rows on a graph already known to
satisfy joining. This reapplication checks compatibility of the
assignments and gives no independent reason to accept joining. The attribute
field is assigned the nine predicates, potency is empty and the God
predicate selects the source. Everyone is present together here. This
checks joint satisfiability and supplies no independent evidence for
those interpretations.

## What the rivals retain

Result `2841d32b` checks each omission. In one two-world model a
dependent alone is ungrounded. When another individual is present,
that individual grounds it. Looking from the larger population,
coexistence and local uniqueness hold but the root can be absent.
Looking from the smaller population, the root exists throughout but
loses its status. The other tests cover disjoint populations, plurality,
an empty base with a populated successor, and an infinite chain whose
members remain after their common ground is gone. In the chain the
populated successor has no root to compare. The automated finite search
returned terms rejected by Lean. The checked controls are direct proofs.

The disjoint rival generalizes. `disjoint` takes any locally unique root
and [copies its grounding structure](../../TruthCore/Causality/BruteFoundationDoubling.lean)
into two worlds. The copy tag belongs to each individual. Stability
survives because each individual occurs in only one world. In
`disjointIdentity` even the local assumptions used to derive stability
survive. The copied principles preserve all within-copy equalities, and
equality of essence and esse passes unconditionally for each candidate.
The two roots still lack a meeting world. This is a result about what
local structural information can determine. It assumes the freedom to
assign distinct identities to the copies, which is exactly what a theory
of individuation might contest.

I give the coexistence premise some support for candidates whose
existence conditions can be jointly satisfied. Independence from local
concrete grounds gives a reason to consider combining them, since no
incoming concrete supplier must be retained for either. But freedom
from incoming edges says nothing about whether their natures or global
conditions permit the combination. The copying result isolates this
limitation even for the local identity argument. My assessment would
change with an independent criterion identifying bearers across worlds,
or a reason that two independently specified natures impose compatible
conditions on a single world. This is a different question from
[retaining a supplier](retained-ground.md) of each surviving dependent.
