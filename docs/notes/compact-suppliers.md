# Does one actual supplier survive every alternative?

Analyst formulation for #143 at `d516423a`, attribution deferred.
[Conditions](../../TruthCore/Causality/CompactSuppliers.lean) ·
[Proofs](../../TruthCore/Results/Causality/CompactSuppliers/Solution.lean) ·
[Records](../../specs/compact-suppliers.toml) ·
[Attempt](../../corpus/attempts/9c6d1ff9-2307-4379-b02c-8733d790b966.json).

The [earlier argument](retained-ground.md) `a5b6f609` identifies the same
survivor by uniqueness of the actual root. Here there may be many roots.
The new question is whether a particular dependent's actual suppliers
can take turns existing while that dependent exists throughout.

## A compact set of individuals

Keep the candidates, their identities and the concrete classifier fixed.
Use world-relative existence (`f1457903`). A ground is a direct edge of
the supplied existential grounding relation at the base world, with the
supplier concrete and present there (`a1b2e330`). In these applications
the recipient too is actual and concrete. Survival requires existence
elsewhere. It leaves the role elsewhere open. The classifier remains a
parameter. `ConcretePresence` uses that classifier together with
existence at the given world (the `ConcreteAt` criterion `ba85645e` with
a fixed classifier). Applying the adopted esse in re criterion would require the
calibration discussed in [review #2450](../reviews/pr-2450.md).

Give the candidates a topology. Assume there is an accessible world
(`390ac3ab`), every two accessible concrete populations contain a common
accessible population (`09e9333a`), and each accessible concrete population
is closed (`9cb198a1`). Then every compact set meeting each population has
one concrete member in all of them (`ef46e1a4`). This is the classical
bridge `d2c61b91` between NECESSARY_17 and NECESSARY_2. The former boxes
a claim of occupancy. The latter fixes an individual. Actual presence
is a separate condition. No reflexivity is assumed.

| Set of candidates | Why it meets every population | Result |
| --- | --- | --- |
| The actual concrete population, compact by `37553aef` | Overlap `0c641ea9` | A necessary actual concrete individual (`4f407f13` to `b19ffd92`) |
| The actual concrete grounds of a necessary actual concrete individual with such a ground, compact by `c137c07b` | Retention `2c8359f1`, applied to that individual | At least one of its actual concrete grounds is necessary (`e874f6d2` to `fd70e443`) |

The topology is on bearers. [Compact ancestry](compact-ancestry.md) uses
the same population premise but closes sets of ancestors that include
the recipient. Here compactness of the direct suppliers is a further
input. [Root replacement](root-replacement.md) instead puts a topology
on worlds. No inference between these compactness premises is assumed.

## From some necessary supplier to an actual root

Use `ActualNecessaryWellFounded` on the concrete subtype (`4eac680c`).
It restricts actual grounding to necessary endpoints and suppliers
present here. The selected recipient of an edge need not be present
here. Every recipient used in the descent is. Full well-foundedness
`82cfaf26` suffices by `671f72c7`, via `presentSupportWF`.

Result `ab94af43` takes `b19ffd92`, `fd70e443`, `4eac680c` and excluded
middle `ee4ab504`. Apply `actual_source_not_not` to the relation retaining
only necessary suppliers. Any concrete ground here of the resulting
necessary actual individual would yield a necessary one, contradicting
the result on that relation. The conclusion excludes actual concrete
grounds of this witness. Other worlds and nonconcrete explanations
are outside its scope.

[The worked application](../../TruthCore/Results/Causality/CompactSuppliers/Applications.lean)
`named` uses one topology for both steps, then supplies `d516423a` to
`ProducerRoot.godExists` (`bf674f5f`). It retains the premises on priority,
universal causation, existence and act, the move from causation to
grounding, grades, actuality at esse, transfer of perfections, component
exclusion and the naming rule. Their exact IDs are the additional
premises of [argument `123c8c5d`](../../corpus/arguments/123c8c5d-85e3-44b0-a1be-f4e0dddf3dea.json).

[`Joint.application`](../../TruthCore/Results/Causality/CompactSuppliers/Joint.lean)
satisfies every premise of `named` together and applies it to derive
`GodExists`. All four roles count as concrete and exist at the base.
Only the source and recipient exist at the other world. Both worlds
are accessible. The finite inventory has the discrete topology. Grounding
takes the concurrent table's esse edges between present individuals.
The source grounds everyone else here, securing overlap and retention.
The necessary recipient also has the contingent supporter as a ground,
so `84751fc2` fails even with the additional premises.

The base uses the old grades, causes by respect and component assignment,
with every role in act in both respects. Generic causes are empty and
unused. By [`namingScope`](../../TruthCore/Results/Explanation/ProducerTransfer/Applications.lean)
the naming rule here requires exactly that the predicate include the
source. The example assigns it to the source alone. This checks joint
satisfaction. It supplies no independent warrant for the assignment or
the other premises. The type of `named` promises existence alone.
The following infinite models test the route to an actual root alone.

## Changing the recipient

In `e2ff6c87`, worlds are natural numbers with universal access and
base zero. All candidates count as concrete by stipulation. At world
n the population contains the naturals from n onwards, one extra point
and the designated recipient. The extra point and recipient may be
identical. Everyone else present grounds the recipient. There are no
other grounding edges. The generic cause field is empty and unused.
A larger index realizes joint loss. Every positive index is a root and
a supplier here, and is absent somewhere.

| Recipient | What happens to the set of actual grounds | Outcome |
| --- | --- | --- |
| Extra point | Every natural supplies it here. The only candidate present throughout is the recipient itself. | No necessary supplier or necessary actual root. No topology simultaneously gives closed populations and compact supplier sets as required. |
| Zero | The extra point supplies zero, alongside the positive indices. | With the same one-point compactification the supplier set is compact and the extra point is a necessary actual root. |

Changing the recipient also keeps zero present in the second model.
In both, every population is closed in the one-point compactification
of the discrete naturals. The actual population is compact and actual
grounding is well-founded. Retention holds even with actual supply
to the recipient in every alternative. In the first model the limit
belongs to the population but has the wrong role to be a supplier.
The additional [`indiscrete` test](../../TruthCore/Results/Causality/CompactSuppliers/Applications.lean)
keeps the first interpretation fixed and takes only the empty and full
sets as open. Both compactness conditions now hold. Closed presence
fails and there is still no necessary actual root.

Requiring **every** actual concrete supporter of every necessary concrete
individual to be necessary (`84751fc2`) implies `fd70e443` by `f9285315`.
In the second model `4f082617` separates them. Index one supplies zero
and can disappear. The result allowing contingent contributors still
requires a necessary supplier when the recipient is actual and necessary.

## Provisional judgment on 2026-12-12

I give the compactness argument conditional weight where the same tests
of candidates explain both premises. A test excluding a candidate at a
world would have to exclude a neighbourhood of it there. For compactness
of the actual suppliers, every open cover of them would have to admit a
finite subcover. An independently known finite inventory would suffice.
With an unrestricted inventory the positive reason to expect compactness
would be that the actual suppliers realize the limits of admissible
variation within a compact population. Mere similarity of contributions
does little to establish that conclusion. Being a distinct supplier can
itself be lost at a limit, as the first model shows.

The strongest alternative keeps the dependent fixed by its role and lets
different individuals fill that role. A service can continue while its
providers change because a specification of the service can leave the
provider unspecified. This justifies distinguishing a requirement on
supply from one on identity. Extending that example to the existential
grounds of one and the same individual needs a reason why its identity
survives such changes. A particular origin essential to that individual
would favor retention if it is an actual existential ground. Neither
ordinary case determines what is possible for all concrete bearers.

The two models grant overlap, joint loss and retention equally. They give
no preference between the two assignments in reality. In particular
the extra point is stipulated in both. I would revise this judgment
given independent criteria for being an actual direct supplier under
which exclusion of a candidate from supplying the recipient persists
in an open neighbourhood. With compactness of the population this would
secure compact supplier sets, as
[`ofClosedSupplies`](../../TruthCore/Results/Causality/CompactSuppliers/Applications.lean)
shows. The extension of overlap and joint loss
to unrestricted possibility and well-foundedness among necessary
suppliers would remain open. A topological argument presupposing a
persistent root to justify those constraints would give no fresh reason
for accepting it.
