# Can an infinite regress have a foundation?

Analyst argument for #143. Attribution deferred.
[Conditions and models](../../TruthCore/Causality/CompactAncestry.lean) ·
[Proofs](../../TruthCore/Results/Causality/CompactAncestry/Solution.lean) ·
[Records](../../specs/compact-ancestry.toml).

## The argument

Fix the actual world, the concrete beings there and the same existential
grounding relation throughout. A recipient's ancestors include itself and
each actual concrete being that reaches it by finitely many actual concrete
grounding steps. This makes no assertion about temporal order, sufficient
causation, or a direct edge between the endpoints.

Take one topology on the candidates. Assume the actual concrete population
is compact in it (`37553aef`), each recipient's set of ancestors is closed
(`e16b847f`) and grounding among actual concreta has no finite cycle
(`5e002319`). For any recipient, consider successively smaller sets of
ancestors inside its own. Every nonempty nested family of these sets
has a common member. That member's own ancestry lies in every set of the
family, by concatenation of finite paths. Zorn's lemma gives a minimal
set. If its representative had a ground, that ground would have the same
set of ancestors. The representative would then be an ancestor of its
own ground, completing a cycle.

Thus each recipient has a finite path from a root (`247bdc55` to
`a9a13d38`). Neither uniqueness nor the absence of infinite paths follows
from this argument. The empty population satisfies the universal conclusion.
With a concrete inhabitant and a ground for each contingent actual
concretum, `closedOfAccess` (`4f4fab04`) and
[`necessaryActualRootOfClosedRooted`](../../TruthCore/Results/Causality/ClosedGroundingRoots/Solution.lean)
give `d516423a` using excluded middle. This is the necessary actual
root in the [attribute argument](producer-transfer.md).

## Which rival does that exclude?

Given one actual concretum and coverage of all actual occupants by concrete
grounds (`b4f5403f`), the initial root of its path cannot occupy any region
of the supplied frame (`cdc0d29c`). Therefore the claim that every actual
concretum occupies some region fails (`76c39b25` to `c7122d59`). This
requires neither modal necessity nor theological naming. It applies to
NATURALISM_2 with location in the SPATIOTEMPORAL_2 sense.

| Model | What it shows |
| --- | --- |
| Common direct ground of a successor chain (`4ecf9f49`) | The usual one-point compactification makes the population compact. Every ancestor set contains the extra point, hence is closed. An infinite path remains. Adding this point **and its grounding edges** is part of the model. |
| All-located successor chain (`9e91fcee`) | Each member has a ground by the same uniform rule. Closed ancestry holds in the discrete topology and compactness in the indiscrete topology. No topology gives both. The regress preserves coverage and acyclicity. |
| [Located field and mode](../../TruthCore/Results/Causality/GroundedOccupantRegress/Solution.lean) (`fundamentalFieldControl`) | A mode can depend on a located field while the field itself is fundamental. Occupation and acyclicity hold. Coverage fails at the field. |

## Provisional judgment on 2026-12-12

Based on `a136e69dd` and the [worked applications](../../TruthCore/Results/Causality/CompactAncestry/Applications.lean).

Acyclicity has a direct rationale for strict explanatory priority. Returning
to the same dependent would make it prior to itself. For partial contributors
that mutually constrain one another, strict priority needs a separate defense.
The strongest case for the two topological premises would begin with a space
of distinguishing tests on candidates. Excluding a candidate as an ancestor
would require a test that also excludes all sufficiently similar candidates.
Compactness would further require every family of closed constraints jointly
met in each finite part to be jointly met by an **actual concrete** candidate
when restricted to that population.

The successor chain identifies the difficulty. Any finite list of its
members has a common ancestor, yet a natural number cannot be at least
every natural number. A completion may supply an ideal limit. It does
not supply an existing bearer or its paths to the members. I give the
argument conditional weight where the topology and both properties have
independent support. I see no such general support for the actual population.
A derivation of actual realization from the constraints, or a physically
motivated space with verified closed ancestry, would change that judgment.

If we grant finite root access, the field account survives where the pure
regress fails. In `fieldAndMode` the field is itself a root and directly
grounds the sole mode. Both are located. The model even grants compactness,
closed ancestry, contingent dependence and a necessary actual root. The
reading as field and mode is structural. It supplies no physical evidence.
The model separates two claims that a general demand for grounding could
blur. Every contingent occupant has a ground here. The field exists in
both worlds, so grounding every contingent occupant leaves it untouched. A separate derivation of coverage for
fundamental occupants would address this reply. Even then the ranking and
causal premises matter separately. Once the maximal-being assumptions of
`bf55a409` are granted, asymmetry at maximal targets suffices there with
inhabitedness, contingent dependence and excluded middle. Counting compactness
as additional support for that inference would overstate the case.

## If only contingent individuals must occupy a region

[Stipulations](../../TruthCore/Causality/ContingentLocation.lean) ·
[Proofs](../../TruthCore/Results/Causality/ContingentLocation/Solution.lean) ·
[Records](../../specs/contingent-location.toml).

One can reject the demand that **every** actual concretum occupy a
region of the supplied frame but keep the demand for contingent ones
(`6d526736` with `Located F`). A contingent individual here exists at the
selected world and is absent at some accessible world. The restriction
theorem `9d65331c` works for any thesis predicate. In the N2 comparison
use CONCRETE_6 for the same classifier throughout. The models stipulate
that both individuals have esse in re here. Neither occupancy nor
grounding defines that classifier.

Given a path to an unlocated root (`d5770df2`), this restriction suffices
with excluded middle for a necessary actual root (`b8994f9e` to
`d516423a`). The absence of that very root at an accessible world would
make it contingent and therefore located. There is also a shorter inference
when the path came from coverage of all occupants. Coverage and the
restriction already entail contingent grounding (`ec8bc28b` to
`c71c068c`). They cannot provide independent confirmation of that same
condition merely by using a path.

In `switchTest` (`0064b5fb`), an unlocated root grounds the sole
occupant. Only one of the two exists at the other world. If the root
remains, the occupant is contingent and the restriction holds even though
N2 fails. If the occupant remains, the root is contingent. The path and
coverage still hold while the restriction and the necessary-root conclusion
both fail. This switches the alternative population without an empty world.

My assessment on 2026-12-12 is that a reason to require location of all
contingent individuals would have to explain why an unlocated concrete
individual present here cannot be absent at an accessible world. With
excluded middle that is already the content of the restriction, by
contraposition. Using full occupant N2 to supply it would contradict
the path premise by `76c39b25`. The viable route takes the restriction
directly or supports it on separate grounds. Examples of
contingent occupants do not test it at the very individuals in question.
The restricted claim allows a necessary unlocated individual, so it leaves
room for the conclusion. It is an open assumption. A reason connecting
possible absence to occupation that also applies to a proposed fundamental
supplier would merit reassessment.
