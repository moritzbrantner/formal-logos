# Does an ascent without end exclude a maximum?

Analyst argument for #143 on 2026-12-12, building on `7497416f3`.
[Premises and controls](../../TruthCore/Causality/CompactGrades.lean) ·
[Proofs](../../TruthCore/Results/Causality/CompactGrades/Solution.lean) ·
[Application](../../TruthCore/Results/Causality/CompactGrades/Applications.lean) ·
[Records](../../specs/compact-grades.toml) ·
[Attempt](../../corpus/attempts/869993d1-43ae-44eb-a95f-d576e4ea4e1a.json).

## The argument at esse

The [earlier proof](../../corpus/arguments/grades-at-being-from-no-infinite-ascent.json)
uses well-founded ascent `7dfa068a`. In `5a24d3ea` we retain `c11369aa`
and obtain the same `e4e6b0cd` by another route. The target is conditional
on some comparison at esse. Its conclusion requires a bearer with no
one strictly higher. This allows ties and incomparability. It implies
neither uniqueness nor comparability with every other individual.

Use one dictionary of actuality and one comparison throughout. Call an
individual a bearer when it has esse in this dictionary. The topology
specifies which sets of candidates count as open. For instance, if one
compares by a continuous real measure, being strictly below a fixed
value persists throughout some neighbourhood of any point below it.
The argument uses only this openness condition on the comparisons. It
requires no scale, transitivity or completeness of the order.

| Premise | What it requires |
| --- | --- |
| `4390e7fd` | Every open cover of the bearers contains a finite cover of them. |
| `baa75abd` | For each individual y, the set of all candidates strictly below y at esse is open in this same topology. |
| `3c98ad98` | No nonempty finite chain of these comparisons returns to its starting point. |
| `c11369aa` | In any respect, whoever exceeds another in that respect has it. Only the instance at esse is used. |

A comparison supplies a bearer by the last premise. Suppose every bearer
can be exceeded. The sets below candidates cover all bearers. Keep a
finite subcover. Its indices that are themselves bearers form a nonempty
finite set, since an index covering a bearer exceeds it. Each member of
that finite set must be exceeded by another member. Acyclicity rules this
out. Lean applies well-foundedness of the transitive closure on this
finite set. It uses classical logic in obtaining the maximum.

## Rival tests

`3d6d41cf` uses the existing `limitGrade` order on the natural numbers
with one point above them. In the one-point compactification, every set
strictly below a candidate is open because it omits that point and the
natural numbers are discrete. Every ordinary number still has a successor.
The added point is a bearer by stipulation. Causation is empty, so even
this top does not cause the other bearers. In particular this reasoning
cannot establish the [causal rule](producer-transfer.md) `da09703b`.

`ea97afe9` checks each omission, retaining the other three premises.

| Omitted premise | Failure of maximality |
| --- | --- |
| Compactness | All natural numbers bear esse. With every set open, the strict lower sets cover them but no finite selection does. |
| Openness | The same chain is compact with only the empty and full sets open. The set below 1 contains 0 and omits 1. |
| Acyclicity | In the discrete pair each exceeds the other. |
| Possession by the higher individual | Only the lower of two candidates bears esse. Its superior cannot witness the conclusion. |

## Application to one witness

`classicalSource` replaces local descent with
[determination at one contingent fact](contribution-descent.md)
`e3912d37`, retaining coherence, ancestry, a contingent existence fact
and the support path rule. It supplies the grades step above, then
reuses [the description proof](root-description.md) through
`RootDescription.ofRoot` and `identify` for `da3facd6`. The latter
stages retain excluded middle and all the causal, priority, composition,
perfection, cognitive, infinity, eternity and interpretation premises
listed in the application. The same source has the eight attributes,
is the sole actual root here, exists in every accessible world and
uniquely bears the classical name. No other-world roothood is claimed.

The model `application` supplies these hypotheses together with a
contingent recipient. It uses the discrete topology on four roles and
the existing strict ranks. It obtains determination via local descent.
This checks consistency. The case allowing endless ascent and the case
allowing endless branches of reasons are separate tests. The application
uses only the world-independent fields of the grades frame. Its unused
history supplies no link to the grounding profile.

## Provisional judgment

Acyclicity has a direct rationale for one strict comparative. A cycle
would count a return to the same candidate as a sequence of strict
improvements in the very same respect. A comparison that switches the
respect or the standard along the path would lose this rationale.
Possession by the higher individual is plausible where the comparison
is between positive actualities. A scale measuring only proximity to an
unattained ideal would need an argument that the higher score entails
possession of the relevant perfection.

Compactness would be motivated if finitely many independently
justified grades exhaust the bearers and the relevant open sets never
split a grade. Then one set covering each grade suffices. For
infinitely many grades we still need grounds for a finite subcover,
even when we know that the grades are bounded. Simply postulating an ideal limit supplies no bearer.
The ordinary numbers in the first control increase without end. Even
relabeling them by strictly increasing scores below a fixed bound would
preserve every comparison and leave no maximal member. A proponent of
unbounded ascent can therefore retain acyclicity, possession and open
comparisons. The impersonal case with a top can instead reject universal
causation. I see a conditional route to maximality here and no present
basis for preferring it to the rival on the comparisons alone. Reopen
with evidence about which grades are instantiated and what makes strict
comparisons stable around their lower members.
