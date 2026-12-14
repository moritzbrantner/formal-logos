# What would have to replace the actual root?

Analyst argument for `d516423a` toward `da3facd6`, attribution deferred.
[Definitions](../../TruthCore/Causality/RootReplacement.lean) ·
[Proofs](../../TruthCore/Results/Causality/RootReplacement/Solution.lean) ·
[Applications](../../TruthCore/Results/Causality/RootReplacement/Applications.lean) ·
[Records](../../specs/root-replacement.toml) · Attempt `6f76ba3d`.

## Subtraction without counting actual beings

Take the actual concrete individuals as a population. Keep numerical
identity fixed. A newcomer is a concrete individual present at the
alternative world and absent here. Grounds are still the profile's
world-relative concrete grounds of existence. A root has none at
that world.

Assume one and only one actual root (`7ab0ddcb`). If it can be
absent, subtraction at the base (`022a9a8e`) allows it to be absent
with no newcomer. Every accessible population with no newcomer must
have a root (`a2f4b6f0`), and each such local root must already be
a root here (`bba0b10d`). That leaves only the very individual
removed. With excluded middle (`ee4ab504`), `68b83e12` gives the
necessary existence of the actual root. It need not retain its
role in worlds containing newcomers.

This uses the original `SubtractionArgument.SubtractableAt` once.
The earlier subtraction argument works toward possible emptiness by
successive removals. Here neither a finite population nor repeated
accessibility is required. `fromLocal` obtains the conditions from
reflexivity at the base, local uniqueness with existence (`26d6b671`),
stability (`3325b2bb`) and subtraction throughout (`230240d4`).
`add685e2` projects just the supply needed. The converse fails even
with an inhabited base (`a2d34789`). Reflection in the proof applies
only from an accessible population with no newcomer back to here.

## Can each proposed replacement be avoided?

Suppose we can realize the absence of an actual individual while
excluding any **given finite set** of concrete candidates absent here
(`c456e691`). The alternatives may differ between lists. Full
subtraction implies this immediately (`ff98100c`). For the reverse
direction, supply a topology on worlds and assume the following.

* For each actual concrete individual the accessible worlds lacking
  it form a compact set (`f3ad3a92`).
* For each concrete candidate absent here, the worlds with that
  candidate form an open set (`676be138`).

If some new individual always arrives, those open sets cover the
worlds of absence. A finite subcover contradicts the finite exclusion
premise. Result `bee6a6e8` gives full subtraction. Conversely, under
actual uniqueness, supply and reflection, any loss of the actual
root requires some newcomer. With the two topological premises this
forces a finite disjunction of new individuals (`7d139bae`). Each
world losing the root contains at least one member of that list.
In `disjunction` each alternative brings in 1 or 2, yet each can be absent.
No member need be identified as the new root by this argument.

`a2d34789` and `omissions` separate the assumptions.

| Interpretation | Why the inference stops |
| --- | --- |
| World n contains just n, over the natural numbers | Each finite list can be avoided by going higher. Every alternative to world zero has a newcomer. With all sets open, compactness fails. With only the empty and universal sets open, openness of arrival fails. |
| Two worlds with different sole inhabitants | The only possible replacement cannot be excluded. Both topological conditions hold. |
| A dependent survives alone | It is now a root. Reflection fails. |
| Two independent roots here, each able to exist alone | There is no unique actual root. |
| An accessible empty world | There is no local root there. |

The spare-population model instead has a fixed root and up to one
other individual. An actual dependent can disappear with no newcomer,
or another individual can appear. The premises hold together.
These models test the selected profile. Their existence gives no
empirical or metaphysical reason to accept one population policy.

## Connection and assessment

`inputs` uses reflexivity to get a root here by supply. The existing
[actual source argument](source-grades.md) then uses the bridges from
existence to act and from esse causation to grounding, composition,
connectivity and local joining. Direct common coverage gives uniqueness.
Subtraction yields necessity. Under that same coverage `c464fee9`
converts necessity to the two [retention](retained-ground.md) inputs.
This last conversion provides no additional evidence for necessity.

`Example.application` applies
[the self-knowledge and inclination proof](self-question.md#from-grounding-to-the-same-bearer)
in two mutually accessible worlds. All natural numbers exist here.
Zero alone remains there. In particular 1 can be absent, as `modal`
checks. The assignment admits no outsiders and grants the cognitive
and preference conditions as before. The same source receives the
name and the nine attributes. The existential conclusion about the
name depends on the naming rule. The attribute steps remain separate.

Subtraction is plausible for changes that remove optional additions
from an independently sufficient basis. In that case the basis itself
explains why removing the addition requires no replacement. Applying
the same argument to the basis would assume precisely what needs
defense. An inhabited world that must have some source could permit
many different sources under mutually exclusive constitutions. Its
requirement that the role be filled can defeat joint removal without
requiring any particular new occupant. This gives the rival a reason
to resist subtraction, conditional on its own account of habitation.
It still owes a reason why no common source is required.

My provisional judgment favors the conditional exclusion of a missing
root with no newcomer given supply and reflection. The extension to
necessity has less support. Dependence on a particular origin can
warrant reflection if that origin is also an existential ground.
Dependence on a replaceable service lacks this feature. For compactness,
one positive case is a possibility space specified by constraints
closed under limits of jointly realizable finite descriptions. The
infinite exchange model explains the risk. Requiring some occupant
can be lost at the limit of finite exclusions. I would revisit the
judgment given independent grounds that admissible descriptions remain
realizable at that limit with habitation preserved, or evidence that
a finite list of alternatives is forced and each can be jointly
excluded. Mere failure to identify an indispensable replacement would
leave this test open.
