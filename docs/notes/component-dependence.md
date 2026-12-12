# Can the source of a whole be one of its parts?

**The other inputs of this existence argument leave it open.** In
a model of two atoms and their sum, the first source supplies the sum
and helps constitute it. Every proper part can also ground the sum.
The result concerns the argument for GOD_4 in
[3367bf93](../../corpus/arguments/3367bf93-3e4c-43c0-b31b-06375e7c4685.json).
Whether anything in reality has this structure remains open.

## Where the case turns

The earlier proof uses simple priority to show that the actual root is
first. It then applies the ban on a first component (`09c6d5f0`) to that
one root. [Review #2454](../reviews/pr-2454.md) records the same use
on a necessary-root route. Keep that proof. Here we use its
existence-only counterpart to isolate composition.

[The new route](../../specs/component-dependence.toml) keeps the ten
other inputs of 3367bf93, including the full naming rule `1ec205ed`.
It replaces `86efed1a` and `09c6d5f0` with `cb140912`. Each component
actual in being has a distinct cause of its being. The
[Lean proofs](../../TruthCore/Results/Causality/ComponentDependence/Solution.lean)
give two different reasons to care about this change.

* `godExists` (5cfae543, result 634809ef) uses the existing root and
  maximum proofs. A distinct cause of the root would ground it. So it
  cannot enter any composition. Transfer and full naming yield
  `8626f8a5` for the same witness. This step uses no ordering of bearers
  and draws no conclusion about modal necessity.
* `exactScope` (companion to 389d581f) also runs the critical step
  backwards. Suppose the source is actual in being, has no distinct
  cause of its being and supplies the being of all other actual bearers.
  If it enters no composition, every actual component differs from it,
  so the source supplies that component. **On this background the new
  premise and the desired exclusion are equivalent.**
  Redeclaring one as evidence for the other would go in a circle.

There is a separate argument worth testing. In `componentsAtBeing`
(5cf40395, result 389d581f), the component is either in potency in
some respect or has esse by participation (`86f10ec3`). In the first
case actuality in being plus potency implies composition (`3d99779b`),
and each composite has a distinct cause (`ca07cae9`). In the second,
`732302a1` supplies the cause directly. All four remain conditional.
Following [review #1614](../reviews/pr-1614.md), we use the CAUSE_2
reading throughout. The draft used `2b25a78c`, whose formula has the
same shape but leaves the causal mode unspecified. There is no
inference between the readings here. This route bypasses the act and
efficient priority steps of `7998634a` and `719915d2`.

## A joint test of the rival

The strongest challenge starts with an ordinary distinction. The
existence of a sum can require its constituents even if a constituent
would exist without that sum. Giving an account of why the parts form
a whole therefore leaves a separate question about what gives the
parts their being. Even the [same uniter](modal-spine.md#composition-to-esse-audit-addendum-2026-11-22-unreviewed)
for unity and existence of the whole only addresses the first question.

`cover` (companion to 0f00c08d) needs just one upper bound of the
actual uncaused source and one distinct individual. Assume every
strict part counts as a component. If the bound differs from the
source, the source enters composition and falsifies `cb140912`. If
the bound is the source, it has a proper part. Taking every such
whole as composite now falsifies `ca07cae9`. If the source is first,
priority of its components fails too. These conclusions concern the
specified order and domain. A material totality alone provides no
bound for a source outside its domain.

[The models](../../TruthCore/Causality/ComponentDependence.lean) reuse
`UniversalFusionBoundary` (`4a9f89a7`). There are two atoms and their
sum. Every nonempty family has a fusion. All three are concrete and
actual in both respects. The selected source outranks and supplies
both others in each respect. `comparison` (143723f8, result 0f00c08d)
uses empty simple priority. The final row uses `repair` with part
priority. Its negative answer about causes of components is from the
first row of `comparison`, with exactly the same grades and parts.
Throughout the table, a distinct cause need only differ numerically
from the effect.

| Source and component reading | Distinct cause for every proper whole | Distinct cause for each actual component | Interpretation of the name GOD_4 |
| --- | --- | --- | --- |
| Atom, all strict parts | Yes | No | Empty |
| Sum, all strict parts | No | Yes | The sum |
| Atom, no composition edges | Yes | Vacuous | The atom |
| Atom, all strict parts with part priority | Yes | No | Empty |

In the sum row every bearer is first because priority is empty.
An atom violates the ban on first components. The source is the sum
and enters no composition. No priority that entails actual grounding of distinct effects can put
the parts before this ungrounded sum. The aggregate row only tests
withholding the bridge. It gives no account of an intrinsically
unified substance. The model varies the extension of the name
predicate as shown. The rule only requires naming a bearer satisfying
the whole description. When the atom enters composition the unique
maximum misses that condition. The empty extension then witnesses
failure of entailment. Nothing forces an empty extension.

`repair` (d5e3d3f9, result df97b5c9) strengthens the atom case.
Both supply and strict parthood count as grounds and as simple
priority. The second atom also grounds the sum. The source remains
first and a component (`edf50854`). All the other inputs of 3367bf93
hold together and `GodExists` fails. With participation assigned to
both other bodies and potency empty, the mixed premise holds
vacuously and both causal rules hold. Only `86f10ec3` fails among
the four inputs of 5cf40395. This tests the same rival as
`SpineRivalsAttributes.Control.firstBeingComponent` in the presence
of the maximum, transfer, naming and grounding rules. It entails no
attribution to a historical worldview.

## Investigator's decision

Prefer the account that preserves supported commitments together when
its competitor contradicts them. For someone who includes the source
and another individual in a common sum, counts its strict parts as
components and requires a distinct cause for every whole with proper
parts, **prefer the source as a component** over identifying it with
that sum. The latter conflicts with the distinct-cause rule. The
former gives a working interpretation even with priority of parts.
Its price is the first-component ban and, with the other three causal
and composition premises retained, the proposed exhaustive split.
The preference depends on numerical distinctness. If the cause
must lie outside the whole as a nonpart, every row fails that
requirement. The [Boundary certificate](../../TruthCore/Results/Mereology/UniversalFusionBoundary/Solution.lean)
rules out any such cause of the greatest whole within this domain.
That stronger rule challenges the shared domain or the application
of the rule to the sum itself.

For the wider case, withhold the inference from being the source of
all others to entering no composition. The best positive case for
the split concerns a constituent whose own actuality is received or
which can itself change as it takes up a role. A fusion requires
coverage and overlap. Neither asks for a capacity in the member or a
giver of its esse. The last row shows exactly how this difference
matters. The existing sense of component (`98ac7aa1`) includes
quantitative parts as well as matter and form. Exempting every sum by
fiat would evade that scope. Conversely the fusion example alone
cannot settle which sums are real quantitative wholes. The application
to such wholes remains unfinished. This test weakens the case for
using the split unconditionally. It leaves separate arguments for a
source and the conditional GOD_4 derivations intact.

**Reopen at a different test.** Look for a criterion for real
quantitative unity, applicable equally to ordinary wholes and a
proposed sum containing the source. Test whether a part can retain
all its intrinsic acts while the whole changes through the other
parts alone. A loss of the whole's operation by itself need show no
potency in this part. Evidence of a capacity in each such constituent
or of a distinct giver of its being would support the split. Do not
repeat the equivalence or count the priority variants as new evidence.

## Replay before another assignment

In the first lookup after recording this result (draft `edf24d04a`),
`truth synthesis` on `09c6d5f0` led with a passive receptivity test
from a different comparison. For `86f10ec3` it led with work on
nature in another argument. Those questions retain their own scopes.
For this use, start with the actual parent and the more specific
premise.

```sh
truth context 3367bf93-3e4c-43c0-b31b-06375e7c4685
truth synthesis cb140912-a6dc-4e7a-a21c-be1d5a6e5804
```

Try the proposed finding in the last row of the table before
commissioning a proof. A successful proof that parts ground their
sum would leave this rival intact. If a new test concerns a real
quantitative whole, name what is added to the fusion model and why
it applies to the disputed case. Then check whether the result
changes the verdict at the parent.
