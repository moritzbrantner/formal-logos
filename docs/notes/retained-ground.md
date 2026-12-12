# Does an actual root have to exist at every accessible world?

Analyst formulation, attribution deferred. Target `d516423a` on the route
to `da3facd6`. [Definitions](../../TruthCore/Causality/RetainedGround.lean)
and [proofs](../../TruthCore/Results/Causality/RetainedGround/Solution.lean)
use the same candidates at every world. A retained individual is numerically
the same one. All grounding tests concern concrete existential grounds
**here**. A retained ground need only exist there.

## From overlap to a single witness

Suppose there is a unique actual root (`7ab0ddcb`). Each accessible
world retains some actual concrete individual (`0c641ea9`). If actual
grounding is well-founded (`82cfaf26`), this gives a retained individual
from which descent is possible (`25dc7fac`, result `13e6ce94`).
It suffices to have such a starting point for each world. Forgetting
descent gives overlap (`3137c415`). The infinite chain below separates
the two. Deriving one from the other using well-foundedness and then
projecting back adds no warrant.

Now assume that whenever an actual concrete dependent survives, so
does at least one of its actual concrete grounds (`2c8359f1`). Descend
among the survivors to one without a surviving predecessor. It cannot
have an actual concrete ground. Uniqueness identifies the same root
for every world (`a5b6f609`). This proves necessary existence of an
actual root. Its continued exercise of the same role is a further question.

In `f7951d0f` a recipient persists while each of its two immediate
grounds can be absent. The two intermediaries themselves have the same
source. The law allows this turnover. In `4174d592` a completely replaced
population defeats overlap despite worldwise habitation, alternating
independent roots defeat uniqueness, and a surviving dependent alone
defeats retention. A fourth model retains every member of an infinite
chain while losing the common direct ground. Every survivor retains
another ground, but there is nowhere to begin well-founded descent among
them. These are formal separations, with no claim that any describes reality.

## Assessment

Overlap is plausible for variations of this population that preserve
some subjects by construction. Under that restriction, necessity means
survival of just those variations. Extending the conclusion to unrestricted
possibility needs grounds for excluding complete replacement. Worldwise
habitation (`7570cdf8` in the concrete instance) leaves the witnesses free
to vary. Result `2ce46b30` supplies overlap if existence everywhere implies
act in a single fixed assignment (`844b8d0b`) and that act implies existence
here (`546975ef`). Result `c464fee9` exposes the cost. These conditions
exclude every concrete newcomer. Reversing the directions would preserve
everyone actual. In [actTest](../../TruthCore/Results/Causality/RetainedGround/Applications.lean)
the original directions hold and the recipient is absent at the other
world. The local existence-to-act rule alone licenses neither move.

The best reason to expect retention is that the identity of a particular
dependent can involve its origin. Even then, the origin must be among
its actual existential grounds, and the relevant existence predicate
must cover that origin. A supplier needed for present operation can be
replaced while the subject persists. The requirement for a supply fixes
a role, leaving its occupants open. That is a reason to resist inferring
retention from generic dependence. It leaves open whether the grounds
of existence themselves are substitutable.

I give the descent argument weight for separating these questions. With
direct common coverage (`a6b46d2e`), the start and retention conditions
together are equivalent to the conclusion (`c464fee9`). The root itself
supplies both in the reverse direction. Counting that defense of the
conditions as new evidence would be circular. An identity criterion
independently tying each survivor to some actual ground, or evidence that
one and the same recipient can lose all such grounds, would change my
assessment. The [route through reasons](compact-grades.md) remains
available under different assumptions.

## Joint application

[The worked proofs](../../TruthCore/Results/Causality/RetainedGround/Applications.lean)
separate two scopes. In `extensionTest` every positive index and the
limit are present here. Another world adds index zero. A chain of
successors runs forever among the positive indices, yet the limit is
a retained start. This tests the modal conditions alone.

In `classicalSource`, accessibility of the actual world to itself and
`25dc7fac` give an actual population with a starting point for descent.
Even that one point prevents the whole population from having a predecessor
for every member. The [grade argument](compact-grades.md) and the
[causal argument](maximum-causation.md) then supply the maximum rule
and universal causation for the same bearers. Local existence implies act
in esse. The premise relating esse causation to concrete grounding at
the actual world is still required. Uniqueness and retention give the
necessary actual root. The inputs to actual uniqueness (`49414f25`)
also yield direct common coverage (`4789c548`). Thus the equivalence in
`c464fee9` matters here too, with the qualification that this application
uses a shared start already to get the initial population and a terminating
descent. The [attribute and naming rules](root-description.md)
apply to that very individual, yielding `da3facd6` and `GodExists σ.IsGod`.
The conclusion includes intellect and will under the corresponding
bridges. No extra world-to-world assignment of act is assumed.

The theorem `application` checks all of these conditions together on the
existing four roles with a contingent recipient. In that interpretation
the source itself supplies overlap and retention. The example establishes
joint satisfiability. It gives no independent warrant for either condition.
