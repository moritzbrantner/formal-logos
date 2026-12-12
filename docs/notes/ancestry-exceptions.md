# Can the exceptions account for every trace?

Analyst comparison for #143, attribution deferred.
[Statements](../../TruthCore/Explanation/AncestryExceptions.lean) ·
[Proofs](../../TruthCore/Results/Explanation/AncestryExceptions/Solution.lean) ·
[Records](../../specs/ancestry-exceptions.toml) ·
[Attempt](../../corpus/attempts/4bdbd849-fd88-4ef6-93c7-4618f6346162.json)

**A contingent existence fact can lack any reason, even while helping
explain the selected target, and the argument can still reach a necessary
concrete individual.** The extra evidence concerns which sources reach
that target. One observed predecessor can still be the sole exception.

## The exchange of premises

Use the [contribution graph](contribution-descent.md) at w. An arrow
from y to x stands for a nonempty path of reasons (EXPLAINS_1) from
y's existence fact to x's. The starting fact must concern a concrete
individual or be contingent. A **source** has no incoming arrow. A
**gap** is a source with a contingent existence fact. Even a fact with
reasons can be a gap if none of its earlier facts qualifies.

Fix a family of permitted exception sets. Include the empty set. Compare
two proposals about that same family.

* Under `336f7f4b`, some allowed set covers all gaps. Ancestry applies
  outside that set. Universal ancestry `a96fb7a4` suffices by `2eeec085`.
* Under `38751201`, if there is any contingent existence fact, choose
  one such target with all earlier existence facts true here. For **each**
  allowed set, start the marks at just the sources outside that set.
  Keep all the arrows. The same target must be marked in every solution
  of the transmission equation, whichever set was chosen. The empty
  test gives ordinary determination `e3912d37` by `755e77f3`.

For example, permit every subset of an independently identified class
of starting conditions. By `trace`, the marking test at a fixed target
then amounts to one source path from outside the class. Withhold the
whole class for one direction. For the other, the same source remains
an input when any subset of the class is withheld. No ancestry evidence is needed for the members of
the class. The test still counts earlier facts and arrows from **anywhere**
when assessing the truth of earlier facts and whether a candidate is
a source. Withholding a starting mark is a calculation. It says nothing
about whether the effect could exist without a particular contributor.

The least solution traces a mark back to a source outside the withheld
set. Take a set covering all gaps. Its surviving source cannot itself
have a contingent existence fact. On this path it must be concrete,
since a zero-length path would put it at the contingent target and
any positive path starts with an eligible individual. Its fact is true
here and cannot fail at an accessible world.

To apply the existing Lean results, take individuals as the indices of
an auxiliary fact table with the same truth values as the designated
facts. Use the original graph arrows as steps and insert loops at the
exceptions. These formal loops supply the ancestry hypothesis of the
earlier theorems. They add no paths between distinct individuals and
cannot start marks. Each original source outside the set remains a
source. Every auxiliary solution includes these inputs and respects
all the original arrows, so contains the original least solution for
those inputs. The original assignments of reasons are untouched.

* `cc16bc55` applies [the presence argument](inquiry-presence.md)
  `67e29238` to reach `b19ffd92`. Keep actual concrete presence
  `56f68b40`, excluded middle `ee4ab504` and agreement `dfee0762`.
  An actual witness can itself suffice without any contingent fact.
* `fed44164` reaches the necessary actual root `d516423a`. Apply
  [the argument allowing omissions](existence-designation.md)
  (`6c890575`) with
  soundness `4db4ef5c`, some contingent existence fact `ef6ba28b`
  and the support path premise `2aa97789`. The latter preserves a
  path from some actual concrete ground whenever an actual necessary
  concretum has one. This excludes such grounds at the selected source.
  Neither uniqueness nor the divine attributes follow.

The quantifiers differ from `SelectedAncestry.ConeContingentGrounded`
in `ef1815c4`,
which covers every contingent member of one actual grounding ancestry.
Here a gap can be on a path of reasons to the very target at issue.
Both changes of strength matter. Each converse fails in `5fd9b8e5`.
That gives no ordering of the combined burdens for a fixed family.

## What each stronger premise adds

The [comparisons](../../specs/ancestry-difference.toml) use the
[same meanings](../../TruthCore/Explanation/AncestryDifference.lean)
in [both directions](../../TruthCore/Results/Explanation/AncestryDifference/Solution.lean).

* For transmission, result `1f84f9dd` separates ordinary determination
  from the extra path condition `8520c654`. Given contingency, choose
  an eligible target. No nonempty permitted removal may contain **all**
  sources reaching that target. If any nonempty removal is allowed, the path
  escaping it works with no removal too. Otherwise use the target
  supplied by ordinary determination. The two choices need not agree.
  On the successor chain ordinary determination always fails. The
  extra condition holds for the empty family and fails if the singleton
  containing zero can be removed, because there are no sources at all
  (`a244cec6`). Thus even where the implication from ordinary to stronger
  transmission holds vacuously, the extra condition can fail.
* For ancestry, result `3251c1f7` adds coverage on contingent existence
  facts inside the **union** of all permitted sets. Whichever set
  witnesses limited ancestry, this covers its members too. The generic
  difference certificate for `38bb8bf4` remains unavailable.
  [CheckStrength.fieldBinding](../../scripts/CheckStrength.lean) requires
  each argument to be a parameter in the shared list. Applying
  `Limited` here takes the constructed arena `arenaOn m h e r` and the
  projection `m.concrete`. Independent arena and predicate parameters
  would lose the required agreement with the profile.

The earlier arguments using `a96fb7a4` have no guarantee excluding the
selected start from the exceptions. The well-founded and local descent
arguments (`e1b7babb`, `a1c77aeb`, `51d00079`, `d06d58c5`) apply
ancestry at a minimal individual if its existence fact is contingent.
The transmission arguments (`5b395918`, `ecd8ed55`, `ac9ebb9b`,
`3888f2e1`) apply it at the source of an ordinary path. The presence
argument `81b5ab18` uses that same step on its contingent branch.
Simply exempting that individual would leave the inference to
noncontingency unsupported. The new routes replace this use by
ensuring a path from outside the exceptions.

## One unknown exception in a region

Permit any set containing at most one individual **inside** a chosen
region. Every outside individual can be exempt simultaneously. The
restricted brute account `AncestryEvidence.OneBrute` accepts this
bound even for the whole roster. This is a commitment shared with
that rival. It gives no independent reason to prefer universal ancestry.

In `3b5b575e` the marking test for a fixed target is now equivalent
to having paths from **two distinct sources in the region**. First
withhold all outside marks. Then also withhold the source of the first
trace. Conversely, at least one of the two sources escapes each allowed
set. Both paths may pass through the same intermediate. Two branches
of one source do not supply the two starts.

There is a positive structural test for the bound. Restrict the graph to
the region's contingent existence facts. Require connection by undirected
paths there. Require also that two paths followed upstream from the
same node can always be extended upstream to meet. Result `f3e28be5`
then allows at most one source of this restricted graph. Each gap
in the region is such a source. The converse about individual sources
can fail since restricting a graph removes incoming edges.

Consider a run of individually identified copies produced within one
line of revision. If each copy in the run has at most one immediate
exemplar and the run is connected through those exemplars, following
its copying history cannot split into two incompatible histories.
This motivates checking a common history where the input roles are
known. The arrows for existence facts already span many steps, so
uniqueness of an immediate exemplar would not give uniqueness of those
arrows. Applying the test needs evidence that paths for the relevant
contingent existence facts stay within a common history and can meet
there. A product assembled from separately manufactured parts illustrates
the problem. The assembly can put the parts in one connected network
without tracing their origins to a common input within that network.
This bears directly on the second requirement. Neither example certifies
that any actual existence fact has a source in the formal sense.

## Same traces and population sizes

In `5fd9b8e5` the two fork profiles have the same roster, universal
access, faithful designations, no grounds or causes, and factive reasons.
The support path premise holds vacuously. All individuals are concrete.
Here a and b each contribute an arrow to c and these are all the arrows.
Each other world has exactly one occupant.

| Occupants at the other two worlds | Gaps here | Two source paths to c | Necessary actual root |
| --- | --- | --- | --- |
| a, a | b | Yes | Yes |
| a, b | a and b | Yes | No |

Even undirected connection among contingents holds in both. Confluence
there is equivalent to the exception bound **in this pair**. In the first
profile only b and c remain in that graph. In the second both branches
remain and neither start has an incoming arrow. Reading confluence from
the first picture would already require deciding which facts can fail.
The rival allows alternative starting populations and gives the same
two explanations here. It takes both contingent starting facts as given.
Both profiles are mathematical interpretations. Their agreement exposes
what the observations miss without supplying evidence of real bruteness.

The [single brute profile](ancestry-evidence.md) (`0fa66168`) permits arbitrarily
many downstream discoveries. It meets the bound and ordinary determination
but fails the stronger transmission test. The [successor profile](contribution-descent.md)
has ancestry everywhere it is required but fails even ordinary determination.
Neither yields a necessary concrete individual in those interpretations.
The other regress in `InquiryPresence.roots` (`528a9e47`) concerns grounds when no
existence fact is contingent. It falls outside the root argument here.

## Provisional judgment on 2026-12-12

I favor the limited ancestry inference when a restriction has support
independent of the trace, especially against a rival already committed
to that restriction. It identifies exactly why a single brute starting
fact cannot be the sole start of both traces. Each
start is a distinct individual without incoming arrows. The two paths
need not supply independent evidence or two complete explanations.

Result `6b1b9e0a` applies `InquiryPresence.inquiry` (`f962ea85`).
Give credit for a correct answer as well as avoiding error. Reject an
answer strictly dominated on those aims throughout the live cases.
Given the other root premises throughout a nonempty set of assessments,
required assent to the bound gives required assent to the root. When
both fork profiles remain live, the rule permits assent, denial and
suspension on **each** question. Restricting to those meeting the
bound requires assent to the root. A rule concerned solely with
avoiding error would give suspension credit even there.

I would suspend on this evidence alone. The shared observations fail
to discriminate even with two genuine sources stipulated. In an actual
inquiry, an untraced origin supplies less information still. I would
revise this judgment given an independently warranted limit on the
allowed exceptions and a way to verify a trace surviving each allowed
exclusion. If the proposed limit comes from a common history, the
decisive check is whether the rival's two starts must have a common
antecedent **among the relevant contingent facts**, using evidence
other than an assumption that one of those starts persists in every
world. The same demand applies to personal and impersonal accounts.
