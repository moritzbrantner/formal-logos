# Can the recipient explain the existence of its cause?

Analyst comparison for #143, 2026-12-12, from `8d9f2a503`. Attribution deferred.
[Attempt](../../corpus/attempts/e8643799-cc25-402e-89c9-ec2e64a8ae71.json) ·
[Root paths](../../TruthCore/Explanation/RootAlternation.lean) ·
[Proofs](../../TruthCore/Results/Explanation/RootAlternation/Solution.lean) ·
[Recipient restriction](../../TruthCore/Explanation/RecipientReturn.lean) ·
[Proof and test](../../TruthCore/Results/Explanation/RecipientReturn/Solution.lean).

An actual root can already meet the description used for naming. On that
route the question of necessary existence turns on a surprising alternative.
If the root can be absent, one of its own recipients must provide a direct
reason for its existence, and that reason must entail its existence. This
conclusion uses the producer and grades premises below. Neither the name
nor a reason to accept the premises follows from the test.

## How far does one actual root take us?

Use one profile, one selected world and the same individuals throughout.
An actual root is a concrete individual present here with no actual concrete
ground in the selected relation. Its grounds elsewhere are left open.
`NECESSARY_2` requires this very individual's presence at each accessible
world. The base need not access itself. We retain the
[producer argument's](producer-root.md) intended reading of
`CONCRETE_AND_ABSTRACT_6` (`623ddbf6`), being in re. The supplied
predicate requires interpretation. In particular,
`82eeeb3c` on this reading is an assumption. Its earlier appeal to causal
capacity does not establish this application.

- [Coverage](../../TruthCore/Results/Explanation/RootAlternation/Coverage/Solution.lean)
  `d4bbdb09` starts with some actual root (`dc397705`), excluded middle
  (`ee4ab504`), actuality in esse for everyone present (`0436de86`),
  ascent given comparison at esse (`e4e6b0cd`), every maximum causing
  the esse of each other bearer of esse (`da09703b`), and a positive
  path of actual concrete grounds for every distinct cause of the esse
  of an actual concretum (`ba3f021c`). `ActualCommonRoot.commonRoot` applies to
  `DirectRootSupply.paths`. Each path into the root would have a last
  ground, so `rootIff` preserves precisely the roots. This gives
  common ancestry `8269797e` back on the original relation. Results
  `273fb2d3` and `a53edd5b` give uniqueness and universal root access.
  Each actual concretum has a finite path from a root, possibly of
  length zero. Other paths can be infinite.
- [Naming](../../TruthCore/Results/Explanation/RootAlternation/Coverage/Naming/Solution.lean)
  `9f41becb` replaces `d516423a` in [result `3072e9df`](direct-root-supply.md)
  by `dc397705`. It keeps **direct** grounding for distinct simple
  priority (`86efed1a`). It keeps actuality through being (`7067553d`),
  transfer (`b26c10a0`), component exclusion (`09c6d5f0`) and the
  `GOD_1` to `GOD_4` naming rule (`1ec205ed`). A different maximum
  would cause the root's esse and reach it by a path.
  `maximumEqualsActualRootAtBeing`, `maximumExistsOfExistingRootAtBeing`
  and `reducedDescription` identify and name the supplied root itself
  in `named`. The registered conclusion `8626f8a5` retains just an
  individual satisfying the signature predicate.
- Actual-only naming already occurs in `1684273d`. That argument obtains
  a root from population and whole-roster nontrapping and uses maximum
  causation in every respect plus **direct** cause correspondence
  (`cb1cdea9`). [Variation `e064e773`](named-necessity.md) varies other-world
  presence there. Here we retain the path option even when direct
  correspondence fails. Adding `d516423a` has a further payoff.
  Existing `8852e70b` and `e947aeb2` then give `6ff7aeda` on the same
  description premises and signature, keeping concreteness, actuality
  and de re necessity together with the name.

## The precise return on the grades route

[The joint application](../../TruthCore/Results/Explanation/RootAlternation/Coverage/Naming/Applications.lean)
uses the six coverage inputs and four producer inputs. Existence facts
agree with their bearers at every world (`dfee0762`). Reasons are factive
at every world and the reason relation is well-founded at the selected
world (`b0a92232`). A contingent existence fact here has some reason
entailing it throughout the accessible worlds (`769f6038`). If a fact is
contingent here, explains an existence fact here and is itself no
individual's existence fact, it is an exercise in the two-clause sense
of `9fbbce8d`.

1. In `reasonAtRoot`, absence of this root somewhere accessible makes
   its existence fact contingent. Take the entailing reason. It fails
   wherever the root is absent. If it is no existence fact, an exercise
   gives a producer whose existence explains the exercise. The root
   itself would give a cycle of reasons. A distinct producer would have
   a path of grounds into the root. So the direct reason is a distinct
   individual's existence fact.
2. In `recipientReason` the individual exists here by factivity and
   agreement. This suffices for actuality in esse, even without knowing
   its concreteness. Since the root is maximal in esse, it causes the
   esse of this very individual. At **every** accessible world lacking the
   root this recipient is absent too, by entailment and agreement.
   No inference from separate possible absences to joint absence occurs.
3. `33891bcc` excludes this conjunction for any distinct cause and
   recipient present here with distinct existence facts, concrete cause
   and joint absence somewhere accessible. It forbids the recipient's
   existence both directly explaining and entailing the cause's existence
   in that case. [Result `3be1ef64`](../../specs/recipient-return.toml)
   therefore yields `d516423a`. No further example of contingency,
   classification of all causes as concrete, common priority order or
   ban on contingent supporters enters.

### What can vary on one roster?

`Application.producers`, `both` and `contrast` adapt the first
`DirectRootSupply.tests` example. The source grounds each of two
intermediaries here. Each grounds the recipient. The source causes
the recipient's esse through this path without grounding it directly.
Both intermediaries persist. The existence of one explains a distinct
exercise fact that explains the recipient's existence. These last two
facts agree in truth. The same CAUSE_2 relation serves both the exercise
and the grades premises. Every role is concrete and present here.
The grades, priority, component and name predicates are world-free.
Only the source has the name by stipulation. The separate ontic cause
relation is empty. Accessibility is universal.

| Test at the base | Source persists | Source absent elsewhere |
| --- | --- | --- |
| Recipient absent elsewhere, other producer and naming inputs | Yes | Yes |
| Recipient's existence directly explains source existence in `Application.contrast` | No | Yes |
| That direct reason in `RecipientReturn.Test.comparison` | Yes | Yes |
| Pair rule `33891bcc` in `comparison` | Holds | Fails |
| No return between roots `ef53fb5e` in `comparison` | Fails | Fails |
| Necessary actual root `d516423a` | Yes | No |

The second comparison keeps even the actual reasons fixed. With the
source retained, joint absence fails for the reverse pair. The rule
then permits this direct reason even though it entails the source's
existence. With the source omitted, the rule fails. The profile of
grounds at other worlds always filters the edges by presence. In both
cases `2aa97789` fails at the persistent intermediary. No reason reaches
its existence despite the actual ground. The controls assign the
relations. They supply no account of why an enabling condition explains
or why the actual return is permissible.

## A route without grades

In [the earlier route](producer-root.md) `869d5a7a` adds `2aa97789`.
For each necessary actual concretum with an actual concrete ground, some
such ground's existence must lead by reasons to its existence. A ground
might enable an exercise while the exercise alone enters the explanation.
Mere presence may be insufficient. That leaves open
whether presence contributes any reason.

[The alternative](../../specs/root-alternation.toml) uses `a9eed088`.
An arrow between actual roots follows zero or more steps of actual
concrete grounding to an actual concretum and then one or more reasons
from that same individual's existence to the next root's existence.
Intermediate reasons can concern other facts. `EXPLAINS_1` supplies the
arena relation, with no built-in production or entailment. This graph
records a possible return of dependence through an effect. It imposes
no order and inserts no reason for a ground.

- `b3e2a09e` derives `c23fc3f5` from agreement, factivity at every
  world with descent here (`b0a92232`) and `a96fb7a4`. Starting at a
  contingent existence fact of a root, descend through earlier existence
  facts until one has a concrete bearer. Factivity and agreement give
  presence here.
- `1d5904e5` uses that condition, agreement, a present concrete witness
  (`56f68b40`), universal root access (`a9a13d38`), no cycle of the
  arrows (`ef53fb5e`) and finitely many distinct roots upstream of
  each by nonempty paths (`579534a2`). The finite ancestry lemma of
  `CausalFinitism` and `WorldSourceRegress.sourcePath_of_acc` give a
  root with no incoming arrow. Its absence anywhere accessible would
  supply such an arrow. `fromProducers` gets the initial witness
  from `ContributionDescent.sourceOnPath` using the six producer inputs.
  The root need not be that explanatory source.
- On the grades route coverage already gives access and uniqueness,
  hence the finite bound (`9d9c4917`). There a single earlier actual
  concrete existence fact for the sole root would suffice for a return.
  Without finiteness, `regress` shows that denial of a necessary root
  under the other structural conditions forces a regress of distinct
  roots from each root. This is vacuous on an empty roster of roots.

`controls` (`c7422f53`) checks the cycle in `ProducerRoot.pathControls`
(`3b822b5a`) and two countable profiles. In both, every individual is
concrete and present here. Only the stable individuals persist. For
each index i, existence of stable i+1 explains a further fact that
explains existence of changing i. The further fact agrees in truth with
that existence. All six producer inputs hold, access to roots holds,
and `2aa97789` fails. These profiles test the producer assumptions alone
with an empty ontic cause relation and separate causes at esse.

- If each changing i grounds stable i and there are no other grounds,
  roots are the changing individuals. Both relations separately admit
  descent, but each root has the next root upstream. There is no cycle
  and no necessary actual root.
- Retain those grounds for positive i, add stable i+1 grounding changing i
  and let stable zero ground every other stable individual. The unique
  root is necessary despite an infinite grounding regress. No actual
  root's existence leads by reasons to a contingent existence fact.
  Here the requirement about contingent roots holds vacuously.

## Comparative judgment

Use the same test for personal and impersonal sources. Does a proposed
explanation identify a contribution to the existence in question without
presupposing that very contribution? A circular account of supply leaves
what supplies the feature undecided. This is a reason to prefer a
directional account if the links trace one and the same supply. See
[the transmission test](contribution-descent.md). It gives no automatic
verdict on a reason that serves a different function.

| Account | What fixes the direction on this test? | Residual cost |
| --- | --- | --- |
| Support path `2aa97789` | The ground's presence enters the account even through mediation | Show why the presence contributes to the explanation when it merely enables an exercise |
| Descent between roots | Neither a circuit nor infinitely many distinct upstream roots can supply the starting point on this rule | Justify the bound with plural roots and show that the two relations track the same dependence |
| Recipient rule `33891bcc` | The recipient already depends on the source in the very respect under discussion | Show that a direct, entailing reason here must account for supply |
| Separate directions | The effect can disclose why its source must be present while depending on it for being | Show why the reverse inference counts as an explanation of existence under `769f6038` |

For example, the presence of a dependent operation may identify its
indispensable source. Such reasoning is informative given prior knowledge
of dependence. It uses that dependence to infer existence, so treating it
as what supplies the source's existence would double count the same
dependence. The distinction supports the last row for evidential
inference and the recipient rule for production. A plural account can
also take the pattern as primitive and give local reasons at each stage.
Separate descent supplies no objection to its infinite alternation.

I would use the actual-root argument for the existential target whenever
its substantive grades, transfer and naming commitments are granted.
For necessity on that route the recipient test isolates a specific,
motivated objection to reverse supply. Its application remains open.
The bare reason relation and modal covariance give no investigator
evidence that the direct reason supplies existence in that respect.
Suspension about necessity is warranted on those data alone. A defense
that every relevant direct reason explains how the cause exists, or an
account of a genuine reverse explanation satisfying that demand without
circular supply, would discriminate. The root arguments share the
producer or grades inputs where used. Their overlap adds no evidence.
