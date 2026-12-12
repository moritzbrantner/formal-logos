# The abstract value foundation (rival X1 of #2145)

Lane 1 of #2145, "Can a simple necessary foundation be impersonal?". Analyst
formulations throughout; attribution is deferred. Leslie's axiarchism and Rescher's
optimalism are navigation leads only and were not read.

Lean: `TruthCore/Explanation/AbstractValueFoundation.lean` (vocabulary) and
`TruthCore/Results/Explanation/AbstractValueFoundation/` (Challenge, Solution).
Spec: `specs/abstract-value-foundation.toml`. Attempt: [`05917a51`](../../corpus/attempts/05917a51-dfd2-4911-a60c-08c594994669.json).

## Question

Can value explain concrete existence without any concrete foundation?
X1 proposes that a value principle alone explains what exists. The tests
separate a value ranking, a relation of explanation and a cause of esse.
The target is `b19ffd92`, a necessary concretum. The competing proposals
include a personal source and an impersonal concrete source (X3).

## X1 in the corpus vocabulary

X1 is built from a value order and a realization law. No opaque flag says that value
"requires" or "produces" anything.

| Term | Record | Lean |
| --- | --- | --- |
| Value account (order `better`, `realized`, `inhabits`, frame) | DEF `af6cdca4` | `ValueAccount` |
| REALIZATION_LAW_1, categorical: exactly the strictly best is realized | DEF `cf524323` | `CategoricalLaw` |
| REALIZATION_LAW_2, permissive: something is realized, and only maximal candidates | DEF `2dc3724c` | `PermissiveLaw` |
| REALIZATION_LAW_3, threshold: something is realized, and only what meets a supplied standard | DEF `179769fa` | `ThresholdLaw` |
| NON_NECESSITATED_STOP_1, generic: a contingent truth none of whose reasons necessitates it | DEF `1e0b0b3c` | `NonNecessitatedStop` |
| NON_NECESSITATED_STOP_2: such a stop with a being's existence fact among its reasons | DEF `63f186bf` | `PrimitiveExerciseStop` |
| NON_NECESSITATED_STOP_3: such a stop with no existence fact among its reasons | DEF `d47ef17a` | `BearerlessStop` |
| CAUSAL_CAPACITY_VERSUS_ACTUAL_EXERCISE_6: a fact that has b's existence as a reason, where b causes x's esse | DEF `5cf6b4b5` | `ExerciseOf` |
| Underived inclusively: the existence fact has no reason but itself | DEF `3f8a0007` | `UnderivedInclusivelyAt` |

Disambiguations: `b6a61884` (REALIZATION_LAW), `a3f9e943` (NON_NECESSITATED_STOP).
The exercise sense was appended to the shared `1da63c28`
(`power-capacity-exercise.json`) as sense 6; its relation to sense 2 is stated in the
definition's note, and the shared resolution prose was left unchanged.

## What follows from value

The premise-free certificate `valueFoundationProfile` (result `af35091a`,
argument `2fca7f7c`, statement `262d3eda`) has eight general clauses and
four finite controls.

- **Categorical realization.** Given existence through realization, law 1
  precludes contingent existence of any individual. Membership and the ranking
  are fixed across worlds. The contingency of other facts remains open.
- **Every candidate surpassed.** `NoBest` means every candidate has one above
  it. With asymmetry, law 2 gives empty categorical realization and makes
  permissive realization impossible on a nonempty frame. A tie for first
  place can instead leave several maximal candidates. Under `NoBest`,
  asymmetry and exclusive realization, law 3 gives a better unrealized
  candidate for every realized one. It applies regardless of any threshold
  and composes `noBestSelectionAgainstFavouring`. A threshold can depend
  on the order itself.
- **Bare and derived forms.** Both require permissive realization and
  existence through realization. In the bare form (`8828e960`), at least
  one concretum exists at w and every concretum existing there is contingent.
  In the derived form a concretum belongs to every maximal candidate. Law 4
  gives its existence at every world, hence `NecessaryConcreteAt` and
  incompatibility with the bare form. Whether it has a reason remains open.
  Law 7 defeats inclusive underivedness (`4896e084`) given a distinct
  explanatory fact on the same bearer. The [test of `65805e5a`](#what-would-exclude-independent-items)
  makes the additional premises explicit.
- **Tokens.** Under the same permissive law and existence through realization,
  law 5 satisfies the formula of `608a262d` in `valueModel` and violates
  the exclusion `6c6191dc` wherever a contingent individual exists. The
  model admits `.intrinsic x` for membership in a realized maximal candidate.
  This stipulates both tag and index. The vocabulary requires an index but
  leaves those choices open. The own-nature interpretation of that tag in
  #312 needs its own justification. Omitting value tokens defeats coverage
  only if some contingent individual then lacks every token.
- **Abstract cause.** `ceeaa4a7` posits an actual concretum and one
  nonconcrete candidate causing the esse of every actual concretum.
  Law 6 contradicts `82eeeb3c` on the same predicate. The converse would
  require a common cause. The statement says nothing about that candidate's
  existence at w, necessity, value or agency. Reading it as the value
  principle is an extra step. CONCRETE_AND_ABSTRACT_5 needs a bridge from
  causing to causal capacity. CONCRETE_AND_ABSTRACT_6 needs calibration
  to esse in re (`2d9807a5`). Moving from `4ccb319f` requires connecting
  being in act to that predicate.

## How the producer argument reaches the case

`necessaryConcreteOfExercises` (result `4610af54`, argument `b843d79e`)
reaches `b19ffd92` from the following premises, all left open.

| Input | Requirement |
| --- | --- |
| `dfee0762` | Each existence fact agrees with existence of its bearer at each world |
| N0 `b0a92232` | Reasons are factive everywhere and well-founded at w |
| N1 `769f6038` | Each contingent existence fact at w has a reason there that entails it at every accessible world |
| N2 `9fbbce8d` | Each contingent reason for existence at w that is no existence fact satisfies the two clauses of `ExerciseOf` for some producer |
| `82eeeb3c` | Every cause of esse is concrete in the supplied profile |
| `ef6ba28b` | Some existence fact is contingent at w |

Start with the contingent existence fact. Its reason from N1 must itself be
contingent, since it is true here and fails wherever the existence fact fails
within reach. If it is an existence fact, repeat. Otherwise N2 gives a producer
whose existence explains that reason. Repeat if its existence is contingent.
Well-foundedness forces this descent to stop. The proof obtains a producer
of the individual at that step. No transitivity premise carries the causal
relation back to the original individual. Factivity and coherence give actual
existence and the absence of contingency gives existence throughout the
accessible worlds. Both certificates allow the standard classical axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Matched comparison

Law 8 finds a contingent fact for which no reason necessitates it, given a
contingent truth, factivity everywhere and well-founded reasons at w.
A contingent truth without reasons also meets this test. The additional test asks whether
every contingent fact has a reason (`ContingentPSR` in #755).

| Row | Account | Premises of the derivation | Stop | Every contingent truth has a reason |
| --- | --- | --- | --- | --- |
| 9 | Rooted, all concrete, choice unspecified | all hold; conclusion holds | `act`, NON_NECESSITATED_STOP_2 | yes |
| 10 | Rooted, nonconcrete producer | only `82eeeb3c` fails | `act`, NON_NECESSITATED_STOP_2 | not stated |
| 11 | Bare, direct | only N1 fails | the existence fact, NON_NECESSITATED_STOP_3 | yes |
| 12 | Bare, with a realization fact | only N2 fails | `act`, NON_NECESSITATED_STOP_3 | yes |

The table evaluates the tests at world `false`. Each row with a failed
premise also lacks the conclusion. This shows why each of those premises
matters given the others in this signature. The controls do not establish
metaphysical possibility or minimality of the whole bundle. They assign a
concrete predicate without calibrating it. Rows 11 and 12 assign a reason
called `law`. Neither asserts a realization law or proves that it explains
the outcome. Row 11's direct explanation satisfies N2 vacuously. Row 12
introduces a separate fact with the same truth pattern as the existing
individual's existence fact. At world `true` in row 12, `.ex true` is
contingent and the reason relation is empty there by construction.

## Provisional judgment, 2026-12-11

The strongest surviving alternative here is the explanation pattern in
row 12. It lets the law explain a realization without requiring a prior
concretum and lets that realization guarantee the existence of its members.
A ranking can rule out dominated populations while leaving a residual choice
among the others. Mere eligibility gives no explanation of why this
population obtains. Registering a law as a reason assumes its explanatory
adequacy. The same objection applies if the mere existence of a personal
source is offered as the whole explanation of its particular free choice.

I judge rows 9, 11 and 12 tied on local contingent-fact coverage and the
presence of a non-necessitated stop. All three displayed stops have a reason.
Only row 9 among them has an existence fact as a reason for that stop.
N1 is motivated by the contrast between a reason that allows the individual's
absence and one that settles its presence. It excludes the direct pattern.
N2 would exclude row 12. Its strongest motivation is that a rule specifying
what may exist appears to require something to make one outcome actual.
This supports asking for an account of realization. It does not show that
every contingent reason of the specified kind must involve a producer.
Even the two clauses of `ExerciseOf` leave ownership of an act open.
The argument supplies no preference between a choosing source and X3.
Both are interpretations of the same row, which lacks any predicate for choice.

## Earlier findings used

- `esse-root-leaves.md` (f) row 6 recorded no abstract cause of esse on file;
  `ceeaa4a7` is now that record.
- `docs/reviews/pr-2331.md` found a link of `608a262d` overstated. Law 5 tests
  its formula in the stipulated `valueModel` under permissive realization
  and existence through realization.
- `docs/reviews/pr-2421.md` flagged the "formally or eminently" gloss of `4ccb319f`.
  No result here uses `4ccb319f`; it is cited as a neighbour of N2 and of `82eeeb3c`.
- Lane C attempt `421caba9` recorded the inclusive reading of "underived" as
  unregistered. `4896e084` registers it as an open statement. Result
  `1d4a98cf` now connects it to `65805e5a`.

## Approaches rejected

- Objecting that an abstract principle is causally inert: it restates `82eeeb3c` and
  begs the question against the abstract cause proposal.
- An opaque "requiredness" predicate: it could not fail (invariant 16).
- Counting the collapse under REALIZATION_LAW_1 as a personal advantage.
- Citing Leslie as a proponent of a noncognitive X1 without reading him.

## Revision conditions and next tests

- Test a reason for requiring productive realization that applies independently
  to both the source's act and X1's realization. A bridge from a contingent
  reason to a cause of esse would still need the existence-reason clause of N2.
- A comparison of choice and impersonal production requires evidence of choice
  beyond the existence-reason relation.
- Deletion of coherence, factivity, well-foundedness or the contingent
  existence premise remains untested here. Attribution and truthmaking
  for the ranking (#555) remain open.

## Can a law explain the bearer without guiding its favouring?

Analyst comparison, 2026-12-12. [Attempt 5e007fdc](../../corpus/attempts/5e007fdc-b7b9-4a7d-ad49-dc5e7e3702e6.json).
The [Lean results](../../TruthCore/Results/Explanation/ValueIndependence/Solution.lean)
separate reasons for two facts from the location of items. A bearer uses a
stand-in for a candidate when that item is what figures in its favouring of
the candidate. An independent item is one the bearer neither contains
(CONTAINED_IN_1) nor produces. `65805e5a` excludes every such stand-in for
a candidate that is no present input. It says nothing about reasons for
the favouring.

### One bearer and two populations

In `fdae36ca` the candidate c includes a source and a companion. The
candidate d includes the source alone. They tie above z and omission
on the actual comparison of `better`. World false realizes c, world true
realizes d. Both worlds are accessible. `valueNecessitated` gives the
source's necessity from common membership, REALIZATION_LAW_2 and existence
through realization. The source is also the unique actual concrete root
at false by the assigned grounding relation. Both individuals count as
concrete by stipulation.

The same source favours according to `better`. Variation scenarios used to
test that profile are distinct from the worlds in which the populations
are realized. As in the inner and realm rows of `axiarchicControls`, the
favouring is irreflexive, realized on items and sensitive to value with
end content fixed (BECAUSE_OF_GOODNESS_2). No candidate is a present
input. With inner items `65805e5a` holds. With realm items it fails.
Neither assignment changes which facts explain which.

The law fact holds exactly under REALIZATION_LAW_2. The favouring fact
holds exactly when the source has this profile. Both agree in truth with
the existence fact of the source at every world. Vary admission of the
law as a reason at false. For these two targets it is the only candidate
reason admitted anywhere in the table.

| Law explains | Existence underived (`4896e084`) | Transfer (`91fec1d2`) | Independent item premise (`ce0d4ffa`) with realm items |
| --- | --- | --- | --- |
| Neither fact | yes | yes | no |
| Existence alone | no | yes | no |
| Favouring alone | yes | no | yes |
| Both | no | yes | yes |

At false in every row the existence of the source explains the exercise
(realization of c), which explains the companion's existence. The conditions on reasons
in the producer argument survive, including N1 and N2. Each contingent fact
at false has a reason. The model extends the pattern of row 9 with the
value law and a separate fact for the favouring. It does not derive the
explanatory force of the law. This addresses [the earlier challenge,
finding 7](foundation-comparison-review.md#p1-findings) about using law 4
as if it supplied a reason.

### What would exclude independent items?

Result `1d4a98cf` applies law 7. Suppose the selected individual is
inclusively underived (`4896e084`). Two open assumptions then exclude
independent stand-ins for candidates that are no present input to its
favouring.

- `ce0d4ffa` requires some reason for the favouring distinct from the
  bearer's existence whenever a candidate that is no present input has
  an independent stand-in. The item need not be that reason. The supplied
  fact map identifies the fact that the bearer has the profile. Fidelity
  of that assignment is open in applications.
- `91fec1d2` transfers any such reason for a favouring of the selected
  individual to its existence. This would contradict underivedness.
  `transferOfIdentity` shows that identity of the two facts suffices for
  transfer. Agreement in truth at every world still permits the third row.

The companion `atSelectedBearer` limits the conclusion to that individual.
The full `65805e5a` ranges over every favouring bearer. For that step
`ae195465` restricts every bearer with a favouring to the selected one.
Uniqueness of a concrete root concerns grounds, leaving this scope premise
open. With realm items, rows one, three and four each drop just one of
the independent item premise, transfer and underivedness respectively.
With inner items the independent item premise holds vacuously in every
row. The first row then satisfies the entire bundle.

### Provisional assessment

I give the value account its strongest reading for existence. If the
law settles that some maximal population is realized, common membership
settles the source's presence even when the choice between c and d is
unexplained. This gives a specific rationale for admitting a reason for
existence against that background. Yet the same law can leave the source's
ranking primitive. In particular it only constrains realization given the
ranking. Citing it to explain why the source favours in line with that
ranking leaves the correspondence unexplained. An external standard could
supply the terms of a comparison while an intrinsic capacity supplies
the ordering. That rival owes an account of why the capacity tracks
value across the relevant variations. A personal source that consults
an independent standard faces the same question.

I would accept transfer given a single fact of existence and favouring.
Identifying the bearer of both does less. A rule requiring a particular
judge on every eligible panel can settle that judge's membership while
the judge's training explains the ranking of submissions. The example
illustrates different explanatory roles. It gives no evidence that a
necessary source has acquired dispositions. At that source the issue is
whether a particular ranking belongs to what makes this very individual
exist. Likewise, an external standard genuinely settling a comparison
motivates `ce0d4ffa`, but location alone gives little reason to accept it
for every candidate, even one outside all favoured pairs.

If the distinct law explains existence, I leave the location of the items
open. In the fourth row both bridges hold even with independent items.
To change that assessment we need separate evidence of where the candidates
figure in the comparison, for example that the bearer itself contains
whatever distinguishes them.

If the bearer is instead inclusively underived (`4896e084`), I would
exclude independent stand-ins for its non-present candidates given both
`ce0d4ffa` and `91fec1d2`. Identity of the two facts can supply the latter
alone. Even successful exclusion would leave the
[recognition question](../reviews/pr-2175.md) open. Contained items could
be powers. The result gives no preference for awareness over that account.
