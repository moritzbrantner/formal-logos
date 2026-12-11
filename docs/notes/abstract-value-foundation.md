# The abstract value foundation (rival X1 of #2145)

Lane 1 of #2145, "Can a simple necessary foundation be impersonal?". Analyst
formulations throughout; attribution is deferred. Leslie's axiarchism and Rescher's
optimalism are navigation leads only and were not read.

Lean: `TruthCore/Explanation/AbstractValueFoundation.lean` (vocabulary) and
`TruthCore/Results/Explanation/AbstractValueFoundation/` (Challenge, Solution).
Spec: `specs/abstract-value-foundation.toml`. Attempt: [`05917a51`](../../corpus/attempts/05917a51-dfd2-4911-a60c-08c594994669.json).

## Question

X1 says that an abstract value principle is the sole foundation and that there is
no concrete root. It stands against the concrete-root premises `82eeeb3c`
(whatever causes esse is concrete), `4ccb319f` and `608a262d`, upstream of
`29818edd` and `66aecdd7`. A permissive X1 has no bearer. Is the contingency it
leaves a primitive exercise, on a par with the stop of a personal source, or brute
obtaining? The same test, at matching scope and with fixed senses, is applied to the
personal source and to the impersonal concrete root X3.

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

The typing splits X1 into three forms. They are different theses, not three readings
of one sentence.

1. **Abstract bearer** (`ceeaa4a7`, `AbstractEsseSourceAt`). The principle is an
   item of the carrier that is not concrete and causes the esse of every existing
   concretum. It contradicts `82eeeb3c` outright (law 6).
2. **Bare** (`8828e960`, `BareValueFoundationAt`). Under REALIZATION_LAW_2 with
   existence through realization, a concretum exists and every existing concretum is
   contingent. It contradicts `b19ffd92` (a necessary concretum).
3. **Derived root** (`DerivedRootValueFoundation`, not registered as a statement).
   Some concretum is a member of every maximal candidate. It then exists at every
   world (law 4), so this form has a necessary concretum and is incompatible with
   the bare form.

## Checked results

Both are registered with a frozen Challenge and a separate Solution. Axioms:
`propext`, `Classical.choice`, `Quot.sound`.

**`valueFoundationProfile`** (result `af35091a`, argument `2fca7f7c`, statement
`262d3eda`). No premises. Eight laws and four control rows:

1. REALIZATION_LAW_1 with existence through realization leaves no contingent being.
2. With no best candidate and an asymmetric order, REALIZATION_LAW_1 realizes
   nothing and REALIZATION_LAW_2 is unsatisfiable on a nonempty frame.
3. Under the same conditions with exclusive realization, whatever is realized is
   ranked below an unrealized candidate (composes `noBestSelectionAgainstFavouring`).
4. A being in every maximal candidate is necessary; the derived-root form yields
   `NecessaryConcreteAt`; bare and derived-root forms exclude each other.
5. Under REALIZATION_LAW_2 the #312 reason model `valueModel` satisfies `608a262d`
   (the local existence PSR for contingents) and falsifies BX1 `6c6191dc` wherever a
   contingent being exists. This holds on one typing choice: a value reason is
   typed as the token indexed by the being itself, because that vocabulary has only
   being-indexed tokens. On the other typing a value reason is no token, and
   `608a262d` fails instead.
6. `AbstractEsseSourceAt` contradicts `82eeeb3c`.
7. A reason other than the existence fact itself defeats inclusive underivedness.
8. Every arena with factive, well-founded reasons and a contingent truth has a
   NON_NECESSITATED_STOP_1.
9. to 12. Four two-world rows, below.

**`necessaryConcreteOfExercises`** (result `4610af54`, argument `b843d79e`).
Premises: existence coherence `dfee0762`; N0 `b0a92232` (reasons factive and
well-founded at w); N1 `769f6038` (every contingent existence fact has a reason whose
truth carries its truth to every accessible world); N2 `9fbbce8d` (a contingent truth
that is no existence fact and is a reason for a being's existence is an exercise by
a being that causes that being's esse); `82eeeb3c`; `ef6ba28b` (some existence fact is
contingent). Conclusion: `b19ffd92`, a necessary concretum at w.

## The same test applied to all three

The neutral test asks two things of an account's arena: does every contingent truth
have a reason (`ContingentPSR`), and where does the chain of necessitating reasons
stop (`NonNecessitatedStop`). Neither clause mentions beings or value.

| Row | Account | Premises of the derivation | Stop | Every contingent truth has a reason |
| --- | --- | --- | --- | --- |
| 9 | Rooted, all concrete: personal source and X3 | all hold; conclusion holds | `act`, NON_NECESSITATED_STOP_2 | yes |
| 10 | X1, abstract bearer | only `82eeeb3c` fails | `act`, NON_NECESSITATED_STOP_2 | not stated |
| 11 | X1 bare, direct | only N1 fails | the existence fact, NON_NECESSITATED_STOP_3 | yes |
| 12 | X1 bare, with a realization fact | only N2 fails | `act`, NON_NECESSITATED_STOP_3 | yes |

Findings:

- **Parity under the neutral standard.** Every account stops at a contingent truth
  that its reasons do not necessitate (law 8 makes this unavoidable wherever reasons
  are factive and well-founded and something is contingent). The personal source's
  free choice and X1's realization of one maximal candidate are both such stops, and
  in rows 9, 11 and 12 every contingent truth has a reason.
- **X1's stop is neither an exercise nor brute.** It is not BRUTE_1, since the law is
  among its reasons. It is not an exercise in sense 6, since no being's existence is
  among its reasons. It is a third kind: NON_NECESSITATED_STOP_3.
- **The difference is exactly the bearer, and it is located, not adjudicated.** What
  separates the rooted row from the bare rows is N1 and N2. N2 says that a contingent
  non-existence truth which explains a being's existence is something a being does.
  That is close to the denial of bare X1. The derivation therefore names the exact
  premises at which X1 parts from the concrete-root accounts and adds no independent
  warrant against a proponent who denies N2.
- **The personal source and X3 are not separated at all.** They share row 9. The
  arena has no predicate for choice, intellect or will, so this test cannot favour a
  personal over an impersonal concrete root.
- **`608a262d` does not exclude X1.** It asks only for some reason, and a value law
  supplies one (law 5, rows 11 and 12). The stronger N1 is what a bare direct X1
  fails.

## Strongest standing form of X1, and its price

The strongest form is the **bare permissive X1 with a realization fact** (row 12):
it keeps existence coherence, factive well-founded reasons, a reason for every
contingent truth, the necessitating existence principle N1 and `82eeeb3c` (vacuously,
since nothing causes esse in it). Its positive replacement account: the reason why
there are concreta at all cannot be one more concretum without presupposing what it
explains, and a value order with a permissive law is a reason that presupposes none;
the residual choice among maximal candidates is no worse than a free choice among
equally eligible options.

Its price, stated only where it meets an accepted item or its own commitments:

- It must deny N2. N2 is an open premise with no recorded independent warrant, so this
  is not yet a conflict with an accepted floor item. The neighbouring `4ccb319f`
  concerns causes of esse, not reasons; the row has no cause of esse at all, which is
  itself a commitment: contingent beings exist with a reason and without a cause.
- Against its own commitment that value alone is the foundation: with no best
  candidate, REALIZATION_LAW_1 and REALIZATION_LAW_2 realize nothing (law 2). X1 then
  needs maximal candidates to exist, or REALIZATION_LAW_3, whose standard is a
  parameter the value order does not fix. A threshold not fixed by value is a second
  foundation beside the value order.
- REALIZATION_LAW_1 removes all contingency (law 1). This is not counted as an
  advantage of the personal source: a source that necessarily chooses the best has
  the same consequence.

The other two forms:

- **Abstract bearer.** Its price depends on the reading of "concrete". The
  paraphrase of `82eeeb3c` reads it as causal capacity (CONCRETE_AND_ABSTRACT_5); on
  that reading the form is false by meaning and collapses into X3. On the adopted
  reading CONCRETE_AND_ABSTRACT_6 (esse in re) it is consistent and must deny
  `82eeeb3c` and `4ccb319f`. This sharpens the gloss mismatch recorded in
  `esse-root-leaves.md` (e) item 1.
- **Derived root.** It is compatible with every encoded concrete-root premise. It
  differs only at the inclusive reading of "underived" (`4896e084`), which no result
  uses. Its connection plan targets `65805e5a`; the missing bridge is from "no reason
  for the root's existence but itself" to "no independent stand-in guides the root's
  favouring".

## Provisional judgment

This is a judgment about the present state of the evidence, not a Lean result.

The question "primitive exercise or brute obtaining?" has a false dichotomy in it.
X1's residual contingency is a law-anchored, bearerless non-necessitated stop. Under
any standard that does not already mention a bearer, it is on a par with the personal
source's stop: both have a reason, neither is necessitated, and neither account
leaves a contingent truth without a reason. The personal source's advantage exists
only under N2, and N2 is not independently supported in the corpus. I therefore rate
the stopping comparison as **parity**, with the bearer difference exactly located.
X1 is not defeated on this route and the personal source is not shown superior to X3
by it.

What Lean verified is narrower: the two theorems above, in the encoded arena. The
rows are finite surrogates. They show that N1, N2 and `82eeeb3c` are each needed for
the derivation in that interpretation. They do not show that any premise is false or
that any row is metaphysically possible. No deletion row is given for coherence,
factivity, well-foundedness or the contingent existent, so minimality is not claimed.

Revision conditions:

1. An independent warrant for N2, for instance a registered bridge from "contingent
   reason for a being's existence" to "cause of esse" that then meets `4ccb319f`,
   would turn the located difference into a discriminator against bare X1.
2. A registered argument that the foundation is underived in the inclusive sense
   would cut the derived-root form.
3. A predicate for choice in the arena, with a law connecting it to the stop, could
   separate the personal source from X3; at present nothing does.
4. A defence of maximal candidates under a value order with no best element, or of a
   value-fixed threshold, would remove the no-best price.

## Formal gaps

- `ExerciseOf` has two clauses (b's existence is a reason for s; b causes x's esse).
  It does not say that s is b's act in any further sense.
- The `intrinsic` typing of value reasons in `valueModel` is a choice forced by the
  #312 vocabulary.
- `BareValueFoundationAt` says nothing about reasons; the stop classification of the
  bare form is shown in rows 11 and 12 only.
- The derived-root form is not a registered statement; it appears inside the
  certificate.
- Truthmaking (#555) for the value order itself is not addressed.

## Earlier findings used

- `esse-root-leaves.md` (f) row 6 recorded no abstract cause of esse on file;
  `ceeaa4a7` is now that record.
- `docs/reviews/pr-2331.md` found a link of `608a262d` overstated. This note uses
  `608a262d` only as the weak "some reason" principle and shows that X1 satisfies it.
- `docs/reviews/pr-2421.md` flagged the "formally or eminently" gloss of `4ccb319f`.
  No result here uses `4ccb319f`; it is cited as a neighbour of N2 and of `82eeeb3c`.
- Lane C attempt `421caba9` recorded the inclusive reading of "underived" as
  unregistered; `4896e084` registers it as an open statement with a connection plan.

## Approaches rejected

- Objecting that an abstract principle is causally inert: it restates `82eeeb3c` and
  begs the question against form 1.
- An opaque "requiredness" predicate: it could not fail (invariant 16).
- Counting the collapse under REALIZATION_LAW_1 as a personal advantage.
- Citing Leslie as a proponent of a noncognitive X1 without reading him.

## Next tests

1. Seek a warrant for N2 that does not presuppose a concrete producer, or record
   that none is found after a named search.
2. Add a choice predicate to the arena and test whether any law separates the
   personal row from X3.
3. Register the derived-root form as a statement if a consumer appears, and test the
   bridge to `65805e5a`.
4. Deletion rows for coherence, factivity and well-foundedness.
5. Attribution, when selected: whether Leslie's or Rescher's account is form 1, 2 or
   3, and which realization law each holds.
