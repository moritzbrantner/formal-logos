# Independent reviews of the local foundation comparison

The reports below preserve the reviewed revisions of the local investigations.
No PR number has been assigned. At publication, move the reports for the
delivered changes into the [committed review format](../reviews/README.md).

---
pr: pending
title: Abstract value foundation and necessary concrete existence
kind: full
reviewed: 4d11610a9 challenge against ca2ae0d42, 56b64613c re-check, 25c54bbb5 delta
reviewer: independent semantic challenger, GPT-6
verdict: ACCEPT (delta)
repairs: Substantive repairs at 56b64613c, local qualifications checked at 25c54bbb5
records: 2fca7f7c, b843d79e, 05917a51, 179769fa, 1e0b0b3c, 2dc3724c, 3f8a0007, 5cf6b4b5, 63f186bf, af6cdca4, cf524323, d47ef17a, a3f9e943, b6a61884, 1da63c28, b738f3a4, f9225eb3, 74ccef79, 1a37a72a, 218cba9a, 57d40527, 8d539b2e, e8fee3d0, ed25e83f, 4610af54, af35091a, 262d3eda, 4896e084, 769f6038, 8828e960, 9fbbce8d, b0a92232, ceeaa4a7, ef6ba28b
---

# Independent semantic challenge of X1

I reviewed the draft at `4d11610a9`, including the definitions, registered
premises, argument and inference texts, controls, Solution and Challenge, batch
spec, relations, attempt and `docs/notes/abstract-value-foundation.md`. This is
semantic review. I did not rebuild the code or review later edits. No source
attribution is claimed.

## Conditional result retained

`necessaryConcreteOfExercises` (4610af54) has the six inputs recorded on
b843d79e. Factivity holds throughout, well-foundedness at w. The inductive step in
`producerOfExercises` takes one or two explanation edges back to a contingent
existence fact or ends with the existence fact of a cause that is true and
noncontingent. Coherence at w and accessible worlds gives existence there.
In b843d79e and b738f3a4 change “first individual” to “individual at the current
step”. There is no transitivity of `CausesIn` carrying this back to the original
target. The output b19ffd92 gives one fixed necessary concretum relative to a
supplied predicate. No uniqueness, ultimate explanatory priority, personality or
God follows here.

`ValueFoundationProfile` (af35091a), rows 9–12, uses exactly the profiles
underlying the arenas in the producer argument. The `Row` signature alone
would allow arbitrary profiles, but the instances agree. Row 9 witnesses all
six inputs. Each of 10–12 drops one and falsifies the conclusion while keeping
the others. This is necessity relative to these other inputs in this signature,
with no comprehensive minimality or warrant inference. Row 10 also has
`rooted_cpsr` by inspection of Solution, though its certificate clause omits it.

## P1 findings

1. **No maximum versus no greatest.** In the note's laws, price and revision
   conditions, and 05917a51, restore the actual `NoBest` hypothesis from
   `AbstractValueFoundation.lean` lines 102–106. Every candidate has another
   above it under asymmetry. Asking for a maximal candidate under this hypothesis
   is contradictory. Two tied candidates and no strict comparisons have no
   strictly best candidate yet both are maximal. In that case either can be
   realized permissively. Law 2 yields empty categorical realization under
   asymmetry and failure of the permissive law on a nonempty frame. The latter
   requires realization, so it cannot be satisfied by realizing nothing.
   Restore `ExistenceThroughRealization` for laws 1, 4 and 5, and `PermissiveLaw`
   for 4 and 5 wherever abbreviated. The categorical result restricts being
   contingency. It does not rule out all contingent truths. The note's law 3
   does not need a threshold. `ThresholdLaw` never occurs in the certificate
   despite the claims in 2fca7f7c, f9225eb3, b6a61884 and the label of 262d3eda.
   Identify law 3 as generally applicable including to threshold instances
   meeting its hypotheses. Correct the spec and generated texts together.

2. **Overlapping laws.** In 179769fa the stated non-example is exactly
   `ThresholdLaw V (Undominated V)`. A supplied parameter can come from the
   order itself. Nothing proves an extra foundation. In 2dc3724c constant
   realization of a unique strict maximum under a strict linear order satisfies
   both laws. Use actual failures such as realizing a dominated candidate for
   the permissive law, and realizing a candidate failing the supplied threshold
   for the threshold law. For cf524323 give a realization of one of two tied
   maxima as a categorical failure. For af6cdca4 no axiom of totality or
   transitivity is supplied and `NoBest` expresses neither. How agents arrive
   at an ordering is outside the structure.

3. **A local test.** The note's “any standard that does not already mention a
   bearer” is false. At world `true`, `realizationArena` has the contingent
   existence fact `.ex true` without any explanation, since `realizationReasons`
   requires world `false`. `rootedArena` at `true` has no contingent truth.
   Even `PSRStrength.ReasonIndependent` distinguishes the direct control from
   the rooted and realization controls because in both latter controls
   `.act` and `.ex false` coincide in truth at both worlds, whereas the direct
   control uses the everywhere true law. These are inspection counterexamples
   to the universal gloss, without comparative evidential weight. Restrict
   parity to local contingent-fact coverage and a non-necessitated stop at
   `false`. Existence of a stop in law 8 does not force any particular account
   of that stop. Row 9 has neither choice nor a denial of choice. A personal
   interpretation and an impersonal interpretation are external to this test.

4. **What the rows represent.** Rows 11–12 are `Arena` structures, with no
   `ValueAccount`, realization law, or identification of `.law` with that law
   in either row. The reason relation stipulates what is admitted. Row 11's
   stop is an existence fact, while row 12 uses a separate fact. They are
   structural surrogates, leaving adequacy as explanation open. One can try
   two tied candidates, each inhabited only by its corresponding Boolean
   individual, realizing the world-indexed candidate to recover `bareE`.
   No such interpretation or reason bridge is certified in these rows.
   Correct the note, 8828e960, 9fbbce8d, a3f9e943 and 05917a51. Bare
   `BareValueFoundationAt` has no explanation field. The direct interpretation
   satisfies N2 vacuously, the realization control violates it. N2 targets
   contingent non-existence-fact reasons of existence facts and leaves other
   stops alone. A bearerless stop may lack all reasons. Only these specified
   bare stops have the law as a reason. In 1e0b0b3c, 63f186bf and d47ef17a
   qualify examples by the actual contingency, absence of any necessitating
   reason and relevant existence-reason conditions. A choice by an individual
   need not have that individual's existence as a reason by definition.
   In 5cf6b4b5 the formal gap is aptly stated. Preserve it in 9fbbce8d,
   where the two clauses of `ExerciseOf` by themselves leave ownership open.

5. **No automatic bridge to #312.** Law 5 uses `valueModel`, which admits the
   token `.intrinsic x` by a value membership test. The interpretation attached
   to 6c6191dc gives that tag own-nature content. The new stipulation can
   test the formula but does not transfer an own-nature explanation or justify
   the adequacy of the value explanation. A token must be indexed by some
   being, but neither the particular tag nor the self-index is forced. If no
   value token is used, failure of 608a262d needs a contingent being without
   any substitute reason. This alternative is outside law 5. Scope 8d539b2e,
   e8fee3d0 and the note accordingly. Rows 11–12 establish local
   `ContingentPSR` in the fact language of #755.

6. **Meaning of concrete.** The gloss on 82eeeb3c already differs from the
   adopted reading. The shared resolution of 623ddbf6 explicitly requires a
   bridge from causing to having causal capacity under CONCRETE_AND_ABSTRACT_5
   (2b015a2c). `Profile.concrete` alone supplies no calibration to
   CONCRETE_AND_ABSTRACT_6 (see 2d9807a5 and `EsseIntendedProfile.concreteIsEsse`).
   Row 10 assigns a predicate, with neither calibration. 4ccb319f concludes
   `InAct` at esse and needs a bridge to that predicate. Do not claim falsity
   by meaning, consistency under the calibrated reading, denial of 4ccb319f,
   or conversion to a necessary impersonal root. Law 6 contradicts 82eeeb3c on
   the same predicate. `AbstractEsseSourceAt` requires no existence of the
   source, necessity, value ranking, singularity or lack of agency. Failure
   of 82eeeb3c alone gives no common abstract cause of all actual concreta.
   One nonconcrete cause of only one of two actual concreta suffices for
   failure. Revise ceeaa4a7, 8828e960, 05917a51, note and the relevant argument
   glosses. In 1a37a72a, keep the full input bundle visible for the exclusion.

7. **Derived root.** Law 4 gives a necessary concretum through membership,
   leaving all explanation edges open. Law 7 uses a separate arena and needs
   a reason distinct from the existence fact. Hold the value structure fixed
   and take an arena with no reasons and coherent existence facts. Then the
   necessary member meets 4896e084. To rule this out one must expressly add
   a distinct law fact explaining its existence. Remove the unsupported
   general compatibility claim about every concrete-root premise from the
   note and 05917a51. Keep this bridge open in 4896e084. Clarify in 3f8a0007
   that the exclusion of other reasons still permits a self-reason.

## Reuse and scope

I checked `truth related` for 8828e960 and b19ffd92, searched earlier Lean
declarations, and inspected the changed vocabulary and the sibling results.

- `PurityCriteria.ValueStandardOrder` and `EndRealizationOrder` near da9f2d3c
  are scenario-indexed rankings. `ValueAccount` adds a world-invariant ranking,
  realization and population membership on an `Ontic`. The unregistered
  `noBestSelectionAgainstFavouring` in that Solution is explicitly invoked in
  `realizedAgainstOrder`. Exclusive realization adds the nonrealization clause.
- `PSRStrength.Necessitating` (0f3d25c7, 9d1bdcc3) quantifies over all reason
  edges. Here `NecessitatesAt` tests one pair, N1 one witness per contingent
  existence fact. Both inductions call `failure_transport`. The new arena
  specializes the existing one to a profile without conjuncts.
- `BruteContingencyParity.UnnecessitatedAre` and
  `wellFoundedLeavesUnexplained` (a1056aab) respectively enumerate truths on
  a fixed empty-being model and give a truth with no reason. The new stop
  requires contingency and allows non-necessitating reasons. The distinction
  by an existence fact among those reasons and the `CausesIn` premise in N2
  do further work. `StoppingPoints.Terminal` (0b57c4fd) is directly applied
  at an existence fact, with no independent evidence for 4896e084.
- The model of #312 and the local token laws in 4c79358e and 7bf9cb77 supply
  the formulas in law 5. A new interpretation alone does not establish a
  premise of those arguments. The additions to 1da63c28 and 74ccef79 use a
  distinct exercise declaration. No transmission bridge follows.

I did not find a reason to reject the producer theorem or finite omission
patterns at their stated formal scope. The requested repairs concern
interpretation, prose, sense descriptions and warrant. No new theorem is
necessary if the stronger claims are withdrawn.

---

# Re-check of 56b64613c against 4d11610a9

**REPAIR, two local qualifications.** I checked the changed descriptions,
spec, draft handoff, records, attempt and note against the same Lean declarations.
The theorem files are unchanged. The text now distinguishes a tie from strict
improvability everywhere, accounts for overlap of the realization laws and
withdraws the claim that law 3 uses a threshold. The producer's target, local
comparison, supplied concrete predicate, role of the distinct-law-fact premise
and difference between #312 and #755 are properly bounded in the revised
argument and assessment. The controls support the stated conditional
conclusion and leave ownership, adequacy of the law as a reason and choice open.

- In “Matched comparison”, line 114, “A fact without reasons also meets this
  test” drops contingency. For instance `.law` in `directArena` has no reasons
  but holds everywhere. Say “A contingent truth without reasons”.
- In “Earlier findings used”, line 164, the residual “shows that X1 satisfies
  it” is broader than the test at lines 67–74. Confine the claim to the
  formula of 608a262d in the stipulated `valueModel` under permissive
  realization and existence through realization. BareValueFoundationAt
  alone does not determine a reason relation.
- Editorially, “form 1” at line 173 lost its numbered antecedent. Name
  the abstract cause proposal ceeaa4a7.

---

# Delta review of 25c54bbb5 against 56b64613c

**ACCEPT at the qualified scope.** The note now requires contingency for the
reasonless stop, limits the formula test to the specified token interpretation
under both hypotheses and names the abstract cause proposal. Those are the
only changes in the delta. No unresolved consequential finding remains for
this X1 draft. Acceptance does not establish a contested premise, decide the
personal interpretation or extend to later results.


---
pr: pending
title: Value selection and necessary concreta
kind: full
reviewed: 554d37739 challenge against 25c54bbb5, f6c8a44e1 re-check
reviewer: independent semantic challenger, GPT-6
verdict: ACCEPT (re-check)
repairs: f6c8a44e1 qualified the exchange obstruction and the symmetry action, re-checked
records: 14cebbe4, 1e19b6bc, b216b16f, 20cb08ea, 49d330b6, 578df098, fb2e89e1, 1a11d24e, c49d983e, 2ef12082, 2fbecff1, 7fd2415a, bc9351ac, 2bdbb30e, 3853f342, 72b709be, ac744eb8, b29544e1, ee77f0af
---

# Independent semantic challenge of ValueSelection

I inspected the changes at `554d37739` against `25c54bbb5`, including both
Lean theorem statements and proofs, the batch spec, records, attempt and note.
This is a semantic challenge. I did not rebuild the code. I retained the earlier
X1 review's distinction between the ranking and reasons for its realization.

## Repairs

1. **P1, missing hypotheses of the obstruction.** The last claim of b216b16f
   says that exchange of the only two maximal candidates rules out exclusive
   invariant realization. Keep REALIZATION_LAW_2 and the inhabited world
   domain explicit. For instance, empty realization is exclusive and invariant
   on the very first ranking. It fails the existence clause of REALIZATION_LAW_2
   on the two-world domain. On an empty world type even the permissive law is
   vacuous. The general certificate has the precise `W → False` conclusion.
   In 14cebbe4 and 1a11d24e and the spec, qualify the exchange claim as
   applying in the first two-world control or on nonempty world domains.
   Include the requirement that the exchange preserve the ranking. The
   paraphrase of 2bdbb30e already describes the general condition properly.

2. **P1, carrier and identity.** At lines 21–22 of the note a symmetry is said
   to change individual identities. It acts only on candidate type X. Neither
   the individuals B nor their identity relation are transformed. A symmetry
   can send a candidate to one with different inhabitants. For example, the
   exchange takes c to d, each containing a different rigid Boolean individual.
   Describe this directly. In the model discussion clarify that the examples
   classify every individual as concrete by stipulation, with existence varying
   separately. The test leaves calibration to CONCRETE_AND_ABSTRACT_6 open
   as required by 623ddbf6. The link to 1b8baf77 supplies the parameter
   convention, not a proof of actual existence from 3853f342.

No new Lean content is needed to address these findings.

## Conditional support and challenge to the positive premise

7fd2415a supplies exactly the five inputs of 1e19b6bc. REALIZATION_LAW_2
(72b709be) gives a realized candidate at each world and excludes dominated
choices. Exclusive realization (ee77f0af) and closure under order symmetries
(ac744eb8) fix that candidate under each symmetry. This works even when no
order axioms hold. Restricting to those fixed maximal candidates preserves
realization and existence through realization (b29544e1). The individual
supplied by 3853f342 therefore exists everywhere, giving b19ffd92 at the
selected world for arbitrary grounds. No witness of divine attributes or of
underivedness is obtained. With no fixed maximal candidates the membership
clause alone would be vacuous. The other inputs at the supplied world ensure
there is one. In the isolatedZ control the sole fixed maximal candidate is z,
with both members. The exchange moves c and d, both maximal with disjoint
populations. Thus the stated assumptions are jointly satisfiable in this
encoding, even where requiring membership in all maximal candidates fails.

## Negative results and comparison

bc9351ac tests b19ffd92 and 8828e960 through 14cebbe4. The example
`isolatedD` fixes c and d under every automorphism. Candidate c alone
outranks anything, while d is isolated. Their populations are disjoint.
Changing realizes c then d, constantC realizes c twice. The pair agrees at
world false on actual realization and existence. The comparison keeps ranking,
membership, concrete predicate and universal accessibility fixed. It changes
realization and existence at true, exactly as existence through realization
requires. Changing realizes the bare rival, constantC has a necessary
concretum. Neither comparison supplies a reason for assuming common
membership. The actual ranking with the c/d exchange also supports both
assignments if invariance is dropped. It supplies the same ranking for
`rational` and `goodGeneral` by definition, with no encoded agency.
The verdict is appropriately limited to identical selection constraints.
A permissive eligibility rule need not settle the outcome. A ranking-based
unique choice would require the neutrality premise to justify the symmetry
test. No logical universal identification of these proposals follows.

## Reuse and senses

I used `truth related 8828e960`, searched earlier Lean declarations and
compared these modules and results.

- 20cb08ea and fb2e89e1 register existing X1 declarations, without redefining
  them. The proof uses `valueNecessitated` from the Solution behind af35091a
  on the fixed maximal subtype. The new witness need only belong to maxima
  fixed by all automorphisms. `DerivedRootValueFoundation` instead requires
  membership in every maximum under its two laws. No overall weakening of the
  full premise bundle is implied.
- 49d330b6 concerns closure of realization under rank automorphisms. The
  near neighbour `RankingRespectsDescriptionSymmetries` in 28f1b4f2 is about
  closure of the ranking under symmetries of a description. 578df098 adds
  undominated status and pointwise fixation under every rank automorphism.
  `unique_closed_fixed` from FixedPointSelection is actually used. Prior
  instances include induction selection (6cf4fc73) and path relocation
  (aaeed827), with different carriers and predicates.
- The model uses the comparison and profile definitions behind da0125fd and
  the existing exchange from ImitabilityPlurality. It assigns different
  population memberships and realization functions over the X1 frame. The
  two stipulated rankings test cases where there are two fixed maxima or a
  single fixed maximum among several maxima. These are additional controls.
  There is no crossing between realization senses. No new source attribution
  or independent explanatory warrant is claimed.

---

# Re-check of f6c8a44e1 against 554d37739

**ACCEPT at this scope.** I checked the five changed files. The attempt now
states the permissive law, exclusivity, invariance and nonempty world domain,
and identifies the empty-realization case. The argument, inference and spec
limit the exchange claim to symmetries and a nonempty domain. The note
explains the empty cases, fixes the membership table and individual
identities, and identifies the supplied predicate used to classify the roster.
The Lean and example definitions are unchanged. No consequential findings
remain in this comparison. The open premises and the question whether
realization has any particular explanation remain open.


---
pr: pending
title: Contributor deletion and borrowing at a selected self-edge
kind: full
reviewed: 84e8541cf challenge against ca2ae0d42, including proof revision 3dbe5cd22, 09686c9ea delta
reviewer: independent semantic challenger, GPT-6
verdict: ACCEPT (qualified, delta at 09686c9ea)
repairs: P2 definition links added and reviewed at 09686c9ea.
records: 274d507b, f8290c6f, d1648565, 3a00d57f, e2be983e, 2e46d663, 12e18fcc, 802dca78, 2799c3f0, 644408d9, bbd2b2b9
---

# Independent semantic challenge of exercise contribution and ground (#2316)

I accept the qualified conclusions at `84e8541cf`. I reviewed the diff,
the Challenge and Solution, the definitions and disambiguations, the spec,
d1648565 and its linked assessment. I inspected the earlier findings on
e25ee66e and d1648565 in reviews #2330, #2338 and #2387. Their cautions
about consistency, source matching and the scope of the control survive.
This was a semantic review. Build, binding, Comparator and NanoDa are separate.

## Consequence and scope

For 12e18fcc (f8290c6f, e2be983e), `borrowsOfContributorLoss` proves
e25ee66e at each selected self-edge of a concrete individual necessary
relative to w (NECESSARY_2, 38b92bb6) and existing at the edge's world v.
The quantification over v does not require that v be accessible from w.
The proof needs all of the following inputs.

- 0f2d357f matches the selected source to the other-fact label of an
  occurring exercise at v of that very bearer. The types allow label
  collisions. No uniqueness of acts or truth of fact labels is inferred.
- 2799c3f0 requires contributor supply for each occurring exercise whose
  bearer exists at its assigned world and loss of that supply after
  deleting records using the bearer's positive existence as contributor.
  The stops remain unchanged. `ProductiveDeletion.pathOfLoss` yields a
  nonempty supplied path beginning at the singleton label in the cut.
- 644408d9 exports each supplied contributor step at each world to a
  derivable weak partial ground. PLG weak transitivity composes these
  into the required return at v. This route neither demands nor proves
  the strict contribution f5d8fdb2 or consistency 53e14bb5. Both remain
  required to apply 88cd2e74 for 7ff89ef4.

The two supply readings are identifiable. c9d479bb and ff8bf1d7 give
contributor supply and the record fields. aa8a8cd7 gives CLOSURE_2 via
`allMembers`. e21a82a2 separates the three fact tags. The resolution
23dd6f32 explicitly extends the PLG reading to the weak sequents used
here (df5284cb), keeping them distinct from the present-support parameter
and from strict partial ground (5d9a94e0). There is no inferred passage
from a causal record to constitutive explanation without the open export.

## Matched controls and the competing reading

802dca78 (274d507b, 3a00d57f) proves bbd2b2b9 with `roleControls`.
The unit profile has an existing necessary bearer with a selected
self-edge and an occurring exercise. Neither self-edge conditional is
vacuous. The sole stop is the essential label, which supplies the
positive label through the first record. Both versions use both labels
as members of the exercise record. All-member deletion discards that
record in both. Contributor deletion discards it only in the contributor
row. In the enabler row the essential label supplies the remaining
contributor requirement. These are supply verdicts about records.
The cuts do not remove the bearer or cause a change in its occurrence.

The presentations differ as disclosed. The contributor presentation
contains the weak return itself and a strict full ground of existence
from the essential label. The enabler presentation contains a
strict full ground from the exercise label and a weak partial ground
of that label from the essential label. Rank one for positive existence
and zero otherwise rules out the weak return there. Both presentations
export supplied contributors. Thus identical all-member loss can accompany
either verdict even with export. This does not isolate a causal effect of
role assignment on a fixed presentation. Adding strict contribution and
consistency to the contributor row while keeping its self-edge and return
would contradict 88cd2e74. The control does not claim that combination.

The assessment correctly distinguishes state transitions of a running
counter from supply of the counter's existence. Each interpretation must
justify the role assigned before deletion. The claimed parity concerns
all-member loss. The enabler case does not itself model the constitution
of a bearer by a process, and the note leaves that application open.
The separate essential-source control f6c30939 remains a reason to test
source matching rather than assume it. No defeat of a worldview follows.

## Reuse

`truth related e25ee66e` and `truth context 12e18fcc` identify the
priority and full-ground routes c762879f and 97f36b71. Both share the
source match. Neither tests loss on fact-labelled contributor records.
`ProductiveDeletion.CoveredLosses` and 63dccec0 use event ownership
and coherence of exercised groups. The present loss premise selects the
singleton positive label at the token's assigned world. It uses the
earlier Lean helper `pathOfLoss` directly. The nearest path export,
`BorrowedFullGround.weakPartial_of_suppliedPath`, concerns all members
of initial full-sequent records. The new export covers independent
contributor records and is an explicit hypothesis. The controls compose
08febbbd and f6c30939 with the existing rank soundness helper from
the module of fbc592d0. The earlier controls lack this matched role cut.

## P2 definition links

2799c3f0 uses `m.ontic.ExistsAt v a` explicitly. Add its existing sense
definition f1457903 (WORLD_RELATIVE_EXISTENCE_METAPHYSICAL_ESSE_NECESSITY_7,
6f1d1395). The same link would clarify the present bearer in bbd2b2b9.
The distinction between world-relative existence and a positive fact
label is already clear in the proof. This is a coverage finding.

Update the assessment review metadata on integration to identify the
reviewed revision. I found no P1 or further required semantic repair.

---

# Delta review of 09686c9ea against 84e8541cf

**ACCEPT at the qualified scope.** The added f1457903 links in 2799c3f0
and bbd2b2b9 resolve the P2 finding. Both now link the appropriate
disambiguation 6f1d1395 and the spec and argument records agree.
The revised summary and blocker in d1648565 preserve the direction of
weak partial grounding, distinguish the initial full-ground records and
retain the constitutive rival. Its assessment records the earlier review
at the right revision. No Lean declaration, premise or conclusion changed.
No consequential finding remains for this scope.
---
pr: pending
title: Equal lower sets and the exclusion of contingent existence
kind: full
reviewed: 5a0f1a809 challenge against 085dbf23c, d8974a1d6 re-check
reviewer: independent semantic challenger, GPT-6
verdict: ACCEPT (re-check)
repairs: d8974a1d6 clarified the matched population and scope, and added a re-checked application to the producer input
records: 642587c8, be8273b5, 571e8353, ceda2436, 0857a6c8, e1a964af, 62095162, d4f32fad, 2a2ba3d3, 78808cbd, c38e3d06, c5c584d0
---

# Independent semantic challenge of the Maxima continuation

I reviewed `085dbf23c..5a0f1a809` with the earlier ValueSelection results held
fixed. I read the Lean definitions, Challenge, Solution, spec, records and added
note section. I did not rebuild the code or review later work here.

## Scope repairs

1. **P1, model carriers.** Lines 148–149 of the note say the first model
   leaves the individual roster and world domain distinct. Both carriers are
   literally Bool. What the model distinguishes is the roster from its
   population at the selected world. The individual true is never present
   under constantC. In the spec and 642587c8/e1a964af qualify the last
   sentence correspondingly. Every individual **present somewhere** exists
   at every world. No input makes every roster member present.

2. **P1, which premises are incompatible.** At lines 174–177 the wording can
   attribute the incompatibility with a contingent individual to the necessary
   individual itself. The earlier rooted control in af35091a has both a
   necessary and a contingent individual. It is the full equal-lower-sets,
   permissive, exclusive, invariant and existence-through-realization bundle
   that excludes contingency. Make the match with c94b5446 in line 141 and
   62095162 explicit. Using the same Ontic fixes ExistsAt as well as access.
   Sharing the Kripke frame alone permits the changing and constant worlds
   of bc9351ac to differ over which individual exists.

3. **Scope clarifications.** At lines 134–135 the proof of 78808cbd constructs
   a comparison-preserving exchange inside the private uniqueMaximum proof
   for a realized candidate and another undominated candidate. It does not
   export a separate general exchange theorem. Attribute this to the proof
   step. Read the single-scale claim in c38e3d06 and 571e8353 with exactly
   the note's criterion. The codomain is linearly ordered and strict
   comparison is equivalent to strict inequality of scores. An arbitrary
   partially ordered scale does not suffice.

These are interpretation and description repairs. The conditional implications
stand without changing the existing proofs.

## Positive case and competing account

The operative order assumption c5c584d0 compares only the sets of candidates
outranked by undominated candidates. Negative transitivity in the displayed
positive disjunctive form suffices, and so does the exact score criterion.
The proof of 78808cbd checks both sufficient conditions. For the realized
candidate, variant exchanges preserve incoming comparisons because all
are false, and outgoing comparisons by c5c584d0. The earlier selection
result forces the realized candidate to be fixed by that exchange. It is
therefore identical to any undominated candidate. When a world is supplied,
REALIZATION_LAW_2 ensures the realized candidate exists. If there are no
worlds, the universal persistence claim is vacuous. Existence through
realization gives persistence, hence no ContingentAt witness. This defeats
8828e960 for every supplied classification under the stated assumptions.
No rule about variation of all facts or acts is licensed.

The changing isolatedD control has two fixed maxima disagreeing on z and
satisfies the other premises with bare X1. Candidate c outranks z, d does
not. Conversely, in the earlier two-score example exchanging c and d
preserves the comparison and moves either possible realized candidate.
An eligibility rule may permit either even though selection of just one
fails outcome invariance. A personal interpretation has the same options
on these assumptions. Nothing supplies an agent, an intention, or a reason
to demand invariance from just one side.

The positive control under `better .cBetter` satisfies the five selection
conditions and exhibits one present individual and another absent. The
certificate leaves the concrete predicate unspecified in that control.
The separate theorem 2a2ba3d3 uses 56f68b40 with CONCRETE_AND_ABSTRACT_6
explicitly instantiated by HasEsseInRe, namely InAct at esse. It keeps the
same individual through membership, giving 3853f342. Application to
7fd2415a requires that same account and predicate throughout. This gives
conditional support for b19ffd92 with the selection dependencies shared,
without establishing that actual populations meet those requirements.

## Reuse review

I ran `truth related c5c584d0` and searched for matching order, swap and
maximality laws. The nearest prior result bc9351ac fixes realized candidates
under supplied relation automorphisms. Here ceda2436 gives a comparison
condition from which the required exchange automorphism can be built.
The Solution invokes selectionCertificate both for fixation and for the
changing control. The earlier af35091a categorical law also excludes
contingent existence but posits realization exactly at strict bests.
Here the permissive law is used throughout. Its conclusion about a member
of all undominated candidates underlies 7fd2415a, while be8273b5
derives membership at every fixed maximum from the populated witness.
The earlier GoodFavouring table da0125fd supplies the ranking definition
through the imports. The model tests realization and population under that
ranking. No new attribution, formal premise acceptance or independent
metaphysical evidence follows from these examples.

---

# Re-check of d8974a1d6 against 5a0f1a809

**ACCEPT at this scope.** I checked the seven-file delta including the
worked application. The comparison now distinguishes the roster from its
population, preserves both access and existence across the relevant uses,
and states the exact score criterion. The persistence implication is
qualified by existence somewhere. The stated conflict is with the full
selection bundle, and the exchange is correctly identified as a proof step.

The added `excludesProducerInput` in the same Solution instantiates the
earlier persistence result with `m.ontic`. The arena `arenaOn` uses that
same Ontic. A witness to ef6ba28b gives an existence fact at w and its
failure at some accessible v. Coherence dfee0762 gives existence at w,
persistence gives existence at v, and coherence in the other direction gives
the same existence fact at v. The displayed hypotheses suffice without
factivity, producer or well-foundedness requirements. This use does not
assert an incompatibility merely from the presence of a necessary
individual or eliminate a permissive account that declines invariance.
The note identifies this as a worked Lean application beyond the unchanged
certificate statement. No unresolved consequential finding remains here.
