# The experience machine and "desirable insofar as perfect" (2026-11-28)

Exhibit-map lane 2, repaired after the independent challenge of `42254068a`. The
thought experiment is used as a concrete test of the principles behind ST I q.5
a.1's second premise, STMT-DESIRABLE-INSOFAR-AS-PERFECT (`060e7a1a`, Lean
`DesirableInsofarAsPerfectReading`). That premise feeds argument `a5a50fe3`, which
concludes STMT-GOODNESS-IS-ACTUALITY (`00e962ae`) on the designated stage-2 routes.
It is open and reaches the root, but it is a leaf of no computed route, because
`00e962ae` is closed by another argument (`f2ad40c3`). Before this batch it had no
recorded rival and no argument.

All formulations here are analyst formulations with attribution deferred. The
thought experiment and the literature below are **unread leads**: nothing in this
note quotes or attributes them.

Records:

- spec `specs/experience-machine-desirability.toml`;
- vocabulary `TruthCore.Ethics.ExperienceMachine`;
- results `TruthCore.Results.Ethics.ExperienceMachine`;
- DISAMB "Desirable in a respect" (`b7c917bd`, DESIRABLE_1–3);
- the attempt "Experience machine as a test of desirable-insofar-as-perfect"
  (`29a7258c`).

## Encoding

The bearers of q.5's `DesirableIn`/`PerfectIn` are lives, that is, a person living a
life. A perfection of the life is then a perfection of the same bearer whose
desirability is assessed. This holds by typing: every definition is generic in a type
of bearers, and the case instantiates it with lives.

Three parameters are new, each with a primitive definition record:

- `experience : Being → Profile`: the experiential profile, "how the life is from
  the inside".
- `BetterFor : Being → Being → Prop`: "better for its subject", a person-level
  prudential comparison. That a stay-out *choice* reports this comparison, and not
  an all-things-considered preference, is an OPEN step carried by the verdict, not
  by the definition.
- The rival, **experientialism about desirability**
  (`ExperientialismReading experience DesirableIn`, statement `202c82fb`). It is
  encoded as Mathlib's `Function.FactorsThrough`: the map `x ↦ DesirableIn x`
  factors through the profile. `experientialism_iff_factor` gives its positive
  form: some valuation of profiles fixes desirability in every respect. Hedonism
  proper, on which only pleasantness counts, is one such valuation.

### Two experientialisms (challenge P1-1)

The experience requirement of the welfare literature (unread leads: Sumner; Crisp) is
about `BetterFor`. It is recorded separately as **welfare experientialism**
(`WelfareExperientialismReading`): no life is better for its subject than another with
the same profile. It does not imply the recorded rival:

- It yields the rival only through the OPEN converse transfer "same-profile lives
  differing in a DESIRABLE_1 respect differ in betterness" (comparison conjunct 11).
  Conjunct 11 is a re-presentation: with betterness existentially closed (take the
  empty relation), welfare experientialism plus the converse transfer is equivalent
  to the rival, so the converse transfer can carry the rival's whole content. The
  welfare warrant transfers only for a fixed, actual prudential betterness relation.
- On its own it is jointly satisfiable with q.5's biconditional, the case facts and
  the bridge (controls row 8).
- It conflicts with q.5 and the case only through respect dominance (conjunct 10).
- It is refuted by same experience and the verdict, with no bridge (conjunct 9).

The warrant cited for the rival at the DesirableIn placement is Mill,
*Utilitarianism* ch. 4 ("desirable as an end"), an unread lead.

### Senses of "desirable" (challenge P1-4)

DISAMB `b7c917bd` records three senses, each with its own Lean structure:

- DESIRABLE_1: a bare per-respect parameter. This is what q.5's `DesirableIn` is in
  Lean.
- DESIRABLE_2: "as having the perfection", the gloss of DEF-DESIRABLE-IN-A-PERFECTION
  read as a presupposition.
- DESIRABLE_3: desirable for the bearer, the respects that ground betterness for a
  subject.

The experientialism statements, the halves and the generic conjuncts use
DESIRABLE_1. The same-profile bridge is the explicit passage from DESIRABLE_3 to
DESIRABLE_1, listed as a sense bridge of the refutation.

No theorem yet takes the three structures (conjunct 13 states the presupposition
as an explicit hypothesis), so the sense separation is nominal: equivocation is not
yet a type error. DESIRABLE_3's `grounds` field is the all-pairs bridge, so that sense
excludes betterness by degree within a shared respect; only the restricted bridge
`0f73882f` is used.

Whose appetite is meant: q.5's *omnia appetunt suam perfectionem* includes the
natural appetite of non-cognitive things. DESIRABLE_3 is the conscious subject's own
good. No record identifies the two beyond the bridge.

### Lean search

Before adding vocabulary, lean-explore and LeanSearch returned
`Function.FactorsThrough` and `Function.factorsThrough_iff`
(`Mathlib.Logic.Function.Basic`); both are used. No Mathlib notion was found for
respect dominance or for betterness-for-a-subject. The strength comparisons reuse
`TruthCore.Logic.StrengthComparison`.

## Results and re-presentation probes

| Result | Theorem | Kind | Probe outcome |
|---|---|---|---|
| Experientialism about DESIRABLE_1 fails, from the stay-out verdict (argument `948b97b0`, result `39364840`) | `experientialismFailsFromStayOut`: `SameExperience e r m → StayOutVerdict B r m → SameProfileBetterRequiresRespectDifference e B D → ExperientialismFails e D` | Declared near-transcription (instantiation). It `refutes` the rival, with a sense bridge DESIRABLE_3 → DESIRABLE_1 through `0f73882f`. | **The equivalence holds** (comparison conjunct 8): `(∃ r m B, Same ∧ Verdict ∧ Bridge) ↔ ExperientialismFails e D`. The verdict with the bridge is exactly a counterexample. The result closes nothing, and the refutation does not count. |
| Comparison (argument `19b4aafd`, result `c7ace51f`) | `ExperienceMachineComparison`, premise-free, 14 conjuncts | `tests` 060e7a1a, the rival, welfare experientialism, the converse transfer, the pinned verdict and argument `a5a50fe3` | Premise-free; it closes only its own conclusion. Conjunct 2 is near-definitional, because the biconditional identifies desirability with perfection. |
| Joint models and controls (argument `00e2d085`, result `0a48ac7e`) | `ExperienceMachineControls`, 8 rows on a finite carrier | `tests` 060e7a1a, the refutation and the pinned verdict | Premise-free and nonvacuous: `Has` holds for 7 of the 12 life–good pairs, and every desirability relation is partial. In rows 1–5 and 7, betterness is strict respect dominance, so the transfer statements hold there by construction. In rows 2 and 3 the verdict's failure replays conjunct 5. |
| Forward and backward halves (results `68d2ed4e`, `4276866b`) | `perfectMakesDesirableOfInsofar`, `desirableOnlyIfPerfectOfInsofar` | Declared transcriptions (instantiation), registered with `strengthens` | Each is one direction of the biconditional. They close nothing while 060e7a1a is open. |
| Exact differences (results `af8859a4`, `aa54797d`) | `forwardExactDifference`, `backwardExactDifference` | `strength_comparison` certificates | The delta judgment is recorded on both comparisons: each delta is the converse of the other half, and it is accepted as non-degenerate. |

`a5a50fe3` now records `strong_version_needed` for 060e7a1a. Conjunct 14 certifies
the reason on the bare-parameter reading DESIRABLE_1: with either half in place of
the biconditional, the argument's other two premises do not entail goodness as
actuality. Under DESIRABLE_2 the forward half together with the as-having
presupposition suffices (conjunct 13), a weaker sufficient premise set worth
recording as a conditional support option. Cross-lane edits to lane A records:
this reason, and links from 060e7a1a and a5a50fe3 to DISAMB `b7c917bd`.

## What the case does and does not show

Write q.5's biconditional as F ∧ B. F is "perfect ⇒ DESIRABLE_1" (`7391aaac`). B is
"DESIRABLE_1 ⇒ perfect" (`9c2cd0fb`).

1. **Contrariety.** Suppose the case facts hold of two bearers in the domain: they
   share a profile, and the real life is perfect in every respect the machine life
   is, plus achievement. Then q.5's biconditional and experientialism about
   desirability are not jointly true (conjunct 3).
   - If both theses are read as necessary, ranging over possible lives, the
     possibility of the case makes them contraries. The Lean conjunct itself is
     non-modal.
   - This holds only for the DesirableIn-level rival. Welfare experientialism meets
     q.5 only through respect dominance.
2. **Experientialism and each half (DESIRABLE_1 only).**
   - With the case, F plus experientialism forces a violation of B at the machine
     life, and B plus experientialism forces a violation of F at the real life
     (conjunct 7).
   - Each half alone is jointly satisfiable with experientialism and the case: row 2
     for B, row 3 for F. Row 3 is a formal interpretation, not a recorded position.
   - Under DESIRABLE_2 this changes. With the perfect-in-act premise, B follows
     (conjunct 13), so experientialism, F and the case are inconsistent. Row 3
     violates DESIRABLE_2's presupposition at the machine life.
3. **The verdict does not pin a respect (challenge P1-3).**
   - The stay-out verdict with the bridge yields only some unspecified respect in
     which same-profile lives differ. That is exactly `ExperientialismFails`
     (conjunct 8).
   - Row 7 shows the verdict and the bridge holding while the only respect of
     difference is pleasure, which both lives have. There the pinned verdict and both
     halves fail.
   - The **pinned** verdict, "real desirable in achievement, machine not", is
     therefore recorded as a separate OPEN input. Given the case's perfection facts it
     is exactly one instance of F at the real life and one instance of B at the
     machine life (conjunct 12).
4. **The verdict entails neither half.** The stay-out verdict holds in row 1 (F ∧ B),
   in row 4 (F ∧ ¬B, disjunctive partial experientialism) and in row 5 (B ∧ ¬F, the
   joint-necessity hybrid). This is a fact about entailment only. These models do not
   measure whether the verdict *confirms* either universal claim.

**Direction finding (revised).** As encoded, the verdict supports only the negation
of experientialism about desirability: some same-profile lives differ in desirability
in some respect. It carries no information about which respect, or about whether a
perfection grounds the difference. The claim "real perfection makes desirable" needs
the pinned verdict as an extra open input, and that input instantiates both halves
symmetrically. The earlier wording "evidence for one direction only" is withdrawn.

## Verdict/principle table (finite carrier)

| Row | Account | F | B | Experientialism | Stay-out verdict |
|---|---|---|---|---|---|
| 1 | desirability = possession (q.5 biconditional) | holds | holds | fails | holds |
| 2 | hedonism, pleasure only as presented | fails | holds | holds | fails |
| 3 | profile valuation (formal interpretation) | holds | fails | holds | fails |
| 4 | disjunctive partial experientialism | holds | fails | fails | holds |
| 5 | joint-necessity hybrid (had and presented) | fails | holds | fails | holds |
| 7 | unpinned respect | fails | fails | fails | holds |

The last column records only the certified `StayOutVerdict` or its negation.
Indifference between the lives is not certified.

## The transfer bridge (explicit, OPEN)

The bridge is STMT `0f73882f`, `SameProfileBetterRequiresRespectDifference`:

- **Content.** If one of two same-profile lives is better for its subject, there is a
  respect that is DESIRABLE_1 in the better one and not in the other.
- **Restriction (challenge P2-2).** It covers same-profile pairs only. That is the
  weakest form the refutation uses. The universal form would also be rejected on
  grounds unrelated to the machine.
- **Residual exclusion.** It leaves out betterness by degree within a respect that
  both same-profile lives share. Next test 2 addresses this.

Two other transfer statements appear. The converse transfer for same-profile lives is
the bridge by which welfare experientialism would yield the recorded rival. Respect
dominance is used only inside the comparison.

Positive warrant offered for the bridge: in q.5 a.1, *omnia appetunt suam
perfectionem* speaks of each thing's appetite for its own perfection. Read for
conscious subjects, that favours DESIRABLE_3. This is analyst interpretation, not
checked against q.5 a.1 ad 1–3 or q.6 a.1.

## Objections to the verdict (recorded as `attacks` on `2c6ab1a6`)

1. **Non-prudential values** (the experientialist's strongest reply).
   - Target: the verdict's step from choice to betterness for the subject.
   - Mechanism: the stay-out choice can be fixed by values that are not the chooser's
     welfare.
   - Justification: the general distinction between what a person prefers and what
     is good for that person.
   - Unread leads: Crisp, Sumner, Silverstein.
2. **Status-quo bias / reversed machine.**
   - Target: the verdict.
   - Mechanism: the preference may track the default rather than the value of
     reality.
   - Unread leads: De Brigard 2010; Weijers 2014.
   - Effect: it undercuts the verdict. It does not rebut q.5 and gives no evidence for
     experientialism.

**Equal footing.** Both objections and the verdict itself are unread prima facie data.
Neither is weighed against the other, and the case alone yields no ranking of
hedonism against perfectionism.

**The rival's price.** It must reject the verdict, reject the bridge, or deny the
same-profile stipulation (for example by individuating profiles by content).
`experientialism_iff_factor` is a reformulation, not warrant.

## Provisional assessment and closure hazard

The case adds four things:

- a recorded positive rival at the DesirableIn placement, kept distinct from welfare
  experientialism;
- a near-definitional price for combining that rival with q.5;
- a conditional refutation that is honestly a re-presentation;
- the separation of the pinned verdict from the encoded verdict.

It adds no warrant for either half beyond what an extra pinned input would supply. It
does not touch STMT-GOOD-IS-DESIRABLE (`ff35f485`).

**Closure hazard.** While `202c82fb` is the only alternative recorded against
060e7a1a, a counted refutation would make 060e7a1a defended under rule (c), even
though the verdict entails neither half. The refutation's relation note (`095eabe0`)
records this. Before any such refutation could count, two rivals should be recorded
once their warrant is read: the disjunctive partial view (against B) and the
joint-necessity hybrid (against F).

## BLESSED_2 (secondary)

`DISAMB 70f4f510` reads BLESSED_2 as perfect intellectual being in act in
understanding: beatitude as an operation on what is, not a felt state. The controls
give a narrow formal analogue. A desirability that tracks actual possession (row 1)
separates two lives whose inner course is identical. So a beatitude defined by
operation on the real is not fixed by the experiential profile, while one defined by
its felt state would be (rows 2 and 3).

This does not decide between Thomist beatitude (in the intellect) and Scotist
beatitude (in the will's enjoyment). Both locate beatitude in an operation on the
real good, and the machine varies the reality of the object, not the power. No
BLESSED record changes.

## Next tests

1. Read the De Brigard and Weijers data and the non-prudential-values literature
   before any change to the verdict's standing.
2. A degree-valued bridge (a Mathlib order on desirability), which would remove the
   residual exclusion.
3. Once their warrant is read, record two rivals: the joint-necessity hybrid against
   F (unread lead: Parfit, *Reasons and Persons* App. I), and the disjunctive partial
   view against B.
4. An argument for the pinned verdict that does not go through the person-level
   choice, or a reason to read q.5's desirability as DESIRABLE_2 (which would give
   B).
