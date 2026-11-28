# The Chinese room and the immaterial-intellect rival

Lane 4 of the 2026-11-28 thought-experiment campaign (owner direction: classic
thought experiments as tests of implicit principles, traced into the case).
Analyst formulations, attribution deferred. Searle, Cole, Block, the
Churchlands, Millikan and Papineau are navigation leads only; no source was
materialized. ST I q.14 a.1, a.4, a.7 and q.75–76 are unread leads here except
where an existing record already reports them read
(`docs/immaterial-intellect-reception.md`).

Spec `specs/chinese-room-understanding.toml`; vocabulary
`TruthCore.Alternatives.ChineseRoom`; results
`TruthCore.Results.Alternatives.ChineseRoom`.

## Target and question

The root-path premise is `0bdb0436` STMT-INTELLECT-FOLLOWS-GRADE-OF-IMMATERIALITY
(intellect, the capacity-level `HasIntellect`, is closed upward along grades of
immateriality), a premise of argument `2754fc54` for `180f5ad2`
STMT-IMMATERIAL-IS-INTELLECTUAL. The recorded rival `5b8f638c` (whatever has
intellect is a matter-form composite, and something is altogether immaterial)
names "material organization" as its replacement account but gives no
mechanism. The question: split that account into positive mechanisms, test one
with the Chinese room, and state what each needs to deny `0bdb0436`.

## Fixed meanings

- **Program** (DEF `ec66dff1`): Mathlib's `DFA` on a state type of its own. A
  question-answering rulebook is represented by the recognizer of the
  transcripts it treats as correct (the standard encoding of a transducer as a
  recognizer of input/output pairs; Mathlib has no Mealy machine).
- **SAME_FORMAL_STRUCTURE** (DISAMB `0dfbd449`): _1 same program, isomorphic
  transition structures by `DFA.reindex`; _2 same behaviour, the same accepted
  transcripts. `sameProgram_sameBehaviour` proves _1 ⇒ _2 from Mathlib's
  `DFA.accepts_reindex`; `behaviour_not_program` (controls conjunct 1) shows the
  converse fails. Supervenience on behaviour (the Turing-test variant) is
  therefore strictly stronger than supervenience on program
  (`behaviourFixes_programFixes`).
- **UNDERSTANDING** (DISAMB `bc22fb73`): _1 intrinsic understanding of a
  content by the bearer itself (the sense of DEF-UNDERSTANDS); _2 behavioural
  competence; _3 derived intentionality (symbols about a content because some
  understander takes them so). Every thesis and case fact below uses _1. The
  man has _2 by construction, and his symbols have _3. The disambiguation also
  records that teleosemantic content is an account of _1, not a fourth sense, and
  that HAS_INTELLECT_1 (the case's capacity predicate) is a different term:
  nothing in this batch derives one from the other.
- **Frame** (DEF `73eb4475`): per bearer, its whole-bearer program `org`, its
  intrinsic causal-power profile `power`, its etiological consumer-function
  profile `func`, a primitive realization relation `realizedIn`, and
  `Understands`. No relation among the fields is assumed.

## The three accounts: supervenience halves and exclusions

| Account | Supervenience half (what fixes UNDERSTANDING_1) | Exclusion: what it needs to deny intellect to the altogether immaterial |
| --- | --- | --- |
| (a) computational functionalism | `33505359` same program ⇒ same understanding | `7b0d138c` computational exclusion: whatever has intellect realizes a non-static program (some transition leads to a different state); some altogether immaterial bearer realizes a static one |
| (b) biological naturalism | `ee9c0bc4` same intrinsic causal powers ⇒ same understanding | `3e5af6c3` causal-power exclusion: whatever has intellect has understanding-causing powers; some altogether immaterial bearer has none |
| (c) teleosemantic physicalism | `007c7a4d` same etiological consumer function ⇒ same understanding | `e270fe38` etiological exclusion: whatever has intellect has a selected function; some altogether immaterial bearer has none |

Each exclusion is a sibling of `5b8f638c` and is recorded `alternative_to`
`180f5ad2`, which it contradicts directly
(`notImmaterialIsIntellectual_of_exclusion`). `5b8f638c` is the same schema
with "composed of matter and form" as the necessary condition.

**The split is a choice of this batch, not a finding about the accounts.** The
three mechanism statements encode only supervenience (same profile, same
understanding). Supervenience never yields a necessary condition, so that no
mechanism statement appears among the premises of the routes to the denial
holds by construction. For (b) and (c) the necessity conjunct of the exclusion
is part of the account's standard positive formulation: for (b), only what has
causal powers equal to the brain's understands (Searle 1980, consequence 4);
for (c), content is constituted by etiological function, so no history means
no content (the swampman verdict). Both are unread leads. So the routes rest
on each account's own core commitment, whose warrant is the account's warrant.
What remains specific to the denial is the lack conjunct: for (b), whether such
powers must be material or need constituent processes; for (c), whether the
first being lacks a selected function (see the bridges under "Fit with the
case"). For (a) the necessity half is likewise the other half of "understanding
is running a program". The room tests that identity's sufficiency half only.

Results `26ba0e17`, `7ff14c6d` and `d3d6c8be` derive `bf35851e`, "intellect is
not closed upward", from each exclusion together with the case's own premises
`5854ef2b` (something has intellect) and `44000fce` (the altogether immaterial
is at the top grade). Controls conjunct 7 shows that the room with bearer
identification and the *supervenience halves* of (b) and (c) hold together
with `5854ef2b`, `44000fce`, grade closure and the source reading. Conjunct 12
repeats this with the bridges between UNDERSTANDING_1 and HAS_INTELLECT_1 in
both directions; conjuncts 6 and 11 give the same for grade closure failing.
Nothing here shows the full accounts, necessity halves included, compatible
with the case route: with their exclusions they contradict it.

## Re-presentation probes on both sides

This applies the free-parameter test from the coordinator's 2026-11-28
sibling-lane challenges, now the intended-model test of `docs/corpus-model.md`
("Results that restate their conclusion").

**Rival side (conjunct 8).** Once the frame's profiles are existentially
closed, each exclusion is satisfiable exactly when some altogether immaterial
bearer lacks intellect, i.e. exactly the negation of `180f5ad2`. The witnesses
are intended models of the profiles' recorded meanings:

- (a): the altogether immaterial bearer is the only static one among changing
  bearers;
- (b): understanding-causing powers exactly where intellect is, as on
  biological naturalism's own view;
- (c): a selection history for every bearer except the altogether immaterial
  one.

**Case side (conjunct 9).** The same test applied to the case's grade argument
(`2754fc54`, result `5ae23956`): with the grade order free (DEF `f68341ad`
states no order laws) and given `5854ef2b`, grade closure plus the top-grade
premise is satisfiable exactly when the source reading `180f5ad2` holds. The
witness is a preorder: the altogether immaterial above everything, every other
bearer at its own grade.

**Classification, applied symmetrically.**

- The three exclusion routes are contrapositives of `5ae23956`. Their premise
  bundle is strictly stronger than their conclusion (the negation of
  `0bdb0436` does not give the negation of `180f5ad2`), so they do not restate
  their conclusion. They are recorded as substantive derivations whose
  exclusion premise re-presents the negation of `180f5ad2`: each relocates the
  dispute into its exclusion and adds no warrant beyond it.
- `5ae23956` relocates the warrant for `180f5ad2` into `0bdb0436` in the same
  way. With the grade order free, its bundle is equivalent to its conclusion
  (given `5854ef2b`). Whether it restates its conclusion turns on whether the
  witness order is an intended model of "at least as far removed from matter".
  [#2202](#grade-order-classification-2202) decided that it is not, so
  `5ae23956` stays a substantive derivation and both sides are unmarked.

### Grade-order classification (#2202)

The conjunct-9 witness is the general syllogism witness of
`docs/corpus-model.md`: the middle term "at least as immaterial as some
intellectual being" becomes "altogether immaterial or intellectual" (given that
something has intellect). It realises DEF `f68341ad`'s example (an angel,
altogether immaterial under DEF `dace8e73`, is above a human), but it has no
comparability below the top. q.14 a.1 co. (pinned passage `ffd6f30f`, read for
this decision) compares intellect with sense by separation from matter
("magis separatus est a materia") and ranks plants, sense and intellect below
God's highest immateriality. It makes immateriality the reason of cognition
("immaterialitas ... est ratio quod sit cognoscitiva") and grounds it in the
contraction of form by matter ("coarctatio autem formae est per materiam"). The
text characterizes sense's rank by its reception of species without matter
(DISAMB-Q14-RECEPTION-SENSES), so reading the lower ranks as a grade of
separation from matter apart from cognitive modes is the analyst's. The top
placement is fixed independently in any case (DEF `dace8e73`: neither composite
nor component). So the witness is not a model of the order's recorded meaning,
and by the syllogism clause the result is not marked. An independent semantic
challenge accepted this classification. Batch
`specs/immaterial-grade-order.toml` (module
`TruthCore.Causality.ImmaterialityGradeOrder`) records it:

- OPEN premise `32e59091` (`GradeBelowTop`): some bearer that is not
  altogether immaterial is at least as immaterial as a distinct bearer. It is a
  non-degeneracy condition on the order, not an order law, and the weakest
  condition that excludes every order of the witness's shape (degenerate below
  the top; controls `29f4b4a6`, conjuncts 1 and 2). Claim `5bfe3093` supports
  it, with the gap that the text ranks kinds and powers, not bearers. DEF
  `f68341ad` now separates the meaning (a non-degenerate order type) from this
  open existence claim.
- Result `69bcc7b9`: over every order with a grade below the top, some
  intellect assignment satisfies `180f5ad2` and `5854ef2b` while `0bdb0436`
  fails. Under the recorded meaning the bundle of `5ae23956` is strictly
  stronger than its conclusion.
- Controls `29f4b4a6`, conjunct 1: over a fixed order, the source reading
  entails grade closure for every intellect assignment with something
  intellectual exactly when the order is degenerate below the top (every
  comparability reflexive or from an altogether immaterial bearer). The
  restatement lives exactly at the witness's shape.
- Conjunct 3 limits what the order laws do. With the order existentially
  closed, a reflexive, transitive order with a strict top grade (nothing below
  the top is at least as immaterial as an altogether immaterial bearer) and a
  grade below the top still satisfies the bundle exactly when the source
  reading holds, whenever some intellectual bearer that is not altogether
  immaterial has a distinct companion that is not either: the order ranked by
  intellect below the top. DEF `f68341ad` excludes that order from the grade's
  meaning (the grade is not cognitive capacity). This is the syllogism clause's
  own premise (an existentially closed middle term can always be built from the
  extremes), so the classification rests on the recorded meaning, not on order
  laws. Conjunct 4 is a nonvacuity model: a total preorder of four rungs
  (plant, animal, human, God) satisfies the condition and the whole case
  bundle.
- The grade routes `26ba0e17`, `7ff14c6d` and `d3d6c8be` depend on the same
  judgment: under a top-only order, with the frame's profiles free
  (conjunct 8), each bundle is equivalent to the negation of `0bdb0436` given
  `44000fce` and `5854ef2b`. Their strictness also rests on `32e59091`'s
  meaning, and their descriptions say so.

What the decision does not settle: the proof of `5ae23956` uses grade closure
only at the top grade. Below the top, its instances in the case's own
distribution (only humans and the altogether immaterial have intellect) are
human-to-human or vacuous; in the four-rung model they are only reflexive. So
they are not where the premise's warrant lies. q.14 a.1's warrant is the
explanatory claim that immateriality is the reason a thing is cognitive,
illustrated by the cognition-immateriality pattern (plants, sense, intellect).
`0bdb0436` is the intellect-threshold form of that pattern. The passage then
extrapolates to the top ("Unde, cum Deus sit in summo immaterialitatis, sequitur
quod ipse sit in summo cognitionis"). Whether that extrapolation to the
altogether immaterial is warranted is the open dispute about `0bdb0436`. The
exclusion routes deny the same extrapolation from the other side: each
generalizes a necessary condition from ordinary understanders. Neither side
restates its conclusion; the two compete over that one extrapolation.
Attempt `f3395f1c` records the work.

- The room refutation by bearer identification (`aac34f97`) and the systems
  reply's price (`85e713ac`) are each one application of program functionalism
  at the case. As one-step instances of an open rule they are declared
  near-transcriptions (`instantiation`). `roomConstraint_iff` shows the room
  constraint is exactly the negation of program functionalism.
- The inheritance refutation (`54676e3c`) chains program functionalism and
  inheritance and stays substantive.

## The room against (a)

Case facts, all OPEN prima facie inputs:

- the speaker understands (`59ca024b`);
- the room verdict, that the man does not (`0840735b`);
- bearer identification: the man as a whole has the speaker's program
  (`9256df12`);
- internalization: a system other than the man and the speaker, wholly
  realized by his activity, has that program (`a4937389`);
- inheritance: understanding passes from a wholly realized system to its
  realizer (`eb6e1a54`).

The results:

- `aac34f97` (near-transcription): speaker, verdict and bearer identification
  refute the full computational-functionalist rival `c4daed8a`.
- `54676e3c` (substantive): speaker, verdict, internalization and inheritance
  refute it. Its four premises are jointly satisfiable (conjunct 10, where
  program functionalism fails). The clause "other than the speaker" excludes
  the degenerate witness of the speaker herself realized in the man. A
  realized system that understood independently of its program would still
  make the bundle inconsistent; that lies outside the intended reading, in
  which the realized system understands, if at all, through its program. Both
  refutations use only the rival's first conjunct.
- `60247a91` certifies that the full rival is exactly the computational
  exclusion plus program functionalism. This is registered as a `strengthens`
  relation with a `strength_comparison` (delta = program functionalism,
  strictness from controls conjunct 6). So the room refutes the rival only
  through the delta and leaves the exclusion standing.

**Model witnesses.**

- Conjunct 4: the room with bearer identification holds together with the
  supervenience halves of (b) and (c), and program functionalism fails. Each
  supervenience there bites on two distinct speakers who share the relevant
  profile. Understanding holds of 2 of 7 bearers and the profiles take four
  values.
- In the room models `power` and `func` are one map, so (b) and (c) coincide
  there by construction.
- Conjunct 5 separates (b) from (c) on swampman (an intrinsic duplicate with no
  history), in both directions.

**What "same program" adds over "same behaviour".** For DFA recognizers, the
reachable minimal automaton is fixed by the accepted language
(Myhill–Nerode). So SAME_FORMAL_STRUCTURE_1 differs from _2 only through
behaviourally redundant structure: unreachable or Nerode-equivalent states.
That is how "same algorithm, not just same input–output" is rendered here.
Every "same behaviour, different program" witness in this batch is of that
kind, including the man's whole program (all four of its states are reachable;
the second component never affects acceptance).

## The systems reply: (a)'s strongest positive reply and its price

The classic systems reply denies that the man is the bearer of the speaker's
program: he is one part of the system that runs it. Cole's virtual-mind
version makes the same move for the internalized room. Both are unread leads.

- **Against bearer identification.** The frame renders this denial as the
  failure of bearer identification: in conjunct 2 the man's whole-bearer
  program (four reachable states, the rulebook's behaviour) is not the
  rulebook's.
- **Parity on individuation.** That correlate depends on how `org` is
  individuated, and the frame does not fix it. If the man's other competence
  counts as extra states of his whole program, so do the speaker's other
  cognitive states. Internalization would then need the speaker's program
  restricted to her Chinese processing. If both programs are restricted, the
  extra-states correlate disappears, and the reply's ground is bearer-hood
  alone. The models give the speaker the bare rulebook as a simplification.
- **Against the internalized room.** The reply denies inheritance. Result
  `85e713ac` (near-transcription): program functionalism with the speaker, the
  verdict and internalization yields `e13f67fe`. That is the price: a system
  other than the man, wholly realized by his activity, understands Chinese
  while he does not. It is recorded `alternative_to` inheritance.
- **Controls.** Conjunct 2 is a joint model of the systems reply. It is the
  omission control for inheritance at the program-functionalism step: it
  certifies program functionalism, not the full rival. Conjunct 3 is the
  omission control for internalization; its realized system (the notes) does
  not run the rulebook.

Under the substantive objection standard, the reply targets a specific
premise: bearer identification, then inheritance. Its mechanism is that
understanding belongs to the bearer whose program it is. Its independent
support is the general functionalist individuation of cognitive subjects by
organization; Cole and Dennett are leads, unread. Its price conflicts with no
accepted floor item that this batch identifies. The ordinary practice of
ascribing a subsystem's states to the person (the visual cortex's processing
is mine) supports inheritance. But those subsystems are not running a program
the person consciously executes step by step, so that practice does not settle
the case. No ranking is made.

## Other replies to the verdict

- **Robot reply** (causal embedding of the program). It concedes that the
  program alone is insufficient and adds causal or historical grounding. In
  this frame it is a move from (a) to (b) or (c), or to a hybrid that
  supervenes on program and grounding together. It is not a separate rescue
  of (a)'s first conjunct.
- **Brain-simulator reply** (run the speaker's neuron-level program). It
  makes the program finer. The room then needs bearer identification or
  internalization at that grain, and the systems reply recurs. Nothing new is
  encoded.
- **Intuition-debunking reply** (the verdict's intuition does not scale to
  systems vastly faster or larger than a man; luminous-room leads, unread).
  On this encoding the verdict is about the man only, a first-person datum.
  The debunking bears on the step from the man to the system, which is
  inheritance or bearer identification, not on the verdict.

The verdict, the systems reply's support and the debunking evidence are all
unread prima facie data and are given the same standing. No record
here establishes or weights any of them.

## Fit with the case

1. **Eliminating (a) under the room does not bear on `0bdb0436` by entailment.**
   Suppose the verdict and the speaker's understanding were established, with
   bearer identification (or internalization and inheritance). The counted
   refutation would defeat only `c4daed8a`. `180f5ad2` would still have the
   unrefuted alternatives `5b8f638c`, `7b0d138c`, `3e5af6c3` and `e270fe38`.
   Controls conjuncts 6, 7, 11 and 12 show that the room and the supervenience
   halves of (b) and (c) are jointly satisfiable both with grade closure failing
   and with grade closure and the source reading holding. The room is not
   warrant for immateriality, and the q.14 a.1 bridge (the exhaustive-explanation
   step behind `0bdb0436`) stays open.
2. **What the room does change is warrant, not entailment.**
   - One reason for the computational exclusion's necessity conjunct is the
     identity "understanding (UNDERSTANDING_1) is running a program". If the
     room's verdict stands, the identity's sufficiency half goes. That
     undercuts this support.
   - The step from that identity to a claim about HAS_INTELLECT_1, which the
     exclusion is stated with, is itself an OPEN bridge. DISAMB `bc22fb73`
     derives neither from the other.
   - The necessity conjunct keeps other supports: generalization from
     understanders that change state, and explanatory arguments for structured
     representations and processes (systematicity and productivity; Fodor and
     Pylyshyn 1988, unread lead). Their scope is discursive thought, so whether
     they reach a non-discursive understander is the dispute.
   - Symmetrically, the one Searlean argument aimed at computational necessity
     is not the room. It is the observer-relativity of syntax (*The Rediscovery
     of the Mind*, ch. 9, unread lead): if computation is observer-relative,
     intellect cannot intrinsically require it.

   This is an undercutting of one support, recorded in prose; it is not a
   refutation of the exclusion.
3. **For (a) and (c) the discriminating question moves.** These two exclusions
   deny intellect to the altogether immaterial through change or history, not
   through matter. The case's immutability and eternity attributes would grant
   their lack conjuncts at the first being only through three OPEN bridges
   that no record supplies:
   - the first being is the altogether immaterial bearer of the exclusion;
   - immutability implies that its whole-bearer program is static, which
     presupposes that it realizes a program on a symbol interface at all
     (`org` is total in the frame);
   - eternity implies that it has no selected function.

   Granting those, the disagreement with (a) and (c) at `0bdb0436` is whether
   HAS_INTELLECT_1 requires a non-static program or an etiology. The question
   is often put about understanding as an act (UNDERSTANDING_1); that passage
   is the same OPEN bridge as in point 2. The source leads are q.14 a.7
   (non-discursive divine knowledge) and q.14 a.4 (God's understanding is his
   substance), unread here.

   This is the disagreement with (a) and (c) only. `0bdb0436` also stands
   against `5b8f638c`, against (b)'s materiality clause, and against the
   abstract-object condition recorded on DEF `f68341ad`.
4. **Root connection.**
   - The rival and its exclusion siblings are typed rivals of the root-path
     `180f5ad2`; `bf35851e` is a rival of the root-path `0bdb0436`.
   - The controls `tests` `0bdb0436`, the case grade argument `2754fc54`
     (conjunct 9) and the inheritance refutation (conjunct 10).
   - `truth frontier-diff`: no change. Nothing on the root path is closed,
     opened or established.

## Remaining gaps and next tests

- The verdict, bearer identification, internalization and inheritance are
  open, and none is read from a source.
- For (b) and (c), the necessity conjuncts are the accounts' own core
  commitments, with the accounts' warrant (unread). For (a), the necessity
  conjunct has the supports and the counter-argument listed in point 2.
  - **Next test for (a) and (c).** The frame can represent a non-discursive
    understander (`Frame.Understands` is independent of acceptance;
    `bridgeHoldModel` gives `god` a static program with understanding, and
    conjunct 12 adds intellect). What it lacks is a semantics of
    non-discursiveness or a program-to-understanding bridge: a static DFA
    accepts every transcript or none, so the program itself discriminates no
    transcripts and carries none of the understanding. The test should supply
    that missing semantics, for example an explicit non-discursive
    act-of-understanding predicate on the q.14 vocabulary. It would ask
    whether the case's immutability reading is consistent with HAS_INTELLECT_1
    at the first being.
  - **For (b):** whether "equivalent causal powers" admits a non-material
    bearer.
- The bridge between UNDERSTANDING_1 (an act with a content) and
  HAS_INTELLECT_1 (a capacity) is not asserted anywhere. Conjuncts 11 and 12
  show that the joint-satisfiability findings survive adding it in both
  directions. `IntellectUnderstandsSomething` remains contested: the possible
  intellect before any act.
- The classification of the case grade argument `5ae23956` (conjunct 9):
  issue #2202.
- A hybrid supervening on program plus causal grounding (the robot reply) is
  not encoded. It would sit in the (b)/(c) cell for the room.

Attempt record: [`corpus/attempts/332ceeee-4a66-4452-803c-2e0fc4b29f1e.json`](../../corpus/attempts/332ceeee-4a66-4452-803c-2e0fc4b29f1e.json).
