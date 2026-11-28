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

## The three positive mechanisms and their exclusions

| Account | Positive mechanism (what fixes UNDERSTANDING_1) | What it needs to deny intellect to the altogether immaterial |
| --- | --- | --- |
| (a) computational functionalism | `33505359` same program ⇒ same understanding | `7b0d138c` computational exclusion: whatever has intellect realizes a non-static program (some transition leads to a different state); some altogether immaterial bearer realizes a static one |
| (b) biological naturalism | `ee9c0bc4` same intrinsic causal powers ⇒ same understanding | `3e5af6c3` causal-power exclusion: whatever has intellect has understanding-causing powers; some altogether immaterial bearer has none |
| (c) teleosemantic physicalism | `007c7a4d` same etiological consumer function ⇒ same understanding | `e270fe38` etiological exclusion: whatever has intellect has a selected function; some altogether immaterial bearer has none |

Each exclusion is a sibling of `5b8f638c` and is recorded `alternative_to`
`180f5ad2`, which it contradicts directly
(`notImmaterialIsIntellectual_of_exclusion`). `5b8f638c` is the same schema
with "composed of matter and form" as the necessary condition.

**The mechanisms are idle against `0bdb0436`.** No positive mechanism appears
among the premises of any route to the denial: each route uses only its
exclusion, plus the case's own premises `5854ef2b` (something has intellect)
and `44000fce` (the altogether immaterial is at the top grade). Results
`26ba0e17`, `7ff14c6d` and `d3d6c8be` derive `bf35851e`, "intellect is not
closed upward", from each exclusion. Controls conjunct 7 makes the point exact:
the room with bearer identification, (b) and (c) hold together with
`5854ef2b`, `44000fce`, grade closure and the source reading. So the mechanisms
of (b) and (c) are compatible with the whole case route.

## Re-presentation probe (lesson 1 applied)

Controls conjunct 8 certifies, for each exclusion, that once the frame's
profiles are existentially closed, the exclusion is satisfiable exactly when
some altogether immaterial bearer lacks intellect, i.e. exactly the negation
of `180f5ad2`. The witnesses are intended models of the profiles' recorded
meanings, not distortions:

- (a): an unchanging immaterial bearer is the only static one among changing
  bearers;
- (b): understanding-causing powers exactly where intellect is, which is
  biological naturalism's own view that such powers suffice for a mind;
- (c): a selection history for every bearer except the eternal one.

So the three routes are near-transcriptions (declared `instantiation`). They
relocate the dispute into each exclusion's necessity conjunct and add no
warrant. This is the free-parameter defect, so it is declared: the routes'
conclusion `bf35851e` stays open, and a rival-side statement closes nothing on
the root path. The same holds for the room refutation by bearer identification
(`aac34f97`): `roomConstraint_iff` shows the room constraint is exactly the
negation of program functionalism.

The probe also shows where each exclusion's content sits. The lack conjunct of
(a) and (c) (no state change, no selection history at an eternal, unchanging
bearer) is one that the case's own immutability and eternity readings would
grant for the first being. Their whole content is the necessity conjunct:
understanding requires a process, or requires an etiology. For (b), whether
brain-equivalent powers must be material is left open by the "equivalent
causal powers" formulation (unread lead). It is the extra premise that turns
(b) into `5b8f638c` itself.

## The room against (a)

Case facts, all OPEN prima facie inputs: the speaker understands (`59ca024b`);
the room verdict, that the man does not (`0840735b`); bearer identification,
that the man as a whole has the speaker's program (`9256df12`); internalization,
that a system other than the man, wholly realized by his activity, has it
(`a4937389`); and inheritance, that understanding passes from a wholly
realized system to its realizer (`eb6e1a54`).

- `aac34f97` (near-transcription): speaker, verdict and bearer identification
  refute the full computational-functionalist rival `c4daed8a`.
- `54676e3c` (substantive): speaker, verdict, internalization and inheritance
  refute it. Inheritance is the middle principle. Both refutations use only the
  rival's first conjunct.
- `60247a91` certifies that the full rival is exactly the computational
  exclusion plus program functionalism. This is registered as a `strengthens`
  relation with a `strength_comparison` (delta = program functionalism,
  strictness from controls conjunct 6). So the room refutes the rival only
  through the delta and leaves the exclusion standing.

**Model witnesses.** Conjunct 4: the room with bearer identification holds
together with (b) and (c), and program functionalism fails. Each supervenience
there bites on two distinct speakers who share the relevant profile, so the
model is not vacuous: understanding is true of 2 of 7 bearers and the
profiles take four values. Conjunct 5 separates (b) from (c) on swampman (an
intrinsic duplicate with no history), in both directions.

## The systems reply: (a)'s strongest positive reply and its price

The systems reply denies bearer identification: the man's whole program
includes his English competence. In the model, his program has four states
against the rulebook's two, with the same behaviour. Against the internalized
room it denies inheritance. Result `85e713ac`: program functionalism with the
speaker, the verdict and internalization yields `e13f67fe`. That is the price:
a system other than the man, wholly realized by his activity, understands
Chinese while he does not. It is recorded `alternative_to` inheritance.
Controls conjunct 2 is a joint model of the systems reply, and also the
omission control for inheritance. Conjunct 3 is the omission control for
internalization; its realized system (the notes) does not run the rulebook.

Under the substantive objection standard, the reply targets a specific
premise (bearer identification, then inheritance). Its mechanism is that
understanding belongs to the bearer whose program it is. Its independent
support is the general functionalist individuation of cognitive subjects by
organization; leads are Cole's virtual-mind reply and Dennett, all unread. Its
price conflicts with no accepted floor item that this batch identifies. The
ordinary practice of ascribing a subsystem's states to the person (the visual
cortex's processing is mine) supports inheritance, but those subsystems are
not running a program the person consciously executes step by step, so that
practice does not settle the case. No ranking is made.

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
   Even if the verdict, the speaker and bearer identification (or
   internalization and inheritance) were established, the counted refutation
   would defeat only `c4daed8a`. `180f5ad2` would still have the unrefuted
   alternatives `5b8f638c`, `7b0d138c`, `3e5af6c3` and `e270fe38`. Controls
   conjuncts 6 and 7 show that the room, (b) and (c) are jointly satisfiable
   both with grade closure failing and with grade closure and the source
   reading holding. The room is not warrant for immateriality, and the q.14 a.1
   bridge (the exhaustive-explanation step behind `0bdb0436`) stays open.
2. **What the room does change is warrant, not entailment.** A functionalist's
   reason for the computational exclusion's necessity conjunct is usually the
   identity "understanding is running a program". The room, if its verdict
   stands, removes the sufficiency half of that identity. The necessity half is
   then supported only by generalization from understanders that change state.
   That generalization is exactly what is in dispute at an unchanging bearer.
   This is an undercutting of one support, recorded in prose; it is not a
   refutation of the exclusion.
3. **The discriminating question moves.** Two of the three exclusions, (a)
   and (c), deny intellect to the altogether immaterial through change or
   history, not through matter. The case's own immutability and eternity
   attributes grant their lack conjuncts at the first being. The live
   disagreement at `0bdb0436` is therefore whether understanding requires a
   process or an etiology, i.e. whether non-discursive, unacquired understanding
   is coherent. The q.14 a.7 non-discursive divine knowledge and q.14 a.4 (God's
   understanding is his substance) are the source leads, unread here. (b)
   instead needs the materiality of understanding-causing powers, or a lower
   level of constituent processes.
4. **Root connection.** The rival and its exclusion siblings are typed rivals
   of the root-path `180f5ad2`. `bf35851e` is a rival of the root-path
   `0bdb0436`. The controls `tests` `0bdb0436`. `truth frontier-diff`: no
   change. Nothing on the root path is closed, opened or established.

## Remaining gaps and next tests

- The verdict, bearer identification, internalization and inheritance are
  open, and none is read from a source.
- Each exclusion's necessity conjunct has no independent warrant on file.
  - Next test for (a) and (c): formalize "understanding without state change"
    on the existing q.14 vocabulary and ask whether the case's immutability
    reading is consistent with HAS_INTELLECT_1 at the first being under an
    explicit non-discursive act-of-understanding predicate.
  - For (b): whether "equivalent causal powers" admits a non-material bearer.
- The step from UNDERSTANDING_1 (act, a content) to HAS_INTELLECT_1 (capacity)
  is not used here and remains as recorded by `IntellectUnderstandsSomething`
  (contested: the possible intellect before any act).
- A hybrid supervening on program plus causal grounding (the robot reply) is
  not encoded. It would sit in the (b)/(c) cell for the room.

Attempt record: [`corpus/attempts/332ceeee-4a66-4452-803c-2e0fc4b29f1e.json`](../../corpus/attempts/332ceeee-4a66-4452-803c-2e0fc4b29f1e.json).
