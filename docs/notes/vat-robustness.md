# Brain in a vat: robustness of the sensible-motion floor (Lane 6)

Owner direction 2026-11-28 (classic thought experiments as tests of implicit
principles). Analyst formulations, attribution deferred. Lean:
`TruthCore.Epistemology.VatRobustness` (vocabulary and finite
interpretations), `TruthCore.Results.Epistemology.VatRobustness` (results).
Spec: `specs/vat-robustness.toml`. Attempt `f2a1c6b0-7d3e-4b8a-9c51-6e0f2d4a9b17`.
Revised after an independent semantic challenge (P1 V1, P2 V2-V6, nits N1-N6).

## Question and standing of the vat

The floor item fbc516c1 (STMT-SOMETHING-IS-MOVED-IN-THIS-WORLD, "something in
this world is being moved; this is evident to the senses") is established on
the observation basis by owner approval. Its criterion reasons say its
sceptical rivals are not refuted. The question is which God-existence routes
depend on external-world perception, and whether a change in the subject's own
thinking can stand in for perceived bodily motion as MOTION_1 (being moved,
reduction from potency to act).

The vat is treated evenly:

- **Against the content it gives no evidence.** A brain stimulated by a
  running computer lives in a world where things are moved. The recorded
  rivals that deny the content (5d37dd2a McTaggart-style, f538ec85 Eleatic,
  cc003313 no general change) are not vat scenarios, and no vat rival is
  added.
- **Against the perceptual warrant it is a specific challenge.** The sceptical
  argument names a mechanism: the vat case is indiscriminable from the
  perceptual case, and with a closure principle the subject cannot know it is
  not envatted. That is an undercutting argument, not an unspecified
  possibility of error. Its force is contested (Moorean, externalist and
  contextualist replies) and is not settled here.
- **Which premise it hits depends on perceptual content.** On an internalist
  reading (the subject perceives bodies, which the vat lacks) it targets only
  the veridicality premise 20ab4640. On the computational reading (the
  envatted subject perceives computational objects, and correctly; Chalmers,
  "The Matrix as Metaphysics", 2005, and Putnam-style externalism are unread
  leads) the perceptual support survives the vat: `Control.ComputationalVat`.
  Only the Cartesian-demon case, with no bodies at all, separates the two
  supports: `Control.DemonThinker`.

## Fixed meanings

| Term | Sense used | Record | Not to be confused with |
|---|---|---|---|
| evident | EVIDENT_1 perceptual datum (`PerceivesSomeAcquisition`), EVIDENT_2 first-personal datum (`OwnThoughtAcquisition`) | disambiguation e7ea2b70 | the Lean type of fbc516c1, only `∃ x r, MovedIn x r`; "evident to the senses" is its warrant |
| change | PRESENT_CHANGE_1, present acquisition on time-indexed possession (`PresentAcquisitionIn`) | definition 348efcc1, disambiguation b78ea957 | CHANGE_2 (opaque `Changes`), whose typed present reading is present variation (definition 5e748cf8, a registered weaker version) |
| motion | PRESENT_CHANGE_2, `MovedIn` (DEF-MOTION-AS-REDUCTION) | disambiguation b78ea957 | a mere present acquisition: the at-at interpretation has acquisitions and no `MovedIn` |
| thought | THOUGHT_2, occurrent-thought respect (`OccurrentThoughtRespect`), read on the vehicle | definition 675e90a4, disambiguation 694daf6b | THOUGHT_1 episode occurrence (`ThoughtOccurs`); opining (`Opines`, OPINING_2), the predicate of STMT-OPINION-IS-A-MOTION |
| bearer-real | acquiring r changes its bearer itself (definition 2f736415) | — | intrinsic property: a body coming to a place counts; becoming shorter than a growing neighbour does not |

PRESENT_CHANGE_2 is bound to `MotionModel.MovedIn`, the declaration of
DEF-MOTION-AS-REDUCTION. DISAMB-MOTION binds MOTION_1, the same definition
record, to `MotionMoverFork.BroadMotion`, a one-constructor wrapper of a
supplied moved relation. No record relates the two declarations beyond the
shared definition. Adding the PRESENT_CHANGE disambiguation also makes the
dossiers of existing statements that link DEF-MOTION-AS-REDUCTION list
PRESENT_CHANGE_2 among their senses.

`HasAt`, `CanBeAt`, `Present`, `Before`, `BearerReal` and `PerceivesAcquisition`
are primitive parameters. Their definition records name a premise or
definition that takes them as parameters and say so. `OccurrentThought` goes
through the transparent wrapper `OccurrentThoughtRespect`, so the THOUGHT_2
sense has its own declaration and every statement that classifies thought
respects reaches it.

## Computed dependency map

**Method.** The input is `truth frontier --json` on the head, read together
with the corpus arguments, results and statements. A derivation is an argument
with a result record that is not among the frontier's `transcription_results`.

For a statement S, *need(S)* is S itself plus what every verified
non-transcription derivation of S needs. A statement with no such derivation is
a leaf. Unlike `truth/src/bottlenecks.rs`, no intermediate conclusion counts as
directly assumable: the question is which statements no verified chain can
avoid.

The procedure is the script in the appendix, run as
`truth frontier --json > F.json` followed by `python3 deps.py . F.json`. Its
output at this revision is reproduced there. The base gives the same route
counts, because the added supports conclude fbc516c1 and change no route.

**Root routes (28, `truth frontier --routes`).**

- **fbc516c1 as a direct premise (16).** These are the prima via and
  efficient-regress families:
  - db31cea1, 1c5edad9, 93b55dd2, 3d06eda4, 7ce8ad4e, abccd997, c80c6911,
    1b0b6233;
  - 87ba10fe, 846a7b31, 44782677, 57cedd02, 3b0f4fa5 (designated), 1a88e3e9,
    ac6c9243, 34293f25.
- **Neither fbc516c1 nor the cogito premise (10).** These are 8df2faad
  (cheapest), 88671579, fa24c576, e02bea79, 7217cf65, c1834d8b, 18dae702,
  2b96f446, 100fd420 and d6e5072d: the quarta via, fork, full-description,
  identity and q11 families.
- **The cogito population premise 56f68b40 (2).** These are 1deb1d29 and
  3357fa30. 56f68b40 is supported from thought occurrence through the bearer
  route, with no perception.

The open existential e7cbb87f ("some actual thing does not live (a stone)")
has no floor basis and an external body as its example. It is structurally
needed by 21 root routes: seven of the ten in the second group (all but
8df2faad, 88671579 and fa24c576) and fourteen of the sixteen in the first
(all but db31cea1 and 1c5edad9).

**Stage 1, GOD_4 exists (8626f8a5), 20 verified derivations.**

- None structurally needs fbc516c1.
- Eight need 56f68b40.
- Five need e7cbb87f: 0a639ec4, 661ce61d, fd1f7e75, beec1dc1, and the
  transcription acd6ada2, which also needs 658814de ("there are natural
  bodies…").

The only observation-basis floor item on any verified chain below stage 1 or a
root route is fbc516c1.

So dependence on external-world perception through the floor is concentrated
in the prima via and efficient-regress root routes. e7cbb87f is a second,
unfloored point of contact, shared far more widely (see gaps).

## The bridge CHANGE → MOTION_1, typed

A bare bridge from the opaque CHANGE_2 to MOTION_1 cannot be typed
substantively. Its typed analogue on present variation is `∀ x, (∃ r,
variation of x in r) → ∃ r, MovedIn x r`. In the respect-matched form (change
in r gives being moved in r) it fails on the Cambridge case: Socrates comes to
be shorter than Theaetetus without being reduced from potency to act in that
respect.

Against the ∃r form, the case needs a bearer that changes only in the relation
and in nothing intrinsic. Plato stipulates exactly that Socrates at
*Theaetetus* 155b-c, and an abstract bearer would also serve. An actual
Socrates is always moved in some respect: he breathes, ages and thinks. This
is a compelling idealized case, not an observed counterexample.
`Control.CambridgeOnlyChange` encodes it: the bearer varies, both transfer
premises hold, nothing is moved, and the bare variation-to-motion bridge fails.

The typed bridge therefore works on time-indexed possession, restricted to
bearer-real respects. The transfer premises are:

- 045b1258 `PresentAcquisitionWasAble`: what comes to have a bearer-real
  respect within the present was earlier able to have it (anti-Megarian).
  Both supports use it.
- 8c406b05 `PresentPassageIsBeingMoved`: every bearer-real present passage
  from unexercised capacity (able and not having, the Θ.6 reading of potency)
  to possession is a being moved. Following #1017 it is split by strength into
  two weak versions, and each support uses only the one it needs, as its
  declared sense bridge PRESENT_CHANGE_1 → PRESENT_CHANGE_2:
  - c0d4fbbb `ThoughtOnsetIsBeingMoved`, restricted to thought respects
    (strength registration; verification 72fd4ba4; strict by
    `Control.ThoughtOnlyMotion`);
  - c1ec7d06 `PerceivedPassageIsBeingMoved`, restricted to perceived
    acquisitions (verification a5dd9e49; strict by `Control.ComputationalVat`).

The supports of fbc516c1 (all results zero-axiom):

| Support | Argument / result | Datum premises | Passage premise | Shared |
|---|---|---|---|---|
| first-personal (EVIDENT_2) | 8f0e8add / 5424b18c `movedOfOwnThought` | 981f3cb0: the subject's thinking acquires a THOUGHT_2 respect within the present; 39791943: THOUGHT_2 respects are bearer-real | c0d4fbbb | 045b1258 |
| perceptual (EVIDENT_1) | 60849964 / 520c5979 `movedOfPerception` | 0dd8dfd1: perceiving; 20ab4640: veridicality; d4653e5b: perceived respects are bearer-real | c1ec7d06 | 045b1258 |

The weak datum 150f4bc2 (the subject's thinking *varies*, the typed present
reading of F3 for one's own thinking) gives 981f3cb0 together with the onset
premise e97f584f (argument a9bc617d, result 35c6dda3). 981f3cb0 strengthens
150f4bc2 (verification cd8857dd, strictness 89d14255). The first-personal
support records `strong_version_needed`, because a mere cessation gives no
passage from capacity to possession.

**Finite interpretations (result 89d14255, `controls`), over Bool:**

| Interpretation | What it shows |
|---|---|
| Demon thinker | Perception is not veridical; the first-personal support goes through; the subject is moved, the body is not. |
| Computational vat | Perception of a computational object is veridical; the perceptual support goes through. The thought onset is not moved, so the energeia rival holds and the thought-onset premise fails. |
| Thought-only motion | The thought-onset premise holds and the general passage premise fails. |
| Static mind, Megarian, Cambridge, cessation-only | Each satisfies every other premise of the first-personal support with one premise failing and nothing moved: the datum, earlier ability, bearer-reality, and the arising datum with its onset premise, respectively. |
| At-at (eliminative) | Both passage premises fail; both rivals hold. |
| Self-moving thinker | Every premise of the first-personal support holds, and the thinker moves itself in the thought respect. "Moved by something" holds; "no self-motion in the same respect" fails. |
| Cambridge-only change | As above. |

## Re-presentation probe (both sides)

Result 6f6bf871 (`probes`) proves, for any carriers with two distinct ordered
present times:

1. With possession, ability and bearer-reality free, "some bearer-real present
   acquisition" plus 045b1258 and the general 8c406b05 is **equivalent** to
   fbc516c1's content. That step alone would restate the conclusion: its
   witness, possession true exactly of the moved pair at the later time, is an
   intended model whenever the moved thing is acquiring its respect. No
   argument uses that step alone.
2. The full first-personal bundle, with c0d4fbbb, can be recovered from the
   conclusion only by making the moved being the subject and its moved
   respect a thought respect.
3. The full perceptual bundle, with c1ec7d06, can be recovered only by
   positing a perceiving of exactly that acquisition.

In cases 2 and 3 the witness is not an intended model in general: a stone
being heated has no thought respect, and an unperceived motion has no
perceiving. The datum is therefore a substantive middle term on both sides,
and neither support is marked `restates_conclusion`.

## What changed in the judgment

- **The encoded perceptual datum is an acquisition: a snapshot reading.** On
  that reading the senses supply a present acquisition, and the potency step
  (045b1258 and the capacity clause of the passage premise) is not perceived.

  Other accounts of perceiving change make the datum richer. On the
  Aristotelian view motion is a common sensible perceived per se (*De Anima*
  II.6, III.1). On extensionalist or retentionalist accounts of the specious
  present, change itself is perceived. On either, the datum is a perceived
  changing, but the potency is still not perceived.

  DISAMB-MOTION's resolution says that "Aristotle's physical change is one
  kind of such reduction, so the observation premise holds on either reading".
  That passes from observed change to reduction from potency to act. It uses
  the potency step implicitly, which is what the transfer premises state. This
  identifies an implicit bridge in the reading of fbc516c1, scoped to the
  potency step. It is not an objection to fbc516c1's truth.
- **Replacing the perceptual datum by the first-personal one** costs:
  - bearer-reality of thought respects (39791943);
  - actual succession in thinking (981f3cb0);
  - the thought-onset passage premise c0d4fbbb.

  It removes the dependence on 20ab4640, the premise the vat targets on an
  internalist reading. All 16 routes with fbc516c1 as a direct premise then
  have a support of fbc516c1 that uses no perception.
- **The first-personal support changes what the downstream premises must
  carry (P1 V1).** fbc516c1 is only `∃ x r, MovedIn x r`. On the
  first-personal support its witness is a thinker moved by an arising thought,
  so on a vat or demon route the prima via's universal premises must hold at a
  thought onset:
  - 4a952b96, moved by something in that respect;
  - c6d6379b, not in act and potency in the same respect;
  - 079b53bf, no self-motion in the same respect;
  - 1e47e6db and the regress premises.

  That is where the self-motion rival is strongest, and where a second,
  tradition-internal rival targets the passage premise at thought respects
  only. Both are now recorded under the Substantive Objection Standard, as
  unread leads with textual support:
  - **Self-motion at thought onset** (statement 17493683, `alternative_to`
    079b53bf).
    - Target: the thought-respect instance of 079b53bf and the premises it is
      derived from (c6d6379b with moving only as in act). 4a952b96 is
      satisfied by the self-mover.
    - Mechanism: the thinker passes to thinking by itself, so the series of
      movers can stop at a finite thinker.
    - Leads: *De Anima* II.5 417b24 (the knower contemplates "when he
      wishes"); *Phaedrus* 245c and *Laws* X; ST I-II q.9 a.3 (the will moves
      itself); SCG I.13 (taking motion broadly, so that understanding counts,
      is Plato's sense and yields a self-moving first mover).
    - Model: `Control.SelfMovingThinker`.
    - Next test: Aquinas's reply that the will moves itself only in another
      respect (willing the end moves it to will the means).
  - **Energeia, not kinesis** (statement 7df3855e, `alternative_to`
    c0d4fbbb).
    - Target: the thought-onset passage premise only.
    - Mechanism: passing from habit to contemplating is "either not an
      alteration or a different kind" (*De Anima* II.5 417b2-16), and thinking
      is energeia, not kinesis (*Metaphysics* Θ.6 1048b18-35). As typed, the
      rival says that some thought onset is not a being moved at all, so it
      rejects the knower example in DEF a7904c82 as an instance of MOTION_1.
      A different claim grants that example and denies only that the regress
      premises' warrant, argued for kinesis, extends to thought onsets. That
      would be a separate rival against the regress premises; it is not typed
      here.
    - Models: `Control.AtAtPassage`, `Control.ComputationalVat`.

  Both rivals discriminate between the supports; the eliminative at-at rival
  does not.
- **Is thought change MOTION_1?** Only under c0d4fbbb and 045b1258, for an
  arising occurrent thought in the present, and only with the energeia rival
  unrefuted. The new support differs from the existing transcription 4c85f520,
  whose premise STMT-OPINION-IS-A-MOTION makes *holding* an opinion a being
  moved; here only the *onset* of a thought from unexercised capacity is.
  McTaggart's reply (`AppearingsDoNotChangeReading` with
  STMT-MOTION-IS-A-CHANGE) denies that opinion is a motion. Against the new
  support it must instead deny the datum 981f3cb0, actual succession in one's
  own thinking.

**Overall provisional assessment.** Dependence on external-world perception is
removable *for fbc516c1 itself*: the first-personal support gives its content
without perception. It does not leave the burden of the routes unchanged. The
routes then need their downstream universal premises at a thought onset, where
the self-motion rival is strongest, and the thought-onset passage premise,
which the energeia rival targets.

The perceptual support needs veridicality (which the vat challenges on an
internalist reading) and the perceived-passage premise. The eliminative at-at
rival 99612449 is a third rival; it denies the general passage premise for
bodies and thought alike. A reductive at-at theorist, for whom being moved
just is such a passage, accepts the premise and is not that rival.

None of these rivals is refuted here. This is a qualified provisional
judgment, not a ranking of the supports, and it changes no establishment.

## Frontier effect

`truth frontier-diff --base 24c86b3d0` (the merge base after merging
`origin/main`):

- Verified support alternatives: 889 → 895.
  - Two are the new supports of fbc516c1.
  - Two are registration steps: 8c406b05 to c0d4fbbb, and 8c406b05 to
    c1ec7d06. `truth orphans` classifies them as bare-premise strength
    registrations: connected only, no warrant.
  - Two are the mutual pair 981f3cb0 ⇄ 150f4bc2. Its strength-registration
    direction (150f4bc2 from 981f3cb0) is a loop back and adds no warrant.
- Added bare premises: 045b1258, 0dd8dfd1, 150f4bc2, 20ab4640, 39791943,
  8c406b05, d4653e5b, e97f584f.
- No premise is removed or moved, and no route changes.
- c0d4fbbb and c1ec7d06 are closed as proved from 8c406b05 through their
  registrations, so the frontier shows 8c406b05 as the open passage
  obligation of each support.

fbc516c1 stays established on its floor (observation basis met). Its displayed
closure rule and status now read `proved` (formerly `self_evident` and
`transcription`), because it has non-transcription derivations from open
premises. Establishment is unchanged.

## Gaps and next tests

- **981f3cb0's warrant.** A performed inference that passes from premises to a
  newly judged conclusion is an arising thought. A retorsion of the *acquired*
  denial of succession is typable, but it leaves a timelessly held denial (the
  McTaggart 1927 move) untouched. Not done.
- **The self-motion rival.** Encode Aquinas's distinction of respects for the
  will (order of exercise against order of specification) and test whether it
  answers 17493683 at thought onsets without a new premise.
- **The energeia rival.** Find a consideration that carries the regress
  premises from kinesis to the onset of thinking, or restrict the
  first-personal support to thought onsets that are kineseis (learning, coming
  to judge after inquiry).
- **8c406b05 against the eliminative at-at account.** The Physics III.1
  consideration (a passage that is not the actuality of the potential as such
  leaves the becoming unexplained) is unformalized.
  `BeingMovedIsActualizationOfPotencyReading` could be composed in.
- **e7cbb87f.** It is true in the vat scenario, since the vat and the computer
  do not live. In a demon or bare-mind scenario it holds only if some
  non-living actual item, such as an episode, is in the carrier. It is
  structurally needed by 21 root routes and 5 stage-1 derivations. This is the
  next vat-robustness test.
- **No certified strength differences.**
  - 981f3cb0 over 150f4bc2: the natural delta is the strong version itself.
  - 8c406b05 over its two restricted versions: the natural delta (the passage
    premise at the other respects) gives back the general premise only with
    excluded middle on the restricting predicate.

  All three are listed in `strength-order-audit.md` under "Flagged".
- **No adapter from `HasAt`/`CanBeAt` to the untimed `InAct`/`CanBe`.**
- **Link from DISAMB-MOTION and fbc516c1 (lane A follow-up).** The
  implicit-bridge finding above should be cited from DISAMB-MOTION's
  resolution or from fbc516c1. Both records are pinned by hash in the bundle
  audits `docs/notes/classical-attributes-all-migration.json` and
  `docs/notes/naming-first-mover-migration.json`, so the edit needs an audit
  re-review and is left to lane A.

## Appendix: dependency script and output

The "needed" sets below are lower bounds. The recursion cuts each support
cycle at the statement it re-enters and treats that statement as a leaf there,
so a statement needed only through a cycle can be missed.

Run from the repository root: `target/release/truth frontier --json > F.json;
python3 deps.py . F.json`.

```python
import glob, json, sys
root, frontier_path = sys.argv[1], sys.argv[2]
F = json.load(open(frontier_path))
load = lambda kind: [json.load(open(p)) for p in glob.glob(f"{root}/corpus/{kind}/*.json")]
S = {d["id"]: d for d in load("statements")}
A = {d["id"]: d for d in load("arguments")}
R = {d["argument_id"]: d for d in load("results")}
transcription = set(F["transcription_results"])
derivations = {}
for aid, a in A.items():
    if aid in R and R[aid]["id"] not in transcription:
        derivations.setdefault(a["conclusion_statement_id"], []).append(
            frozenset(a["premise_statement_ids"]))
memo = {}
def need(s, visiting=frozenset()):
    if s in memo: return memo[s]
    used, bundles = {s}, derivations.get(s, [])
    if not bundles or s in visiting: return used
    common = None
    for bundle in bundles:
        through = set().union(*(need(p, visiting | {s}) for p in bundle)) if bundle else set()
        common = through if common is None else common & through
    used |= common or set(); memo[s] = used; return used
def needs_of(aid):
    ps = A[aid]["premise_statement_ids"]
    return set().union(*(need(p) for p in ps)) if ps else set()
FBC = "fbc516c1-a6cb-5495-9d31-6e2bb45e8e67"
WATCH = ["fbc516c1", "56f68b40", "e7cbb87f", "658814de"]
hits = lambda req: [w for w in WATCH if any(x.startswith(w) for x in req)]
for route in F["routes"]["routes"]:
    aid = route["argument_id"]
    print(aid[:8], FBC in A[aid]["premise_statement_ids"], hits(needs_of(aid)))
STAGE1 = "8626f8a5-9531-5da7-9ebd-f901e74b1129"
for aid, a in sorted(A.items()):
    if aid in R and a["conclusion_statement_id"] == STAGE1:
        print(aid[:8], R[aid]["id"] in transcription, hits(needs_of(aid)))
start = [STAGE1] + [p for r in F["routes"]["routes"] for p in A[r["argument_id"]]["premise_statement_ids"]]
seen, stack = set(), start
while stack:
    x = stack.pop()
    if x in seen: continue
    seen.add(x)
    for bundle in derivations.get(x, []): stack.extend(bundle)
for x in sorted(seen):
    if S.get(x, {}).get("self_evident", {}).get("basis") == "observation": print(x[:8])
```

Output at this revision (route, direct fbc516c1 premise, structurally needed
watched statements; then stage-1 derivation, transcription, needed):

```text
8df2faad False []          88671579 False []          fa24c576 False []
e02bea79 False [e7cbb87f]  7217cf65 False [e7cbb87f]  c1834d8b False [e7cbb87f]
18dae702 False [e7cbb87f]  2b96f446 False [e7cbb87f]  100fd420 False [e7cbb87f]
db31cea1 True [fbc516c1]   d6e5072d False [e7cbb87f]  1c5edad9 True [fbc516c1]
93b55dd2 True [fbc516c1, e7cbb87f]   3d06eda4 True [fbc516c1, e7cbb87f]
7ce8ad4e True [fbc516c1, e7cbb87f]   abccd997 True [fbc516c1, e7cbb87f]
c80c6911 True [fbc516c1, e7cbb87f]   1b0b6233 True [fbc516c1, e7cbb87f]
87ba10fe True [fbc516c1, e7cbb87f]   846a7b31 True [fbc516c1, e7cbb87f]
44782677 True [fbc516c1, e7cbb87f]   57cedd02 True [fbc516c1, e7cbb87f]
3b0f4fa5 True [fbc516c1, e7cbb87f]   1a88e3e9 True [fbc516c1, e7cbb87f]
ac6c9243 True [fbc516c1, e7cbb87f]   34293f25 True [fbc516c1, e7cbb87f]
1deb1d29 False [56f68b40]  3357fa30 False [56f68b40]
stage 1:
0489c24b True []  0a639ec4 False [56f68b40, e7cbb87f]  0e8e37dc False []
1c154f2f False [56f68b40]  2bd7ee56 True []  3367bf93 False [56f68b40]
4f71236b False []  5d2b7c6e False []  5e8e6054 False [56f68b40]
661ce61d False [e7cbb87f]  678ff65f False []  72391d4d False [56f68b40]
8df25074 False [56f68b40]  92ab7c94 True []  acd6ada2 True [e7cbb87f, 658814de]
beec1dc1 False [e7cbb87f]  c98328f1 False [56f68b40]  ed7c588a False []
fc46b7f9 False [56f68b40]  fd1f7e75 False [e7cbb87f]
observation-basis floor items reached: fbc516c1
```
