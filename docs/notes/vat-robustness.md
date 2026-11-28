# Brain in a vat: robustness of the sensible-motion floor (Lane 6)

Owner direction 2026-11-28 (classic thought experiments as tests of implicit
principles). Analyst formulations, attribution deferred. Lean:
`TruthCore.Epistemology.VatRobustness` (vocabulary and finite
interpretations), `TruthCore.Results.Epistemology.VatRobustness` (results).
Spec: `specs/vat-robustness.toml`. Attempt `f2a1c6b0-7d3e-4b8a-9c51-6e0f2d4a9b17`.

## Question and standing of the vat

The floor item fbc516c1 (STMT-SOMETHING-IS-MOVED-IN-THIS-WORLD, "something in
this world is being moved; this is evident to the senses") is closed on the
observation basis by owner approval. Its criterion reasons say its sceptical
rivals are not refuted. The question here is which God-existence routes depend
on external-world perception, and whether a change in the subject's own
thinking can stand in for the perceived bodily motion as MOTION_1 (being moved,
reduction from potency to act).

The brain-in-a-vat case is used as a **robustness diagnostic**. Under the
Substantive Objection Standard it carries no evidential weight against
fbc516c1: it names no mechanism by which this perceiving fails, only that
perceiving could fail. Two further points keep the sceptic from being
dismissed unfairly or credited unfairly:

- The vat hypothesis does not deny fbc516c1's *content*. A brain stimulated by
  a running computer is a world in which things are moved. What the vat
  removes is the discriminating force of the *warrant*: the subject's
  perceivings would be the same whether or not the perceived bodies move.
- The recorded rivals that do deny the content (5d37dd2a McTaggart-style,
  f538ec85 Eleatic, cc003313 no general change) are not vat scenarios. A vat
  is not a recorded rival and none is added.

## Fixed meanings

| Term | Sense used | Record | Not to be confused with |
|---|---|---|---|
| evident | EVIDENT_1 perceptual datum (`PerceivesSomeAcquisition`), EVIDENT_2 first-personal datum (`OwnThoughtAcquisition`) | disambiguation e7ea2b70 | the Lean type of fbc516c1, which is only `∃ x r, MovedIn x r`; "evident to the senses" is its warrant |
| change | PRESENT_CHANGE_1, present acquisition on time-indexed possession (`PresentAcquisitionIn`) | definition 348efcc1, disambiguation b78ea957 | CHANGE_2 (opaque `Changes`), whose typed present reading is present variation (definition 5e748cf8, a registered weaker version) |
| motion | PRESENT_CHANGE_2 = MOTION_1, `MovedIn` (DEF-MOTION-AS-REDUCTION) | disambiguation b78ea957, DISAMB-MOTION | a mere present acquisition: the at-at interpretation has acquisitions and no `MovedIn` |
| thought | THOUGHT_2, occurrent-thought respect, read on the vehicle (definition 675e90a4) | disambiguation 694daf6b | THOUGHT_1 episode occurrence (`ThoughtOccurs`); opining (`Opines`, OPINING_2), the predicate of STMT-OPINION-IS-A-MOTION |
| bearer-real | acquiring r changes its bearer itself (definition 2f736415) | — | intrinsic property: a body coming to a place counts; becoming shorter than a growing neighbour (Cambridge change) does not |

## Computed dependency map

Computed from `truth frontier --json` and the corpus records at base
6a097c52f, with the semantics of `truth/src/bottlenecks.rs` and, separately,
with every intermediate conclusion expanded through its verified
non-transcription derivations (no intermediate conclusion assumed directly).
Script: `~/.cache/agent-work/weekend/vat/deps.py` (worker scratch, not a
repository tool).

**Root routes (28, `truth frontier --routes`).**

- **Need fbc516c1 (16):** the prima via and efficient-regress families:
  db31cea1, 1c5edad9, 93b55dd2, 3d06eda4, 7ce8ad4e, abccd997, c80c6911,
  1b0b6233, 87ba10fe, 846a7b31, 44782677, 57cedd02, 3b0f4fa5 (designated),
  1a88e3e9, ac6c9243, 34293f25. Each has fbc516c1 as a direct premise.
- **Do not use fbc516c1 or another observation-basis floor item (10):**
  8df2faad (cheapest), 88671579, fa24c576, e02bea79, 7217cf65, c1834d8b,
  18dae702, 2b96f446, 100fd420, d6e5072d (quarta via, fork, full-description,
  identity-witness and q11 families). They reach fbc516c1 only in some
  alternative chain. Seven of them (all but 8df2faad, 88671579 and fa24c576)
  structurally need e7cbb87f "some actual
  thing does not live (a stone)", an open existential premise with no floor
  basis whose example is an external body (see gaps).
- **Need the cogito population premise 56f68b40 instead (2):** 1deb1d29,
  3357fa30. 56f68b40 is supported from thought occurrence through the bearer
  route, which does not use perception.

**Stage 1, GOD_4 exists (8626f8a5), 20 verified derivations.** None
structurally needs fbc516c1: every stage-1 conclusion has a verified chain
avoiding it. Eight need 56f68b40. Five need e7cbb87f (661ce61d, 0a639ec4,
fd1f7e75, beec1dc1, and the transcription acd6ada2, which also needs 658814de
"there are natural bodies…", an external-world existential). A
survey of the leaves on stage-1 chains whose labels begin with an existential
phrase ("Some", "Something", "There", "At …") found the observation basis on
fbc516c1 only (a label heuristic, not a semantic classification).

So the dependence on external-world perception is concentrated: the prima via
and efficient-regress root routes rest on fbc516c1 and its observation
warrant; the other root routes and every stage-1 conclusion have chains that do
not.

## The bridge CHANGE → MOTION_1, typed

A bare bridge from the opaque CHANGE_2 to MOTION_1 (`∀ x, Changes x → ∃ r,
MovedIn x r`) cannot be typed substantively and is false on intended
instances: CHANGE_2 includes relational change, and Socrates becoming shorter
than Theaetetus because Theaetetus grows is a change of Socrates in a relation
without his being reduced from potency to act in anything. That is an
established counterexample on the intended reading, not a hypothetical. The
typed bridge therefore works on time-indexed possession and restricts to
bearer-real respects. It has two transfer premises:

- 045b1258 `PresentAcquisitionWasAble`: what comes to have a bearer-real
  respect within the present was earlier able to have it (anti-Megarian).
- 8c406b05 `PresentPassageIsBeingMoved`: a present passage, in a bearer-real
  respect, from unexercised capacity (able and not having, the Θ.6 reading of
  potency) to possession is a being moved. This is the sense bridge
  PRESENT_CHANGE_1 → MOTION_1, declared in `sense_bridges` of both supports.

Two supports of fbc516c1 use them (both zero-axiom):

| Support | Argument / result | Datum premises | Shared |
|---|---|---|---|
| first-personal (EVIDENT_2) | 8f0e8add / 5424b18c `movedOfOwnThought` | 981f3cb0 the subject's thinking acquires a THOUGHT_2 respect within the present; 39791943 THOUGHT_2 respects are bearer-real | 045b1258, 8c406b05 |
| perceptual (EVIDENT_1) | 60849964 / 520c5979 `movedOfPerception` | 0dd8dfd1 the subject perceives some being acquiring some respect; 20ab4640 such perceivings are veridical; d4653e5b perceived respects are bearer-real | 045b1258, 8c406b05 |

The weak datum 150f4bc2 (the subject's thinking *varies*, the typed present
reading of F3 for one's own thinking) gives 981f3cb0 with the onset premise
e97f584f (argument a9bc617d, result 35c6dda3). 981f3cb0 strengthens 150f4bc2
(registered; verification cd8857dd, strictness 89d14255). The thought support
records `strong_version_needed`: a mere cessation gives no passage from
capacity to possession.

**Finite interpretations (result 89d14255, `controls`).** Beings, respects and
times over `Bool`:

- *Disembodied thinker:* the subject perceives a body arriving that never
  arrives (20ab4640 fails); its thought arises; the first-personal support goes
  through and the subject, not the body, is moved.
- *Static mind:* no thought arises; nothing is moved; all other premises hold.
- *At-at:* the thought arises from capacity; nothing is moved; 8c406b05 fails
  and its rival 99612449 holds.
- *Megarian:* able only when having; 045b1258 fails; nothing is moved.
- *Cambridge:* the thought respect is not bearer-real; 39791943 fails; nothing
  is moved.
- *Cessation only:* the thinking varies by ceasing; 981f3cb0 and e97f584f fail;
  nothing is moved.

Each premise of the first-personal support is therefore needed in a stated
interpretation, and the vat interpretation separates the two supports.

## Re-presentation probe (both sides)

Result 6f6bf871 (`probes`) proves, for any carriers with two distinct ordered
present times:

1. With possession, ability and bearer-reality free, "some bearer-real present
   acquisition" plus the two transfer premises is **equivalent** to
   fbc516c1's content. That step alone would restate the conclusion: its
   witness (possession true exactly of the moved pair at the later time) is an
   intended model whenever the moved thing is acquiring its respect, which is
   what being moved in a respect involves. No argument uses that step alone.
2. The full first-personal bundle is recoverable from the conclusion only by
   making the moved being the subject and its moved respect a thought respect.
3. The full perceptual bundle is recoverable only by positing a perceiving of
   exactly that acquisition.

In 2 and 3 the witness is not an intended model of the recorded meanings in
general: a stone being heated has no occurrent-thought respect, and an
unperceived motion has no perceiving. The datum is a substantive middle term
on both sides, so neither support is marked `restates_conclusion`. The two
supports get the same treatment, and their warrant lies in their data.

## What changed in the judgment

- **Perception never delivered MOTION_1 by itself.** On the perceptual
  support, the senses give at most a present acquisition (the ball comes to a
  place). That it is a reduction from potency to act needs the same two
  transfer premises. DISAMB-MOTION's resolution ("Aristotle's physical change is one kind of
  such reduction, so the observation premise holds on either reading")
  assumes that observed physical change is a reduction from potency to act,
  which is what the transfer pair states for bearer-real present
  acquisitions.
  This is an identified implicit bridge in the reading of fbc516c1, not an
  objection to its truth.
- **Replacing the perceptual datum by the first-personal one** costs 39791943
  (thought respects are bearer-real) and the actual succession asserted by
  981f3cb0. It removes the dependence on 20ab4640, the only premise the vat
  targets. All 16 routes that need fbc516c1 survive the vat diagnostic on the
  first-personal support, conditional on 981f3cb0, 39791943, 045b1258 and
  8c406b05.
- **Is thought change MOTION_1?** Yes, under 8c406b05 and 045b1258, for an
  arising occurrent thought in the present. The definition of MOTION_1 already
  lists "a knower passing from not contemplating to contemplating" as an
  instance. The new support differs from the existing transcription 4c85f520,
  whose premise STMT-OPINION-IS-A-MOTION makes *holding* an opinion a being
  moved; here only the *onset* of a thought from unexercised capacity is.
  McTaggart's reply (`AppearingsDoNotChangeReading` with
  STMT-MOTION-IS-A-CHANGE) denies that opinion is a motion. Against the new
  support it must deny the datum 981f3cb0 instead, that is, actual succession
  in one's own thinking.

**Overall provisional assessment.** Under the first-personal support the
dependence of the prima via family on external-world perception is removable.
The remaining burden is the same pair of transfer premises that the perceptual
support already needed, plus bearer-reality of thought respects. Strongest
standing rivals:

- the at-at account of change (99612449), which denies 8c406b05 for perceived
  bodily change and thought alike and so does not discriminate between the
  supports;
- for the datum, McTaggart's denial that appearers change.

Neither is refuted here. This is a qualified provisional judgment: it changes
no closure. fbc516c1 remains closed on its observation basis, and the new
premises are bare.

## Gaps and next tests

- 981f3cb0's warrant: a performed inference that passes from premises to a
  newly judged conclusion is an arising thought. A retorsion of the *acquired*
  denial of succession is typable, but it leaves a timelessly held denial (the
  McTaggart 1927 move) untouched. Not done.
- 8c406b05 against the at-at account: find a consideration that discriminates
  between them. A passage from capacity to possession that is not itself an
  actuality of the potential as such leaves the "becoming" unexplained, which
  is the Physics III.1 consideration. It is unformalized; the existing
  `BeingMovedIsActualizationOfPotencyReading` could be composed in.
- e7cbb87f (some actual thing does not live) is an open existential leaf of
  seven non-prima-via root routes and five stage-1 derivations. In the vat
  scenario it is true (the vat and the computer do not live). In a bare-mind
  scenario it holds only if some non-living actual item, such as an episode,
  is in the carrier. This is the next vat-robustness test for the quarta via
  family.
- No `strength_comparison` certifies the difference between 981f3cb0 and
  150f4bc2: the natural delta ("some thought respect is gained") is the strong
  version itself, which the delta guard rejects.
- Time-indexed `HasAt`/`CanBeAt` have no registered adapter to the untimed
  `InAct`/`CanBe` of the act-potency vocabulary. The supports conclude only
  `SomethingIsMovedReading MovedIn` for the shared `MovedIn`.
