# Greek audit #388: dispositions of the unresolved findings (#1557)

Triage of every finding of the Greek-source audit
[#388](https://github.com/moritzbrantner/truth-core/issues/388) that the audit did not
mark fixed, against `main` at 8b9d86100 (2026-11-28) and the branch
`consistency/greek-audit-1557`. Finding IDs are the audit's legacy names; locators are
Bekker pages. "Fixed" means the defect the audit names is gone from the current
record; "partly fixed" means some of it is. Owners: #338 (typed Physics and infinity,
Zeno and opaque-atom re-formalization; its predecessor #8 is closed), #1114 and #1233
(definition use and sense coverage), #1214 (transcription classifier shape). Frozen
Challenges are not edited; Lean defects in legacy readings are revised-claim items,
served by typed sibling statements and new results.

Owner scope (review P2-d): #338's acceptance criteria cover infinity, continuity, Zeno and the regress. Rows outside them (place, void, time as number of motion, teleology, craft, modal prose, Met IV.7 docs, Mathlib substitutes, VIII.5 pinning) are assigned to a #1557 typed Physics follow-up rather than to #338; #338 keeps row 7 (already fixed in the typed reading) and rows 17, 18, 19, 22 (its part), 25, 31, 39, 40 and 44, listed in one comment on #338.

The attempt record for this triage is `corpus/attempts/` entry "Greek audit #388
dispositions and three typed repairs (#1557)".

## The three named items

| # | Finding | Locator | State | Owner | Evidence and change |
|---|---|---|---|---|---|
| N1 | ARIST-PHYS-225A-225B-ONLY-SUBJECT-TO-SUBJECT-MOTION: change/motion equivocation, missing "every motion is a change" | V.1, 225a34-225b3 | fixed by typed revision (legacy frozen) | #1557 | New disambiguation "Aristotle's kinesis: change in general versus motion strictly" (KINESIS_1 `Metabole`, KINESIS_2 `Kinesis`, distinct Lean wrappers in `TruthCore.Greek.Aristotle.Physics.Typed.ChangeKinds`). Typed argument "Every KINESIS_2 motion is from a subject to a subject, from the three kinds of change" lists the sourced premise "Every KINESIS_2 motion is a KINESIS_1 change" (225a34, passage read) as its `sense_bridges` premise. Omission control: without the bridge a "motion" from nonsubject to nonsubject satisfies the other premises and falsifies the conclusion. The legacy argument and its three statements now link the disambiguation; the legacy argument meaning and result description record the equivocation and point to the revision. Re-presentation (#2190): with the change classifier free the premises hold exactly when the conclusion does. The witness change := motion is no intended model, but V.1's own taxonomy (change := motion or corruption or generation, `secondWitness`, found by the independent review) counts generation and corruption as changes and not motions and coincides with KINESIS_1 on non-accidental changes if every non-accidental subject-to-subject change is a motion (225b1-3, V.2). The result is therefore marked `restates_conclusion` (lemma `premisesIffConclusion`): connected only, no independent warrant. The fix is the sense split and the explicit bridge. Spec `specs/greek-v1-change-kinds.toml`. |
| N2 | STMT-EXTERNAL-LOCOMOTION-HAS-FOUR-MODES: conjunction instead of disjunction | VII.2, 243a15-18 | fixed by typed revision (legacy frozen) | #1557 | Typed module `Typed.LocalMoverContact` over the VII.1 vocabulary (`IsLocal`, `MovesIn`, `MovesPrimarily`, `Touches`): four kinds as a disjunction, one case premise each (pulling and pushing 244a4-b1; twirling as pulling or pushing some part, the weakest form of 244a2-4, passed to the whole only through the explicit open sense bridge of the PULL_OR_PUSH disambiguation (part-directed versus whole-directed); carrying an analyst case premise. The internal mover (`MoverIn`) and V.1's terminus sense of 'subject' have their own definition records). Control: a carrying-only locomotion satisfies the disjunction and falsifies the conjunctive reading; without the carrying premise the conclusion fails. The legacy claim ARIST-PHYS-243A15-FOUR-MODES-A is revised to state the typed disjunction; it only `supports` the legacy conjunctive statement, with the gap note. Second argument: the VII.1 contact premise STMT-PRIMARY-LOCAL-MOVER-TOUCHES by VII.2's cases, with the source's own touching premise for pulling and pushing (244a14-b1) and the open contact bridge only for the inner-mover and carrying cases. Its re-presentation probe needs the kinds assigned by fiat, so it is not marked as restating: a conditional support option for that premise (horizontal link VII.2 to VII.1). An earlier single-application composition through the open bridge alone (review R1, a transcription) was replaced by it. Spec `specs/greek-vii2-local-mover-contact.toml`. |
| N3 | ARIST-PHYS-250A-ZENO-MILLET-SOUND: actual negation where the source has possibility | VII.5, 250a19-21 | still present in Lean; prose gap recorded; typed fix specified, not added | #1557 (blocked) | Source read: "οὐδὲν γὰρ κωλύει μὴ κινεῖν τὸν ἀέρα … ὃν ἐκίνησεν πεσὼν ὁ ὅλος μέδιμνος". Exact fix, as in 250B: over cases `Case` and parts `Part`, premises `∀ c p, Sounds c p → MovesAir c p` and `∃ c p, ¬ MovesAir c p`, conclusion `¬ ∀ c p, Sounds c p` (Zeno's thesis is not guaranteed). Its probe: with `MovesAir` free the premises are equivalent to `∃ c p, ¬ Sounds c p`; not an intended model (sounding and moving the whole's air differ). Blocked: it serves no root route, and a new result off every route fails the result-placement gate (`truth orphans --gate`) unless a plan names a real root-route target; none exists for VII.5's threshold principle. Reopen when a root-route argument uses VII.5's power-threshold principle or the Zeno campaign types the VII.5 millet argument itself (typed Zeno modules already exist for other arguments). The gap is recorded on the conclusion statement and in the legacy result description. The stating claim on the possibility premise (VII.5, 250a20-23) still overstates its bound Lean; it is left as it was, because a `supports` conversion needs a faithful stating target. A cheaper path than the full remodel would supply one: a narrower possibility statement (some admissible case in which a part does not move the air) stated by this claim, with a `supports` relation to the legacy statement; it needs its own placement or plan, like the remodel. |

## Section 1: overclaim, unstated reading, Lean/prose gap

| # | Finding | Locator | State | Owner | Evidence |
|---|---|---|---|---|---|
| 1 | ARIST-MET-993B-CAUSE-MOST-SUCH-A / STMT-CAUSE-OF-QUALITY-IN-ANOTHER-IS-MORE-SUCH: synonymy condition dropped | Met II.1, 993b24-26 | partly fixed | #1114 | Claim now reads a conservative pairwise synonymous reading; weaker siblings STMT-SYNONYMOUS-CAUSE-OF-QUALITY-IS-MORE-SUCH and -AT-LEAST-AS-SUCH with DEF-SHARED-DEFINING-ACCOUNT exist; DISAMB-BEING-UNIVOCITY no longer says "none passes from one sense to the other". Remaining: no DEF named for synonymous causation sourced from 993b (the shared-account definition is stipulative). |
| 2 | STMT-PILOT-JESUS-CLAIMS vs STMT-JESUS-CLAIMED-DIVINE-AUTHORITY-AND-ROSE: no relation | Mark 14.61-64 | still present | Lane B; deferred research phase | No relation between the two records; five `supports` relations reach only the pilot statement. Deferred by the 2026-11-17 focus on God's existence. |
| 3 | `frontier` reports textual-report support as `[sourced]` (report-supported depth) | tooling | owned elsewhere | #1214 | Tooling item; not a Greek-record defect. |
| 4 | ARIST-PHYS-223B-DISTINCT-SIMULTANEOUS-MOTIONS-SHARE-TIME: "completed together" dropped | IV.14, 223b | still present (prose notes gap) | #1557 (typed Physics follow-up) | `DistinctSimultaneousMotionsShareSameTimeReading` is still `MotionsAreDistinct → MotionsShareOneSameTime`; revised-claim item for the typed campaign. |
| 5 | ARIST-PHYS-240A-STADIUM-INFERENCE-INVALID: paralogism disambiguation | VI.9, 240a | still present | #1114/#1233 | No paralogism or validity/soundness disambiguation record exists; atom name `StadiumInferenceValid` kept. |
| 6 | ARIST-PHYS-241B-242A-EVERY-MOVING-MOVED covers only the per-se branch | VII.1, 241b24-242a | still present | #1557 (typed Physics follow-up) | Argument has 3 premises; STMT-NO-INTERNAL-MOTION-PRINCIPLE-REQUIRES-OTHER-MOVER is still not among them; frozen Challenge. |
| 7 | ARIST-PHYS-242B-243A-MOVED-MOVER-SERIES-HAS-FIRST: contact as a separate premise | VII.1, 242b24-26 | fixed in the typed reading | #338 | The typed reading STMT-PRIMARY-LOCAL-MOVER-TOUCHES is its own premise of the typed regress; this branch adds a conditional support option for it by VII.2's cases (N2). The legacy transcription stays. |
| 8 | Modal prose over plain negated atoms (PRIMARY-SELF-LOCATION-IMPOSSIBLE, NO-MOTION-IN-SEPARATED-VOID, VOID-CANNOT-MOVE, FINITE-VOID-TRAVERSAL-IMPOSSIBLE, PLACE-IS-NOT-BODY, COMPOSITE-INFINITE-PRINCIPLES-NOT-KNOWABLE, NATURAL-PRINCIPLE-COUNT-NOT-ONE, PREDECESSOR-NO-GENERATION-FROM-BEING) | Physics I, IV | still present | #1557 (typed Physics follow-up) | Paraphrases still say "can", "cannot", "impossible" over opaque atoms; the audit itself assigns these to the typed re-formalization. |
| 9 | STMT-COUNTED-OR-COUNTABLE-NUMBER-REQUIRES-COUNTER: modal collapsed | IV.14, 223a | still present | #1557 (typed Physics follow-up) | Paraphrase "If there can be no counter, there can be nothing counted"; Lean unchanged. |
| 10 | STMT-ONLY-SOUL-INTELLECT-CAN-COUNT: no exclusivity in Lean | IV.14, 223a | still present | #1557 (typed Physics follow-up) | Paraphrase "Only soul …"; Lean unchanged. |
| 11 | STMT-EXTERNAL-CONTAINING-BODY-CONDITION: universal prose, instance Lean | IV.5 | still present | #1557 (typed Physics follow-up) | Paraphrase "A body is in place exactly when …"; Lean unchanged. |
| 12 | STMT-CONTAINER-CONTAINED-DIFFER-IN-ACCOUNT, STMT-NATURAL-ERRORS-COMPATIBLE-WITH-TELEOLOGY: doc says more than the claim | IV.3; II.8 | still present | #1557 (typed Physics follow-up) | Paraphrases unchanged. |
| 13 | STMT-BUILDING-ART-MOST-PRECISE-CAUSE: normative "should" | II.3 | still present | #1557 (typed Physics follow-up) | Paraphrase "should reach the building art"; Lean atom. |
| 14 | INF-ARIST-PHYS-PHYSICAL-FOUR-CAUSES: why-answers identified with causes | II.7 | still present | #1114/#1233 | Inference meaning unchanged; needs a why/cause disambiguation. |
| 15 | Bridges dropping an antecedent condition (ART-NATURE-ERROR-ANALOGY, NATURAL-REGULARITY-IMPLIES-TELEOLOGY, BODILY-PLACE-WOULD-DUPLICATE-BODIES, CRAFT-ANALOGY-TRANSFERS-MATTER-FORM-KNOWLEDGE) | II.2, II.8, IV.1 | still present | #1557 (typed Physics follow-up) | Paraphrases and opaque Lean unchanged ("to the appropriate extent" in prose only). |
| 16 | STMT-GOAL-RATHER-THAN-SOURCE-GROUNDS-MOTION-CONTRARIETY: comparative prose, sufficiency Lean | V.5 | still present | #1557 (typed Physics follow-up) | Unchanged. |
| 17 | STMT-TIME-AND-MAGNITUDE-CONTINUOUS: particular consequent bound to universals | VI.2 | still present | #338 | Unchanged. |
| 18 | STMT-NO-INDIVISIBLE-CAN-MOVE-PER-SE: point premises, conclusion about every indivisible | VI.10 | still present | #338 | Unchanged. |
| 19 | ZENO-ARROW-STATIONARY: "time composed of nows" hidden in the bridge | VI.9, 239b8-9 | still present | #338 | Two premises; no separate time-of-nows premise. |
| 20 | AQUINAS-IN-PHYS-VII-L2-SERIES-HAS-FIRST: "same proposition" while including "immovable mover" | In Phys. VII, l.2 | still present | Lane A (record-only fix possible) | Interpretation still says "Read as the same proposition as … ARIST-PHYS-242B23-SERIES-HAS-FIRST-A" after quoting "a mover that is immovable". Lane A file; not edited here. |
| 21 | MetaphysicsIV7.lean doc "equivalent to excluded middle" and ContradictoryPairDecidedOnStates "derived rather than assumed" | Met IV.7 | partly fixed | #1557 (typed Physics follow-up) | The module docstring no longer has the unconditioned phrase; line 74 still says "derived rather than assumed". Lean doc edit outside this branch's scope. |

## Section 2: transcriptions and opaque atoms

| # | Finding | State | Owner | Evidence |
|---|---|---|---|---|
| 22 | 957 opaque-atom Physics readings (place, void, time, chance, teleology, alteration besides infinity/Zeno) | still present | #338 (infinity, continuity, Zeno); #1557 typed Physics follow-up (the rest) | Typed modules now cover III.3, VII.1, VIII.4-5 (`Typed.Motion`), capacity, cosmic change, Zeno, and in this branch V.1 and VII.2; the rest are opaque. |
| 23 | `frontier` counts opaque-atom conclusions as `proved` | fixed (tooling) | #1214 | Every legacy Greek transcription carries `"transcription": "opaque_atoms"`, and closure/orphans treat it as a transcription (rule (d)); classifier shape remains #1214. |

## Section 3: definitions and disambiguations

| # | Finding | State | Owner | Evidence |
|---|---|---|---|---|
| 24 | κίνησις vs μεταβολή | fixed | #1557 | New KINESIS disambiguation (N1). |
| 25 | Physics "infinite" | still present | #338, #1233 | DISAMB-INFINITY covers the divine and idea-frame senses only; no Aristotelian privative/untraversable/potential/actual senses. |
| 26 | "Nature" (matter vs form) | still present | #1233 | No such disambiguation. |
| 27 | "Void"; "place" (region vs boundary) | still present | #1233 | No such disambiguation. |
| 28 | τύχη vs αὐτόματον | still present | #1233 | The CHANCE disambiguation (CHANCE_1-3) concerns the will-versus-chance batch, not Physics II.4-6. |
| 29 | Time as number of motion, now, rest-through-time; contrary, continuous/contact/succession, primary time | still present | #1233 | No such disambiguations; this branch adds a stipulative "nothing between" definition kept distinct from touching. |
| 30 | Aristotle's καθʼ αὑτό motion vs DEF-PER-SE-ORDERED-SERIES | still present | #1233 | DISAMB-PER-SE has PER_SE_1-5, none for Aristotle's per se motion. |
| 31 | Locomotion-only scope VI.7 to VII.1 | partly fixed | #338 | `IsLocal` guards the typed VII.1 readings; the legacy VI.7 readings are opaque. |
| 32 | Met IV.7 terms; Met IV.1 being and kath' hauto | still present | #1233 | No disambiguations. |
| 33 | *Categories* "said of" / "in a subject" | partly fixed | #1233 | DEF-CATEGORIES-SUBJECT-RELATIONS and DISAMB-BEARS-INHERES-SUPPORTS keep In and SaidOf apart from support; DISAMB-PREDICATION-OF-DIFFERENTIA covers "said of" for differentiae. |
| 34 | Timaeus γένεσις | still present | #1233 | No disambiguation. |
| 35 | DEF-MORE-IN, DEF-CAUSE-OF-PERFECTION sourced only from Aquinas; DEF-SYNONYMOUS-CAUSE | partly fixed | #1114 | Both still cite only ST I q.2 a.3 claims; the synonymy content now lives in DEF-SHARED-DEFINING-ACCOUNT (stipulative). |
| 36 | Blanket linking of all 29 Platonic/Third-Man DEFs | still present | #1114 | Statements such as STMT-THIRD-MAN-FORMATION, STMT-PARTICIPATION-NO-CIRCLE still link 29 definitions each (69 statements in that family). Mechanical per-statement trimming needs a use-level review: #1114. |

## Section 4: reuse

| # | Finding | State | Owner | Evidence |
|---|---|---|---|---|
| 37 | ARIST-PHYS-218B-219A-TIME-BELONGS-TO-MOTION takes proved STMT-TIME-IS-NOT-MOTION as a premise | still present | #1557 (typed Physics follow-up) | Premise still listed; frozen Challenge. |
| 38 | ARIST-PHYS-211B-212A-PLACE-CONTAINING-BOUNDARY restates STMT-PLACE-NEITHER-FORM-NOR-MATTER | still present (other form) | #1557 (typed Physics follow-up) | Premises are STMT-FOUR-PLACE-CANDIDATES and STMT-FORM-MATTER-INTERVAL-EXCLUDED; the restatement sits in the latter. |
| 39 | STMT-PRIMARY-NOW-NOT-DIVISIBLE restates STMT-PRIMARY-NOW-INDIVISIBLE; STMT-NOTHING-CAPABLE-OF-MOTION-IN-NOW rests on STMT-NOTHING-MOVES-IN-NOW | still present | #338 | No relation between either pair. |
| 40 | Doc of STMT-PROPOSED-FIRST-CHANGED-PART-HAS-EARLIER-SMALLER-PART embeds VI.4 | still present | #338 | Unchanged. |
| 41 | Two `Explanation` structures with `AsymmetricGround` (STMT-PARM-ASYMMETRIC-GROUND ≈ STMT-PARTICIPATION-ASYMMETRY) | still present | #1233 | No relation; the two differ in status (one a source reading, one an unattributed norm), so a proved equivalence over a shared structure is needed, not a bare link. |
| 42 | Mathlib substitutes (consCases/pairCases, AsymmetricGround, RankedGround, UnboundedForms, duplicate `NeZero 4`) | still present | #1557 (typed Physics follow-up) | P3; unchanged. |
| 43 | Relate moved-by-something / by-another family | still present | #1233 | No relations among STMT-EVERY-MOVING-THING-MOVED-BY-SOMETHING, STMT-NOTHING-MOVES-ITSELF-PRIMARILY-SO-MOVED-BY-ANOTHER, STMT-WHATEVER-IS-MOVED-IS-MOVED-BY-ANOTHER. |
| 44 | Relate STMT-MOVED-MOVER-SERIES-CANNOT-LACK-FIRST with per se series well-foundedness | still present; plan recorded | #338 | No relation; this branch records the exact missing bridge as connection plans on the VII.2 conclusion and on STMT-PRIMARY-LOCAL-MOVER-TOUCHES. |
| 45 | STMT-ZENO-ARROW-AT-REST-IN-EVERY-NOW contradicted by STMT-NOTHING-RESTS-IN-NOW, unrecorded | fixed | #1557 | New `attacks` relation from "Nothing rests in the now" to the arrow premise, with target, mechanism and VI.3 justification. |
| 46 | STMT-VOID-EXISTS vs STMT-SEPARATED-VOID-DOES-NOT-EXIST, scope mismatch of the 213B/214A bridges | still present | #1557 (typed Physics follow-up) | No relation; the scope difference (void in general vs separated void) is real, so they are not contradictories without a scope bridge. |

## Section 5: gaps

| # | Finding | State | Owner | Evidence |
|---|---|---|---|---|
| 47 | ARIST-MET-II-2 (994a1-19) pinned without claims | still present | #1557 follow-up (source research) | Passage in `corpus/passages/aristotle-metaphysics-causal-regress.json`; no claim has a Met II.2 locator. Natural source for STMT-NO-INFINITE-PER-SE-EFFICIENT-CAUSE-SERIES. |
| 48 | *Physics* VIII.5 stick and hand not pinned | owned elsewhere | #1557 (typed Physics follow-up) | Typed VIII.5 readings exist in `Typed.Motion`; pinning not checked here. |

## Counts

Named items: 2 fixed by typed revision, 1 blocked with the fix specified. The other
48 rows (several group more than one record): fixed 4 (one in the typed reading only,
one in tooling), partly fixed 5, still present 37, owned elsewhere 2. Owners: a #1557
typed Physics follow-up 17 (one shared with #338), #338 10 (one shared with the
follow-up, one with #1233), #1233 or #1114 15, #1214 2, #1557 2 (both fixed here),
Lane A 1, Lane B 1, a #1557 source follow-up 1.
