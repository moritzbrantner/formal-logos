# Maximal truth to maximal being from a one-way comparison (#1840)

Lemma DAG Graph 4 of the blueprint pilot #1832, God-existence stage of #143. Base: main `a320ec4bd`. Formal content: `TruthCore/Case/Catholicism/MostTrueOneWayBridge.lean` and its results module; records from `specs/most-true-one-way-bridge.toml`. Attempt `2b1d7c60-4a4e-4f43-9a0c-1840a0e1b7d2`.

## Question

Can `MostTrueIsMostBeingReading` (statement `101bdd62`, *quae sunt maxime vera, sunt maxime entia*) follow from the existing q.4 a.1 ad 3 premise `ActualityOnlyInsofarAsBeingReading` (`7067553d`) and only the one-way comparison `MoreIn esse x y → MoreIn verum x y`, instead of the full truth/being agreement `AsToBeingSoToTruthReading` (`5a948c37`)?

## Formal outcome

- **Derivation (yes).** `mostTrueOfActualityAndOneWay` (argument `d42d6c33`, result `77295be3`) proves the target over the grades frame from `7067553d` and the new open statement `568508e2` (*whatever is more a being than another is more true than it*). It factors through `mostTrueOfTruthOnlyWithBeing`, which uses only the instance of `7067553d` at the respect of truth. The issue's sketch was correct and the direction matters: a maximum is preserved by reflecting an attempted being-exceedance into a truth-exceedance.
- **Exact characterization.** `mostTrue_iff_oneWayAtTruthMaxima`: given truth only with being, the target is equivalent to the one-way comparison restricted to maxima in truth. So the global one-way premise is the target's own condition plus its extension to things that are not maximal in truth. An objection to the one-way comparison that does not apply at a maximum in truth does not bear on the target.
- **Strength order.** `5a948c37 strengthens 568508e2` (relation `2ba15206`, backing result `263874f4`, strictness result `1f9b3059` control 1). In the strictness model both comparatives are irreflexive and transitive in every respect (checked in control 1), and there is a maximum in truth, so the separation does not depend on a degenerate comparative. `truthOnlyWithBeingOfAsToBeingSoToTruth` shows that the old proof `a24d0c25` uses exactly these two pieces of the full agreement. `8542e377` records `strong_version_needed`: alone, the one-way comparison does not give being to a maximum in truth (control 3).
- **Controls** (`1f9b3059`, checked by `decide`): omitting the one-way comparison reuses `QuartaViaMaximumControls.CrossedTops` (actuality holds, target fails); omitting actuality, something has truth without being. The **converse direction** (more true, therefore more a being, the Graph 1 input of #1837) with actuality does not give the target (control 4). In control 5, truth only with being and the full agreement both hold, with something true, while actuality fails: neither entails actuality.
- **#2190 probe.** The result has no selector, representation or unrecorded middle-term parameter: `InAct`, `MoreIn`, `esse` and the truth respect are the frame's recorded primitives. At matched parameters the target entails neither premise (controls 6 and 7: the target holds while the one-way comparison fails, and while actuality fails with a maximum in truth). Not a restatement, not a transcription (both premises are used and neither has the target as consequent). No `restates_conclusion` marker.
- **Bundle comparison.** The new bundle {`7067553d`, `568508e2`} is not weaker than {`5a948c37`} as a whole: the full agreement does not entail `7067553d` (control 5), and the new bundle does not entail the full agreement (control 1). The proof uses two pieces of the full agreement: truth only with being, and the one-way comparison. Both are entailed by `5a948c37`. They are not logically minimal: by `mostTrue_iff_oneWayAtTruthMaxima`, the comparison is needed only at maxima in truth. Truth only with being is kept in Lean, not as a corpus statement, because the route reuses `7067553d`, which already sits on the quarta via's root routes. So the new route adds exactly one open premise to those routes.

## Warrant of the one-way comparison

**Positive case, shared by both versions.** Truth said of things is the thing's standing toward an intellect: its knowability in itself (TRUE_3 reading; the Lean respect is a thin TRUE_7 parameter, and this bridge stays open per `docs/notes/source-fidelity-1849.md`). ST I q.16 a.3 (*unumquodque inquantum habet de esse, intantum est cognoscibile*, claim `191c4ad9`) relates knowability to being by a proportion. That one text supports both versions, under two readings:

- *Grounding (monotone) reading:* being grounds knowability, so more of the ground gives more of what it grounds. This gives the one-way comparison.
- *Exact-proportion reading:* being is the sole measure of knowability, so the converse also holds. This gives the full agreement. The corpus already reads q.16 a.3 this way: `2a0e7f12` is a biconditional, and argument `2db4a37a` (result `b4c974bf`) derives `5a948c37` from `1568610e` and `2a0e7f12`.

So the weak version has no textual support that the strong one lacks. Its gain is a **narrower commitment**: the route no longer needs the claim that being is the sole source of knowability, only that it is a monotone ground of it.

Argument `7e6d8635` (result `173125e4`) derives the one-way comparison from two OPEN statements: `c292731f`, the being→intelligibility half of `2a0e7f12`, and `9e96435c`, the intelligibility→truth half of `1568610e` ([the weakened intelligibility route](#the-weakened-intelligibility-route-next-test-1)). This is a **weakening of the existing route `2db4a37a`**, in the same argument family, not support from another family. Different presentations of one assumption are not additional evidence.

Navigation lead, not read here and not attributed: ST I q.12 a.1 co. reportedly argues from *pure act* to *maximally knowable in itself*. Materialize it before any claim.

**Rivals, judged by the Substantive Objection Standard.**

1. *Flat conformity.* Read truth of things as each thing's conformity to its own exemplar (q.16 a.1, *aurum verum*). Every being then conforms fully, there are no truth grades, and the one-way comparison fails wherever being is graded. This defeats both versions. It also defeats the Fourth Way's premise that grades of truth are found in things (`a9622441`).
2. *Within-kind graded conformity* (the stronger variant, invited by the corpus's own definitions). `b412016a` reads a true natural thing as realizing its proper nature according to the divine intellect's exemplar. `aad0156a` reads more true as more fully realizing the intelligible nature *under consideration*. On this reading truth is graded within a kind but not compared across kinds, while esse is compared across kinds.
   - *Target:* `568508e2`, and through `mostTrue_iff_oneWayAtTruthMaxima` the target `101bdd62` itself. A perfect member of a lower kind is maximal in truth but not in being.
   - *Mechanism:* no cross-kind truth comparisons, while esse is compared across kinds.
   - *Justification:* the two corpus definitions just quoted.
   - *Relevance:* it applies at maxima, so it bears on the target.
   - *Cost:* it keeps `a9622441`, since grades of truth exist within kinds. So the rival does not pay the price that flat conformity pays.
   - *Counter-consideration:* ST I q.17 a.1, where relative to the divine intellect nothing is false. This bears on whether truth of things admits any shortfall, not on cross-kind comparison, so it does not settle the variant. It is a lead and has not been materialized here.
   - *Discrimination:* it defeats the full agreement as well (whose comparative clause would then also fail across kinds), so it does not discriminate between the weak and the strong version. It is a live reading of TRUE_3 itself, recorded, not refuted.
3. *Knowability to us.* What is more in being can be less knowable to us (the bat-eyes simile of Metaphysics II.1, 993b9-11, the chapter Aquinas cites; divine incomprehensibility). The mechanism is real for knowability *quoad nos*. It breaks both directions equally, and it does not apply to truth of things as knowability in itself. It does not discriminate, and it fails relevance (criterion 4) for the TRUE_3 reading.
4. *Against the converse only:* no substantive objection was identified at the knowability-in-itself reading. Abstracta that are more intelligible to us but less in being are again a *quoad nos* case.

**Provisional assessment.** The one-way comparison is a strictly weaker sufficient premise. With `7067553d` it supports `101bdd62`. Its positive warrant is the grounding reading of q.16 a.3. The full agreement rests on the same text, read as an exact proportion, so the weaker version is preferable only as the narrower commitment. Both stay conditional on two open bridges: (i) the TRUE_3 / knowability-in-itself interpretation of the truth respect, and (ii) the monotone reading of grounding. Revision conditions:

- A case, at the knowability-in-itself reading, of x more in act than y without being more knowable in itself would defeat the one-way comparison.
- A defended within-kind or flat conformity reading of the Fourth Way's verum would defeat the truth step under both versions.

## The weakened intelligibility route (next test 1)

Formal content: `TruthCore/Case/Catholicism/IntelligibilityOneWayHalves.lean` and its results module; records from `specs/intelligibility-one-way-halves.toml`; attempt `380ad280-92fb-4fff-a65c-c98f5193abe2`.

- **Derivation.** Argument `7e6d8635`, result `173125e4` (`oneWayOfIntelligibilityHalves`): `c292731f` (whatever is more a being than another is more intelligible than it) and `9e96435c` (whatever is more intelligible than another is more true than it) give `568508e2` by chaining the two comparatives through the respect of intelligibility. No converse direction and no presence clause is used. With `7067553d`, the existing derivation `d42d6c33` then gives `101bdd62`. So a route from the q.16 readings to the Fourth Way's step now runs through one-way premises only.
- **Strength orders.** `2a0e7f12 strengthens c292731f` (backing result `d6349a40`) and `1568610e strengthens 9e96435c` (backing result `db839e1a`). Each is strict by the controls result `06c0f20a` (controls 1 and 2). In both strictness fixtures every comparative is checked irreflexive and transitive, the other old premise holds, and `568508e2` holds while the full agreement `5a948c37` fails. So the weakened route does not deliver the full agreement. Each new premise is entailed by an old one, and in control 1 the new pair holds while `2a0e7f12` fails, so the new pair is strictly weaker than the old pair {`1568610e`, `2a0e7f12`} as a whole.
- **Controls.** Omitting either half, the other holds and `568508e2` fails (controls 3 and 4). #2190 probe: `568508e2` holds, with something more a being than something, while either half fails (controls 5 and 6). So the result is not a restatement and carries no `restates_conclusion` marker.
- **Not claimed.** No minimality of the two halves for `568508e2` is claimed or tested.

**Fidelity check of the halves (analyst formulations, attribution deferred).**

- `c292731f` against q.16 a.3 (*unumquodque inquantum habet de esse, intantum est cognoscibile*, claim `191c4ad9`): the *inquantum … intantum* construction supports at least the monotone direction, from more being to more knowability. This is the grounding reading above. The claim's interpretation fixes no numerical scale and no total comparison, and the half asserts neither. The exact-proportion reading of `2a0e7f12` adds the converse, which the grounding reading does not require.
- `9e96435c` against q.16 a.1 (claim `c9ad52b9`) and q.16 a.3 (*verum addit comparationem ad intellectum*): the texts relate truth of things to an intellect and state no comparative of truth. The half asserts only that greater intelligibility brings greater truth, not that truth is intelligibility. Like `1568610e`, it depends on the TRUE_3 / knowability-in-itself interpretation, an open bridge (docs/notes/source-fidelity-1849.md). The conformity rivals above (flat and within-kind) defeat it exactly as they defeat `1568610e`, so they do not discriminate between the halves and the old premises.

**Assessment.** A route from the q.16 readings to the Fourth Way's maximal-truth step is now verified with three one-way OPEN premises (`c292731f`, `9e96435c`, `7067553d`) in place of the two biconditionals and their consequence `5a948c37`. The gain is again a narrower commitment, not new warrant: the same two articles are cited for both versions, and different presentations of one assumption are not additional evidence. No premise is established.

## Next tests

1. Done: [the weakened intelligibility route](#the-weakened-intelligibility-route-next-test-1).
2. Materialize ST I q.12 a.1 and q.5 a.2 for the grounding direction (source task, selected only).
3. Monotonicity of grounding: state and test a bridge from "x is knowable insofar as it is in act" to the comparative clause, over the represented-degree comparative MORE_2 (`GradesFrame.DegreeComparative`).
4. Certified difference for `2ba15206` (#1598): delta = the presence biconditional ∧ the converse comparative, with a premise-free equivalence certificate `5a948c37 ↔ 568508e2 ∧ Δ`.
5. Cross-kind comparison of truth: test whether `aad0156a`'s "nature under consideration" admits comparisons across kinds, which the within-kind conformity rival denies.
