# Selected-effect bridge (#462)

This diagnostic completes the bounded act/output discrimination after #481.
It attributes no claim to a historical author. Source interpretation is paused.
The overlay is not a definition of God, free agency, or metaphysical creation. [Original PR #621](https://github.com/moritzbrantner/formal-logos/pull/621)

## Reused evidence and residual question

`TruthCore.Modal.NecessaryVariableEffects.alternatingEffects` already supplies
one necessary source on two universally accessible worlds. Its first effect
exists only at false and its second only at true. `effectsSound`,
`sourceNecessaryAt`, `alwaysCausesSomething`, `noFixedEffect` and
`firstEffectContingent` supply the corresponding exact certificates. The
registered `MODEL-MODAL-FIXED-EFFECT` is the positive comparison with the same
ontology discipline. Those models and the prior quantifier-shift proof are
reused without changing their ontology, registrations or causal relations.

The inventory at main `0f1059ba` also found:

- `BruteFoundationRoutes.necessarySourceAndNecessitatingRule`: a necessary
  source plus an explicit cross-world source-existence-to-effect-existence
  rule entails the selected effect's necessity.
- `BruteFoundationExplanations.necessaryReasonAndNecessitation`: necessary
  reason plus separately stipulated necessitation entails necessary effect.
- `WorldwiseExplanation.worldwise_and_invariance_implies_stable`: worldwise
  reason witnesses require an additional reason-invariance bridge to give one
  stable reason. Stability of an explanation token itself does not make its
  explanandum necessary.

These already answer the bare #312/#319 question about necessary bearer or
reason plus *strict* sufficiency. The remaining bridge was act identity and
output scope. `Results.Isabelle.GoedelGod.ModalCollapse.modalCollapse` concerns necessity
of arbitrary propositions under the Scott axioms, symmetry and excluded middle.
`Results.Isabelle.NotesOnGoedel.ModalCollapse.modalCollapse` instead follows
by explosion from the recorded inconsistent variant; necessity of one effect here
is a strictly narrower conclusion and none of those axiom systems is adopted.

## Act/output control and rejected inference

`OutputProfile` carries one rigid source, a `performs` relation on rigid act
tokens, and a world-relative `output` assignment. The overlay `varying` uses
the **existing** alternating-effects ontology, one Unit act performed in both
worlds, and exactly one output at each world: `some w`. `RealizedOutputs`
connects these assignments to the ontology's causal edges. Causal soundness
separately guarantees that both relata exist and are distinct.

Thus the same token is performed in every world and has at most one output in
each. Moreover, one world-independent function `conditionedOutput c = some c`
describes the output. But its full condition `c = w` varies. Reject the
inference from the identity of this function (or local output uniqueness) to
identity of its arguments or output across worlds. `LocallyDeterministic` is
only at-most-one output per world; it does not assert a complete physical or
metaphysical deterministic theory. No modal freedom conclusion follows from
calling this assignment a countercontrol.

`StableActOutput` adds the missing cross-world restriction: any selected actual
output recurs at each accessible world where that same token is performed.
`fixedConditionsStable` proves that fixed full conditions and the exact fixed
response-function law imply this restriction. `selectedEffectNecessary`
combines the restriction with same-act performance, actual selected output,
causal realization, and sound relata to derive necessity of that effect.
The result neither requires source necessity nor derives same-act performance
from it. Fixed act identity is not itself fixed complete conditions.

| Stage | Retained / added | Selected contingent effect |
| --- | --- | --- |
| Existing alternating ontology | Necessary source, sound distinct relata, some caused effect at every world | Survives |
| Same act | One Unit token performed at every world | Survives |
| Local uniqueness | At most one output per act/world | Survives |
| Fixed response function | `some c` with the full condition `c = w` varying | Survives |
| Stable output | Every actual output recurs wherever the selected act is performed | Excluded given actual output, realization and soundness |
| Fixed full conditions + exact response law | Conditions equal the standpoint condition throughout its accessible worlds | Entails stable output; excludes contingency with the preceding premises |

The last two rows are conditional proof obligations, not established
metaphysical laws. An empty output table would not supply the actual selected
output premise. No reflexivity, symmetry, seriality, or classical axiom is
needed for the general implications. The concrete control is nonempty and
universally accessible. The theorem does not infer an output from the mere
existence of a source, an act, or a capacity.

## Philosophical scope and premise comparison

The primitive world-local causal relation carries no time parameter. It
cannot distinguish first production ex nihilo, ongoing conservation or event
production. It supplies neither a material cause analysis nor a proof that
a historical or theological source intended any of these readings. A table
of co-occurring beings alone is weaker still: the explicit causal realization
law here connects the output assignment to stipulated causal edges, but does
not independently validate those edges as metaphysically sufficient causes.

Free creation and any necessitating full sufficient explanation remain open.
The control is a relative consistency witness for these explicit assignments;
its logical possibility is not evidence of metaphysical possibility.
No root premise is added, removed or discharged. The new closed certificate
packages conditional laws and a checked control; its internal hypotheses are
visible in its definition and do not become established corpus commitments.
The old attempt is updated rather than inventing a source claim to log work.

## Verification and local-service experiment

Challenge SHA256 before solution work:
`9381a9c69c39c365c3f787bd50d8e14c203708d5d87b7a003c996f0a8cd07c1b`.
The Challenge remained unchanged during proof work.

The coordinator-owned service at `http://127.0.0.1:8765` accepted a
self-contained concatenation of the new definition and solution (the latter's
local import omitted), using workspace
`/home/brantner/privat/truth-core-sprint-proof`, persistent session
`causal-harvest`, and unique virtual path
`Scratch/issue462/SelectedEffectBridge.lean`. Requests used an exclusive
`flock` on `/tmp/truth-core-lean.lock`; no checkout or import file was mutated.
Health was checked with `curl -s http://127.0.0.1:8765/health`.
No service, session bootstrap or dependency was started by this worker.

Client: POST `/lean/diagnostics` with JSON fields `workspace`, `session`,
`path`, `content`, `timeout`; POST `/lean/goal` uses the same fields plus
zero-based `line` and `character`. The repeated request additionally appended
`#print axioms TruthCore.Results.Modal.SelectedEffectBridge.checks`.
The response bound workspace revision
`75192b1c3efdf19f25601e52a06116e706420f11`, content SHA256
`312a56c12b04d08bad10c9f3ff3cb4a7db5d332e8fe4cfd03fd971d88057597d`,
and virtual-file version 2. Initial diagnostics reported no errors; the repeat
reported that `checks` depends on no axioms. The goal request at line 87,
character 2 exposed `⊢ p.ontic.ExistsAt v x` with all five bridge hypotheses.

Service-reported times were 0.739 s initially, 0.210 s for the repeat with
axiom inspection, and 0.004 s for the goal lookup; lock waits rounded to
0.000 s. These are interactive feedback timings, not a comparison with a CLI
build or final verification. No CLI latency comparison was run in this lane.
One temporary client edit had an indentation error before making its HTTP
request and was corrected; no service failure or correctness discrepancy was
observed. Retain persistent goal/diagnostic feedback for this bounded use;
leave canonical build, binding, Comparator and NanoDa checks to final CI.

## Source follow-up: self-determination and the complete decree (2026-10-28)

This follow-up advances the source boundary, not the certificate above. It reads
complete ST I q.19 a.3–5,7–8,10, including objections/replies, materialized from
new selectors in the **unchanged** SCTA q.19 blob already used for a.1–2.
The complete existing a.2 witness was also read for its identity/relation reply.
`AQUINAS-ST-I-Q19-A3` through `A5`, `A7`, `A8`, and `A10` name those witnesses.
For the strongest rival, `SPINOZA-ETHICS-ELWES-FULL` pins the complete public-domain
Elwes translation at GITenberg revision
`ebe6b9d77e22c5809de3514d005bc26a29eb5610`, file `3800.txt` (raw SHA256
`335f3e06da25e7003731f0cf8fefb3afa999393109a669d69cd3c85c414d88a3`).
The consulted ranges are Part I definitions/axioms, propositions 16–17 and 29–33,
including their proofs, corollaries and notes. Reading is translation-based;
no Latin Spinoza witness was consulted. These are research readings in a linked
note, not new attributed corpus claims or established propositions.

### Aquinas: what actually does the work

1. **Absolute necessity versus supposition** (a.3 corpus; ad1–2; a.7 corpus/ad4).
   Aquinas contrasts necessity grounded in the terms with necessity on a
   supposition. He necessarily wills divine goodness as principal object;
   creatures are willed as ordered toward that goodness. Because goodness is
   complete without creatures, he concludes that willing them is not absolutely
   necessary. Once willing is supposed, its immutability precludes ceasing to
   will. His seated-Socrates example and a.7's distinction between changing a
   will and willing changes do not authorize replacing immutability over time
   by invariance across every modal alternative. Conversely, they do not prove
   that alternative complete divine decrees are metaphysically possible.
2. **The missing end/means bridge** (a.3 corpus/ad4). Aquinas says means not
   required for an end are not necessarily willed in willing that end. Our
   assessment: their dispensability establishes that necessity does not arise
   *from indispensable means to that end*. It does not alone exclude every
   other necessitating ground of the complete choice. A rival can agree that
   no creature adds to divine goodness while asserting that complete divine
   actuality uniquely fixes its expressions. Treating the source's inference
   as an independently defended exclusion of that rival would overclaim.
3. **Self-determination, not an external selector** (a.3 ad5–6).
   The fifth objection already asks why an undetermined will needs no prior
   determining cause. The reply distinguishes a cause contingent in itself
   from the divine will, necessary in itself, which determines itself toward
   an object to which it has a nonnecessary relation. Ad6 distinguishes
   necessary divine willing in itself from its relation to the objects willed.
   The existing a.2 ad1 is important context: willing and being are the same
   in reality but differ in account/signification; willing imports a relation
   that being does not. This is a substantive source proposal: a necessary
   agent's intentional relation need not inherit the necessity of its intrinsic act. It is not a
   worked explanation of how a particular contingent specification is grounded
   by an intrinsically necessary simple act. Calling self-determination
   *primitive* would describe an unresolved commitment in our present model,
   not Aquinas' own characterization or a proof that he has no account.
4. **Determination by intellect and will** (a.4 corpus, second/third arguments;
   ad2/ad4). Aquinas argues that a natural agent acts as determinate, whereas
   infinite divine being produces determinate effects through intellectual and
   voluntary determination. Intellect directs, will commands, power executes;
   these are one in God. This rules out attributing to him the proposal that
   an unexplained external world label first determines God. It does not
   independently establish that infinitely perfect nature cannot have a unique
   determinate expression: that is precisely the rival disputed below.
5. **A cause of willing is not a reason among intended objects** (a.5 corpus;
   ad1/ad3). The single act wills end and means together; willing the end does
   not cause that very act to will means, since it would be self-causation.
   Aquinas nevertheless permits rational order: one thing is willed to be for
   another. His example orders hands to intellectual work, intellect to being
   human, and human existence to enjoying God or completion of the universe.
   Thus no cause of the single willing act does **not** mean no reasons for
   object specification. The source supplies partial purposive explanation,
   without showing why this complete creature-order rather than another or
   none is chosen. Demanding a separate efficient cause of the divine act would
   beg the question against this account; demanding intelligible specification
   of its objects leaves a live question.
6. **Secondary contingencies cannot do all the work** (a.8 corpus/ad1–3).
   Aquinas explicitly rejects explaining contingent effects solely by defects
   in secondary causes: these cannot frustrate divine will, and the contingent
   mode itself must fall within divine intention. His alternative is that
   efficacious divine will wills both the effect and its mode and supplies
   appropriate secondary causes. This should not be flattened into merely
   failing to fix the secondary conditions. Nor does intended contingency at
   the secondary-causal level by itself prove that the complete divine decree
   is contingent in the selected-effect modal semantics above.
7. **Freedom inherits the disputed result** (a.10 corpus/ad2). Divine free choice
   concerns what is not necessarily willed, and alternatives concern willing a
   thing to be or not to be, not choosing moral evil. The article appeals back
   to a.3; it does not independently discharge a.3's contested bridge.

### Spinoza: the strongest surviving reply

Part I definition 7 calls an agent free when it exists by its own nature and is
self-determined; constraint comes from another. Proposition 17 and corollary 2
therefore call God free **while** asserting action by necessity of divine
nature. It is incorrect to report this as denial of every sense of divine
freedom, or as an external force compelling God. The disagreement concerns
contingent willing of secondary objects, not absence of external compulsion.

Axiom 3 and proposition 16 link determinate cause and effect, and infinite divine
nature and its necessary expressions. Proposition 29 applies necessity to modes
and their determinate operation. Proposition 32 treats will as a mode requiring
a cause and denies its free causality. That modal classification itself differs
from Aquinas' identification of divine willing with being. The more forceful
reply is therefore proposition 33 note II: **even granting** the opponent that
will belongs to divine essence, a different complete decree means a different
actual intellect and will; identity of intellect/will/essence then makes it a
different essence. Pure actuality is invoked explicitly. This is much closer
to the live simplicity/free-creation question than the bare assertion that a
necessary being must have some effect.

That argument still requires scrutiny at the transition from different
intentional specifications to different intrinsic act/essence. Identity of the
bearer or act does not by logic alone fix every relational predication of it;
the existing `SelectedEffectBridge` control already demonstrates that limited
logical point. But calling the specifications extrinsic does not yet explain
how they are caused without a causally prior varying creature or a label that
merely restates the output. Aquinas' strongest reply in this inspected cluster
is a.3 ad5–6 plus a.5's one act/rational object-order distinction. Spinoza's
strongest reply is that a complete actual decree cannot vary while the very
actual intellect and will that constitute essence remain identical. Neither
position is refuted here. Proposition 33 note I also says contingency reflects
ignorance of essence or causal order; this is the rival's substantive account,
not an admitted shared meaning of metaphysical contingency.

### Exact remaining investigation and rejected shortcuts

The decisive open bridge is whether a complete intentional determination of
creature-effects can be rationally explanatory without being either (i) an
additional contingent intrinsic item in God, (ii) an independent external
condition, or (iii) a necessitated specification of the necessary act. The
three descriptions are research alternatives, **not** a certified exhaustive
fork. Establishing exhaustiveness would itself require a defended account of
intentional relations, intrinsic identity and complete causal explanation.
The inspected sources give a much more precise dispute, but no independent
proof settling it. Do not encode one side's answer as a structural field whose
name says freedom or completeness and then claim to have derived it.

Rejected readings: divine goodness's self-sufficiency alone proves contingency;
no external mover proves libertarian choice; a.5 denies all object-reasons;
a.7 immutability alone proves cross-world fixed output; a.8 reduces contingency
to uncontrolled secondary conditions; Spinoza accepts Aquinas' sense of will in
his principal proof; Spinoza denies freedom in his own definition 7 sense; and
formal consistency of an act/output assignment proves metaphysical adequacy.
No new Lean theorem is warranted by this source pass: necessity plus
necessitation is already covered by
`BruteFoundationExplanations.necessaryReasonAndNecessitation`, and fixed full
conditions by `SelectedEffectBridge.fixedConditionsStable`. Re-proving either
would leave the contested premise untouched. No Scott modal-collapse system is
adopted. Intended/actual root premise delta: zero; no premise discharged.


## Complete-order consumer boundary (#1730)

The [same-source integration](intrinsic-existence-reason-1595.md#same-source-existence-and-complete-order-integration-1730-group-5) fixes n, N(n), E(n), act a and
complete order C, including contingent specification/exercise in Omega. It
consumes statement **2757f6a3-2d14-5033-9740-2c36a678ce73** and distinguishes
actual productive occurrence, purposive guidance and global closure. The
selected-effect theorem's output is a being; its necessity is not necessity of
the complete order. A faithful order representation and output correspondence
remain OPEN. The #462 owner additions on actual production versus probability,
extrinsic realization, rational alternatives and the Quinn asymmetry are
preserved there as recorded research, not new primary attribution. Intrinsic
adequacy **a7bbd2fd-242c-5097-a9a3-581d25835890** still has no God-root consumer;
onward identification toward **8626f8a5-9531-5da7-9ebd-f901e74b1129** remains
OPEN. Prior #462 stopping/reopening conditions and #1737 ownership remain.
This is proposed synthesis pending coordinator semantic challenge; no new
formal consequence or premise closure.

## Model 4: four time-indexed profiles over one world-level ontology

The "Philosophical scope" paragraph above says the tenseless `Ontic.Causes`
cannot tell ex nihilo production, conservation, event production and mere
co-occurrence apart. `TruthCore.Causality.ProductionModes` checks how far that
holds and relates the four profiles (result `a4a1fc26`, analyst formulation,
attribution deferred). It reuses the temporal `History`, the primitive
`BeingGiving.GivesAt` (definition 158301bc) and `SustainsBeing` /
`OriginatesBeing` (CAUSE_OF_BEING, disambiguation 88a8fba7), and adds one
primitive, `PresupposedSubject.OutOf` (definition ad2df505): x is out of a
presupposed subject m.

| Profile | Lean | Definition |
| --- | --- | --- |
| Mere co-occurrence | `CoPresent`: present at a common moment, no giving | ccbde131 |
| Ex nihilo giving | `GivesBeingFromNoSubject`: giving at a moment of presence, out of no subject | cc06cd75 |
| Event production | `ProducesOutOfSubject`: giving at a first moment, out of a subject present earlier | dc007d9a |
| Conservation | `SustainsBeing` (CAUSE_OF_BEING_2): giving at every moment of presence | ed47a5a7 |

In any one model `GivesAt` is one relation, so the rows are compared under one
reading. On the strict (esse-giving) reading, `ProducesOutOfSubject` is giving
esse at a first moment out of an earlier subject, not a builder's production.
On the inclusive reading, `GivesBeingFromNoSubject` also counts causing a thing
to come to be from no subject. The rows are not exhaustive: an effect out of a
subject present only together with it, or an everlasting effect out of an
everlasting subject, falls under neither of the middle two.

Checked (`ProductionModes.Control.Certificate`):

- In general: ex nihilo giving and production out of a subject exclude each
  other for one effect in one history; production out of a subject is
  origination; conservation of an effect out of no subject is ex nihilo giving;
  under the contact principle every giving profile yields co-presence; and in a
  history coherent at its present moment (`CoherentAtNow`) a sound `Causes`
  edge yields co-presence.
- The controls share one `Ontic` with a necessary source, a contingent effect
  and one sound `Causes` edge, the #462 world-level pattern, and both control
  histories are coherent. Over it they realize no giving, production out of a
  subject, ex nihilo giving at the first moment only, conservation of an
  effect out of a subject, conservation of an everlasting effect out of no
  subject, and conservation of an effect out of no subject from its first
  moment. So the world-level facts settle none of the three giving profiles.
  They do settle co-presence wherever the history is coherent: mere
  co-occurrence is the floor they give, and the "cannot tell apart" claim
  holds for the giving profiles, and for giving versus mere co-occurrence.
- The #462 world-level results (`NecessaryVariableEffects`,
  `SelectedEffectBridge`, `SimplicityCollapse`) are stated over `Ontic` and
  `OutputProfile`, which carry no time index, so they are neutral about the
  profiles by their types. The controls add only that one `Ontic` with these
  facts is compatible with each giving profile; they do not instantiate those
  results' hypotheses.
- Ex nihilo giving and conservation are independent in both directions (the
  direction conservation without ex nihilo giving needs a nonempty `OutOf`),
  and ex nihilo giving needs no first moment and no earlier empty moment:
  "from no subject" is not "after an empty time" (compare #1496).
- Placement, a test of the weak sustaining reading ce55210c. The control with
  ex nihilo giving at the first moment only has the shape of the existing
  `inertia` control with `OutOf` empty, and fails ce55210c. The candidate
  bridge `NoSubjectGivingPersists` (definition 3231cfb9; nothing asserts it)
  makes the subject relation do work: with it, a cause of another's esse that
  originates it out of no subject sustains it, which yields ce55210c (checked in
  general and in a control); for an effect out of a subject the bridge holds
  and gives nothing. So it is that bridge, not the mere absence of the
  builder's materials (q.104 a.1 co.), that would carry the sustaining reading
  here. The control is no evidence against such a bridge.

Not encoded: freedom, the creation of a whole order, a beginning of the world,
or identification of any profile with the divine act. No premise is discharged.

### Reconciliation of the 2026-11-03 remaining list

- **Model 3, third stage (necessitating full sufficient explanation):** already
  delivered by #555, `SimplicityCollapse`, merged 2026-10-31. `Core`
  (`SIMPLICITY-COLLAPSE-CORE`) is stated on the #462 `OutputProfile`: #462's
  cross-world stability, causal realization, sound relata and an actual output
  give strict efficacy, and strict efficacy of a rigid act performed at every
  accessible world excludes a contingent effect, with a deletion model per
  member. `BranchCosts` (`SIMPLICITY-BRANCH-COSTS`) is over the #755 arena, not
  the `SelectedEffectBridge` model: there no fact true at every accessible
  world strictly suffices for a contingent fact. The 2026-11-03 list missed it.
- **Model 4:** this section.
- **#312/#319 connection and the free-creation residual premise:** the
  "Reused evidence" section above and the #1730 complete-order boundary record
  the #312/#319 link. Free creation stays OPEN. In the terms of
  `SimplicityCollapse.branchCosts` (this note's reading, not a new result) its
  place depends on the account. On a contingent-free-act account (Gale–Pruss,
  as recorded on #462) it sits in the `relocated` branch: a contingent act
  suffices for the contingent effect, and the necessary source, its reason,
  does not suffice for the act. On the extrinsic-willing accounts recorded on
  #462 (O'Connor 1999, Huneeus 2024), the intrinsic act is necessary and the
  effect contingent, which is the `ground` branch: a necessary source admitted
  for a contingent target without sufficing. Which branch's cost is adequate is
  the open question of #750.

## Research attempts citing this note

- [Certified modal variable effects and modal fixed effect both have a necessarily existing source…](../../corpus/attempts/modal-variable-effect-shift.json)
- [Read materialized SCTA ST I q19 a3–5,7–8,10 and pinned Elwes Spinoza Ethics I…](../../corpus/attempts/necessary-act-free-creation-source-boundary.json)
