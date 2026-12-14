# Systematic corpus loop

**Superseded in part (owner decision, 2026-12-14).** The [method of investigation](method.md) is now the research method. It governs how a question is selected, decided and reported. This document still binds for the procedures `AGENTS.md` cites from it: worker ownership, lanes, issues and PRs, the independent semantic challenge and committed reviews.

This is the canonical research-loop policy. Investigate the owner-scoped question and its connection to the [root goal](https://github.com/moritzbrantner/truth-core/issues/143), without presuming a preferred answer. Build a graph of meaningful arguments, implications, incompatibilities and open dependencies, and issue reasoned **overall provisional judgments** as the evidence develops. `AGENTS.md` and [agent operations](agent-operations.md) govern repository operations, source fidelity and formal verification; the configuration and source workflows below are methods selected within this loop. A rule this document cites by link is governed by the linked text (#2335).

## Bounded investigations and integration

The coordinator maintains priorities and one current handoff. Give fresh workers a target, existing evidence, live uncertainty, explicit ownership and expected useful change. [Research continuation and stopping](../AGENTS.md#research-continuation-and-stopping) governs budget, reporting and stopping: there is no default budget, and workers report resolved or stalled branches for master reassessment. Independent investigations run concurrently under the [parallel-lane policy](#parallel-lanes).

**The unit of assessment is a decision about a parent argument.** A
definition, a proof or a countermodel can complete a worker assignment.
The coordinator still owes an answer about the parent. Keep that question
active across assignments, PRs and changes of context. Start with the
existing evidence, including work in other argument families.

```mermaid
flowchart TD
    Q[Parent conclusion and current reasons] --> P[Compare a pivotal premise and its denial]
    P --> J[Combine each account with other commitments]
    J --> W[Compare warrant and test the strongest repairs]
    W --> R[Reassess the premise and the whole argument]
    R -->|Specific missing test could change the answer| T[Investigate that difference]
    T --> J
    R -->|Ready for challenge| C[Review the verdict and the strongest rival]
    C -->|Missed alternative or inference| P
    C -->|Accepted or precisely limited| H[Update affected routes and handoff]
```

### Check the assignment before starting

Apply this check to a proposition or a group of propositions in a
**particular parent inference**, even on a single route. Use the existing
[brief](../AGENTS.md#worker-brief-and-handoff) in the issue or handoff.
The coordinator tries the proposed result before assigning it. The
worker checks that choice against the actual proof and reports a
repeat as soon as it is recognized.

1. **Recover the last answer.** Use [retrieval](agent-operations.md#retrieval-before-research),
   including local findings with their revision and publication status.
   Follow the [comparison commands](../truth/README.md#statement-synthesis)
   from the statement to its exact consumer. Read the scopes indexed by
   `truth synthesis ARGUMENT_ID --compare-premises --json`, including
   shared and conflicting judgments. Check the original attempt, later
   work and closest Lean proof or failure case. An example in the summary,
   a date or a shared ID cannot select the applicable next test. If no
   assessment fits, reconstruct the baseline from the evidence.
2. **Try the proposed success now.** Keep the same senses, witnesses and
   other inputs. Substitute it into the parent and work through the
   consequence for the case for God. Use `--without ID` once per input
   in **one command** to check joint withdrawal. Check the denial separately.
   Read the actual proof of any alternative route. Graph reachability
   alone cannot supply a matching witness. If the result already follows,
   compose it and address the remaining question.
3. **Let the rival grant it.** Try to preserve the strongest rival's
   explanation with that very result. Can another candidate or a repaired
   account fit the same observations? Which commitment would force the
   difference? Check for a converse that obtains the proposed evidence
   from the disputed conclusion itself. Seek a reason for the distinguishing
   assumption available without that inference. Apply the same challenge
   to the preferred view. Test coverage before extending a verdict about
   one witness or pair of models to a whole family.
4. **Check the proposed assignment itself.** Work the decisive step on
   the actual inputs before recommending more work. For a model, keep
   the reported case intact and check every universal condition across
   the domain, including new witnesses and other pairs. Give a general
   reason or check the cases. For a substitution, produce the witness
   and pass it to the consumer. Remove the proposed new evidence and
   check whether the other inputs already suffice. A list of alternative
   routes establishes no usable substitute without their inputs.
   Use Lean when expressible. Label unchecked sketches and missing
   premises precisely. Commission a missing check when it matters,
   without treating its hoped-for outcome as a result.

Use this short instruction for the worker. Point to existing evidence
instead of copying it.

> At revision ___ the closest result ___ left ___ undecided in argument
> ___ because ___. Even granting ___ the rival can still ___. Test ___
> using ___ that was missing before. If it succeeds ___ changes for the
> parent. Otherwise ___ survives or fails. Check this prediction first
> and return any mistaken assignment with the evidence.

**Decide whether to proceed.** Reuse a completed answer immediately.
Reopen an investigation when a recorded condition is met or a materially
different test is available. Say what changed in evidence, assumptions,
rival, inference or application and why it matters. A fresh worker,
renaming, or a finer partition with the same obstacle cannot justify
repetition. A shared premise may still supply a missing witness, defeat
an objection or yield a weaker sufficient bundle. Identify that benefit
and its limits. If neither outcome would advance the comparison, take
the next consequential difference, including another argument family.
Keep necessary meaning repairs and explicit replication distinct from
fresh support. See the [failure cases and trial](notes/research-review-calibration.md#choosing-work-that-could-change-an-answer).
No new form, score or proof quota is required.

### From a disputed premise to a conclusion

Use the [assignment check](#check-the-assignment-before-starting)
before subdividing or resuming a comparison. The coordinator keeps
the parent question active while workers investigate distinct parts.

1. **Start at the conclusion.** Write the parent inference with all its
   jointly needed inputs and the strongest other route, if any.
   Recover the current verdict and why it was reached. Fix the question,
   senses, witness, domain, logic and evidence revision. Pick a premise
   whose reversal could change the case. Spell out what accepting,
   denying or withholding it would do to that route and what other routes
   would remain. If the decision would be unchanged, explain the value
   of this question or choose one with more leverage.
2. **Build the alternatives before descending.** State `P`, its exact
   negation and the strongest positive accounts on either side. A single
   counterinstance can deny a universal. Ruling out one proposed exception
   settles the denial only if it covers all possible exceptions. Include
   alternatives that accept the premise but challenge a later inference
   or explain the same evidence differently. Keep suspension of belief
   distinct from a claim about reality.
   Record any uncovered cases and any justified reason to exclude a case.
   Apply the [objection standard](../AGENTS.md#substantive-objection-standard)
   symmetrically. Do not invent a rival to fill a row.
3. **Combine before subdividing.** Run the [joint tests](#joint-tests)
   below on the actual commitments of each live account. Seek implications
   and conflicts outside the immediate proof tree. First try to compose
   existing Lean results. If a necessary bridge is missing, identify the
   two ends and test what happens with and without it. Use the
   [Lean and typed record rules](../AGENTS.md#lean-first-and-encode-first)
   for definitions, senses, rivals, inferences and defeaters. Conditional
   exploration can proceed with declared open premises. A useful subquestion
   specifies which answers would separate which accounts and how the
   result will be used. Defer refinements that make no such difference
   unless needed for faithful meaning or an independently valuable task.
4. **Judge the reasons on both sides.** Apply the [warrant standards](#provisional-judgments-and-premise-warrant)
   to the premise, denial and any assumption doing the discriminating.
   Give the best direct reason, supporting argument, substantive objection
   and strongest reply where available. Which observations or practices
   favor one side, which fit both, and why? What would count against the
   favored account by its own standard? If the standard is disputed, defend
   its relevance to truth or understanding and retry with the strongest
   competing standard. Formalize the conditional comparison in Lean where
   expressible, including its application to these accounts. Identify
   what remains of the verdict when the standard changes.
5. **Return to the parent after each material finding.** Replace or
   withdraw the affected input in the original inference. Recompute the
   consequences, surviving alternatives and case for belief in the
   conclusion. A route can fail while its conclusion survives elsewhere.
   If the proposed conclusion fails, recover the strongest useful
   consequence you can justify. Does it suffice for the downstream
   inference? If that inference requires more, name the exact gap.
   Favoring each premise separately can still leave their conjunction
   doubtful. Check joint warrant, overlapping evidence and live objections
   to the inference itself. Report what changed from the prior assessment
   and what still stands. A tie on one test does not erase other reasons.
   Also work backwards from the denial of the parent. Which premise or inference
   would a successful alternative have to give up on **each** surviving route?

### Joint tests

Keep the common background separate from the disputed premises, each
account's own commitments and any extra assumption proposed by a critic.
Audit the background for inconsistency. Retrieve the other uses of the
premise, consequences of the rival's replacement, and established or
defended claims elsewhere bearing on the same witness. Select combinations
because they share a consequence, entail opposing predictions, or rely
on the same assumption. Record which interaction was tested and why.
Where several conflicts share a premise, test proposed repairs against
all of them together. Removing a premise from one argument may also
remove the support for a different conclusion. Recheck the surviving
bundle before claiming that the repair works.
If no relevant combination can be made, name the missing content or
mismatch and its effect on the verdict.

| Test | What to seek in Lean | How to use the result |
| --- | --- | --- |
| Consequences | Under the same background, derive what each account requires, allows or excludes. Compose with another argument's inputs or outputs. | A common consequence may give a route around the dispute. A difference suggests evidence to seek. |
| Conflict | Combine the account with its other commitments and derive `False`, or exhibit a joint model. Include combinations that are harmless in pairs. | Identify the exact conflicting set. Distinguish an internal contradiction from conflict with a disputed outside premise. Test dropping or weakening each plausible point of retreat and defend any preference among repairs. |
| Dilemma | Establish coverage under explicit assumptions. Derive a consequence on every branch, or contradictions on the excluded branches. | Carry the common conclusion back to the parent. Without coverage retain the remainder. Prove exclusivity only if used. |
| Survival | Check the strongest repair against the same evidence and across every place the altered commitment was doing work. Try the corresponding repair for the other side. | Distinguish a viable interpretation, an explanatory loss, and an unresolved search. Separate models for each part do not witness the conjunction. |

#### Rehearsal with abstract propositions

One route to the parent conclusion `C` uses `P`. Two rivals to `P`,
`R` and `S`, each imply `X` by results from different arguments.
Try two compositions in the [Lean rehearsal](../scripts/testdata/ArgumentComparison.lean).
Run it with `lean scripts/testdata/ArgumentComparison.lean`. These
abstract tests create no research records.

1. Establish coverage (`¬P → R ∨ S`). With `R → X` and `S → X`,
   denial of `P` yields `X`. A further commitment `¬X` (`exclude`)
   gives a contradiction. Classical reasoning then yields `P`.
2. Drop `exclude`. Keep coverage and both implications to `X`.
   Given `P → C` (`viaP`) and `X → C` (`viaX`), use cases on `P`
   to conclude `C` even if the critic can maintain `¬P`.

Now challenge the result. Who accepts `exclude` and why? If only our
side accepts it, the first proof identifies a disagreement. If the
critic abandons it, reassess whatever else depended on it. If both
sides accept the remaining inputs to the second proof, they can agree
on `C` while continuing to dispute `P`. The latter proof drops
`exclude` and needs `viaX`. Check the warrant for that new route
before presenting the trade as an improvement.

Remove `cover` from both tests. Set all five propositions to false.
The remaining implications and even `¬X` hold while both conclusions
fail. An unexamined alternative can undo the entire inference.
In a real case recover the actual coverage proof or retain the
uncovered branch. Naming two opposing schools supplies no such proof.

For a selected configuration comparison use the [configuration procedure](configuration-elimination-loop.md#search-certify-and-propagate)
for certification and propagation. In every comparison apply the
[revision boundaries](#revision-boundaries). Record checked consequences,
countermodels, failed attempts and unresolved applications separately.
No exhaustive search of unrelated combinations is required.

### When the parent question has been answered

Write the following short account in the existing case note or issue.
Link it from the handoff. The reviewer tries to overturn it by restoring
an omitted alternative, withdrawing a contested assumption or applying
the same test to the preferred view.

- **Formal consequence.** Which combinations force which conclusions,
  which conflict, and which remain witnessed, unresolved or untested?
- **Comparative judgment.** What should an investigator provisionally
  accept, reject, prefer or withhold, by which standard and why? Name
  the strongest surviving account, its positive case and its cost.
  Distinguish a reason for preference from sufficient warrant for assent.
  State the actual verdict under the defended standard, including the
  direction of preference even if outright assent is premature.
- **Effect on the argument.** Which parent inference and downstream
  judgment change or remain intact, and why? Give the evidence links
  and the specific finding that would reverse or strengthen the verdict.

**Incomplete work and supported suspension differ.** If a serious
rival was left undeveloped, a decisive joint test was skipped, or
a preference rests on an unassessed assumption, mark the comparison
unfinished. Put that missing test ahead of further subdivision of
this route. If it is blocked, give the reason and reopening condition.
A warranted suspension explains why the strongest reasons examined
leave the choice unsettled and what difference would matter. A technical
blocker describes work status.
Neither a failed search nor a surviving model supplies that assessment.

**Compare the promised change with the actual one.** The coordinator
replays the original inference with and without the finding. Name the
gap closed, moved or left in place, the rival that still survives and
the effect on the case for God. If the answer concerns a different
question, preserve the original target. A narrower result needs its
own scope and a check of whether it suffices. Distinguish a conditional
gain from a new reason to believe a premise. Keep a useful negative
finding and apply the [assignment check](#check-the-assignment-before-starting)
to the next test. When none is available, state what evidence would
justify reopening and move to another consequential question.

Keep the existing rules for
[continuation](../AGENTS.md#research-continuation-and-stopping),
[review](#final-outcome-review-and-repair) and [integration](#pr-completion-contract).
A partial checkpoint can merge with its unfinished parent clearly identified.
Keep evidence in the existing graph and [attempts](premise-dossiers.md).
An attempt records work status. Add no separate register or score.

### When several arguments stop at the same premise

Use `truth synthesis PREMISE_ID` to read the judgments about that premise and see which arguments use it. If you have the question but lack its statement ID, `truth synthesis --question "…"` retrieves prior findings and their associated statements.

When distinct arguments still depend on the same open premise, apply the [assignment check](#check-the-assignment-before-starting) to its **negation**. Resume at the unresolved difference if that denial has already been tested. Name the arguments and the exact premise each uses. Retrieve earlier work on both sides, including the strongest surviving objection and its recorded reopening condition. If the routes use different senses or witnesses, investigate the bridge between them first.

Write the denial with its original scope. For example, a single exception would defeat the claim that the giver of a recipient’s existence contributes productively to each of its operations. A rival can grant the gift of existence and claim that a secondary cause supplies one operation without that further contribution. The issue is whether the giver also contributes to that very operation. Evidence that the secondary cause is active fits both accounts.

Apply the razors that can distinguish the accounts. Does performing the denial make its content false? Does its evidential rule undercut the proponent’s own basis for believing it? Does the view leave an internal reason to adopt it? Can the proponent retain the prerequisites of inquiry and their other stated commitments? For an alleged exception, apply the [same standard to both cases](principle-parity-challenges.md#test-for-a-genuine-parity-challenge). For an explanatory cost, identify a fact one side explains better and the evidence that favors that explanation. Give each side the same opportunity to defend a primitive.

In the existing attempt, record which test discriminated, the assumptions doing the work, and what would reverse the judgment. Carry the finding back to every route that uses that premise, counting shared evidence once. If both sides pass, retain that result and pursue the next materially different test.

## Provisional judgments and premise warrant

The master must state the current **overall epistemic assessment**, not merely list conditional results: for example, an interpretation is currently favored, a claim is provisionally supported, or the evidence remains underdetermined. Assess cumulative support across routes while exposing their shared dependencies. Do not manufacture a preference when the evidence does not discriminate. If a turn adds no relevant evidence, retain the prior assessment and say that it is unchanged.

Each judgment records:

- the exact claim, reading, scope, date and evidence revision;
- the assessment, the reasons for it, and the criteria or inference rule used;
- supporting and adverse evidence, shared sources/bridges, and open assumptions;
- the strongest objections, unexamined alternatives and review disagreements;
- what would strengthen, weaken, reverse or suspend the assessment.

Their permitted uses (priority, qualified reports, **explicit provisional premises**) and limits (no formal verification, frontier establishment or rival defeat) are set by [Research policy and provisional judgments](../AGENTS.md#research-policy-and-provisional-judgments); every downstream use retains their dependencies and provisional character, and none authorizes floor closure. Under [Lean first](../AGENTS.md#lean-first-and-encode-first), encode the criteria, evidence and defeaters an assessment relies on where practical and cite the checked results; the overall judgment itself remains a concise prose assessment, not a Lean proposition or a universal score. Unexplained labels such as “unreasonable” supply no warrant; personal assent and `owner_approval` markings follow the same AGENTS.md section (existing approval-based floor metadata is [legacy runtime behavior](corpus-model.md#premise-program-and-frontier), not an epistemic shortcut).

Admit the following as possible grounds, then assess whether they actually support this claim. Record the inference and credible defeaters rather than treating a category label as evidence:

| Proposed ground | Required assessment and possible defeaters |
|---|---|
| Observation or actual performance | Identify what occurred and how it was identified; distinguish the observation from its interpretation. Misidentification, unreliable access or an unjustified generalization can defeat the support. |
| Testimony or source material | Establish what the source says separately from why it is credible about the matter. Trace dependence, contrary evidence and attribution uncertainty; repeated quotations from one source are not independent witnesses. |
| Conceptual argument or necessary precondition | Reconstruct the inference under the exact meanings. Challenge counterexamples, circularity, disputed bridges and substantive assumptions concealed in definitions. |
| Explanatory comparison | State evidence, candidates, criteria, disputed judgments and why the criteria are truth-relevant. Test sensitivity to alternatives and allow ties or incomparability. Being best among examined candidates does not exclude unexamined ones. |

Warrant standards and their application remain challengeable research targets. They need not all be settled before conditional exploration proceeds. Non-deductive support remains defeasible: identify the rule that licenses using it and the conditions for withdrawing that use. A scheduling reason such as tractability is not evidence that a proposition is true.

For the meaning example, distinguish **if an actual denial is meaningful, some language has meaning** from the grounds for judging that a particular performance was meaningful. A meaningless utterance supplies no articulated denial; this does not establish that all utterances are meaningful or settle broader semantic theories. Record the actual-performance premise and its challenges separately from the conditional proof.

### Cumulative warrant and support options

For a proposition `P`, retain distinct but compatible ways to assess it:

- **Direct or prima facie acceptance:** one may find `P` credible on its own terms, through experience, a basic intellectual seeming, a constitutive commitment or a necessary condition of actual reasoning. This is revisable epistemic warrant, not automatically a `self_evident` floor marking or formal establishment.
- **Argumentative support:** one may accept `P` because `A` and `B` imply it under an explicitly interpreted, verified argument. `A` and `B` may themselves have direct warrant or further derivations. Preserve `P` as a direct option alongside this bundle; do not count the expansion as a regression.
- **Holistic and comparative support:** connected propositions can reinforce an interpretation through coherence, explanatory integration, successful applications, and the costs or failures of competing accounts. Shared premises and mutually supporting arguments are normal; record them so the same evidence is not falsely counted twice.

The [cumulative-warrant rule](../AGENTS.md#argument-breadth-and-cumulative-warrant) requires **no independent proof of each premise**, disjoint foundations for every route or recursive derivation of every primitive before a provisional assessment. Inspect instead what each line of support contributes, what observations or practices connect the web to its subject matter, whether it merely assumes the conclusion, and what substantive defeaters survive. Bare `A → B` and `B → A` alone do not justify either proposition, but that does not disqualify an otherwise warranted network. A proposition may reasonably remain a primitive of the inquiry, with its meaning and revision conditions explicit.

Record each of the [comparative tests](../AGENTS.md#argument-breadth-and-cumulative-warrant) separately, under its tested scope; their effect on standing is set there. Mere logical consistency proves no view true, and eliminating one rival does not prove an unexhausted alternative. Such evaluations belong in the overall provisional judgment rather than automatically changing formal closure or a truth score.

## Integration and revision contract

Keep these assessments separate in existing records and reports; do not collapse them into one “established” label:

| Assessment | What it licenses |
|---|---|
| Formal verification | The exact encoded consequence under its hypotheses and permitted logical background. |
| Semantic fidelity | A reviewed correspondence between the intended claim and its encoding, with unresolved disagreements visible. |
| Premise warrant | A reasoned, revisable assessment of the grounds for accepting the premise. |
| Outstanding objections | The exact challenge, its target and what has or has not answered it. |
| Work status | Whether an investigation succeeded, failed, is paused or should be reopened; no truth conclusion follows from this alone. |

### Final outcome review and repair

For a claimed argument assessment the challenger also tests the [return to the parent](#when-the-parent-question-has-been-answered). An unfinished comparison may be reported as partial work.

The coordinator owns a bounded correction loop. Use the existing PR, case note and current handoff; this is a publication procedure, not another tracker or proof-status registry. Review each returned cluster as it becomes ready while other investigations continue. A complete proposed outcome means the cluster being integrated; it does not require a whole-run barrier. At the run's close, review only new synthesis claims and reuse unchanged reviews.

1. **Prepare the actual draft.** Give the challenger the proposed record/graph changes and the complete judgment, diagram and handoff text, with the evidence revision. Identify each consequential assertion by its existing record or a heading in the draft. Keep its assumptions, interpretation/scope, exact theorem/model/source locator, verification status and limitations together, either in the linked record or a compact draft table. An open interpretation bridge must remain visible in the summary. Run the existing reference and binding checks for changed records; a valid identifier does not establish that the cited definition or source is relevant.
2. **Challenge the draft against the evidence.** A fresh reviewer reads the actual definitions, statements, proofs, model assignments and source passages needed for the claim, rather than accepting the author's or an earlier reviewer's verdict. Apply the [semantic checks](#independent-semantic-challenge) below. In particular, try existing countermodels against universal and only-if summaries; compare the original and strengthened assumption bundles; open definition links; and inspect the reasons for philosophical rankings or rival dismissals. A new deductive extension must have its own checked result to inherit formal-verification status. An unverified inference may remain explicitly provisional, with its reasoning reviewed and its dependencies retained.
3. **Require substantiated findings.** Each objection identifies the exact draft assertion, evidence, concrete mismatch or missing inference, and the smallest necessary repair. Distinguish a demonstrated error from an unresolved philosophical objection; neither an unsupported criticism nor model agreement settles the question. A no-findings return is valid. Commit the review with its scope and evidence revision under [committed reviews](#committed-reviews) so a later wording change cannot silently inherit that review.
4. **Repair within the cap.** The originating researcher repairs its code and corpus records; the coordinator repairs its synthesis, and the challenger checks the affected assertions. A repair fixes the findings. It adds new formal content (a theorem, a model or a premise) only when a finding asks for it, and the repair report lists any such addition so the re-check covers it. Follow the [ownership contract](#worker-ownership-and-integration) for any transfer. Default to at most two targeted review-and-repair passes after the initial challenge, while preserving the research continuation rule. Recheck only changed consequential assertions and affected dependencies; reuse unchanged evidence and reviews. At the cap, retain the accepted findings, withdraw or qualify the unsupported conclusions, record the disputed questions and affected uses as unresolved, and continue independent investigations. Routine repairs and philosophical disagreement do not require an owner decision. Escalate only an actual authorization, scope or budget choice needed to proceed.
5. **Publish the reviewed substance.** Use the reviewed wording and qualifications in the records, diagram and handoff. Do not add a stronger arrow, verdict or generalization while shortening the final report. A substantive change reopens review of that claim and its affected uses; formatting alone does not. An unresolved disposition reports the disagreement and withheld conclusion, rather than introducing a fresh resolution after the repair cap. A completed review accepts only the stated scope and status; it does not establish a premise or waive CI and merge requirements.

Routine derivations with unchanged meanings reuse the existing checks and review evidence. The final check is on the changed consequential assertions and their synthesis, not a new full-repository review each cycle. Conditional exploration may continue while review is pending, with that limitation explicit.

### Independent semantic challenge

Before a consequential definition, bridge, claimed defeat or influential judgment change is relied on as reviewed support, obtain a separate worker's challenge review under the procedure above. Apply these checks to the **final consequential findings**, including claims introduced or changed during synthesis:

1. **Map the intended claim.** Restate it plainly and map each load-bearing narrative commitment to an encoded condition, definition or hypothesis, or an explicit **OPEN** interpretation bridge. Inspect quantifiers, modality, hidden assumptions and the strongest relevant objection. Names and suggestive prose do not supply missing conditions.
2. **Inspect the actual witness.** Check whether the model preserves the entities and relations required by the motivating claim, including their existence and identity across the relevant situations. For example, an empty comparison world may witness an abstract modal non-entailment while failing a reading that requires an object, its material or its origin there. When the encoding omits commitments needed by that interpretation, label the result a **structural surrogate** and state exactly what it witnesses.
3. **Restore omitted commitments.** Test whether adding the intended but omitted conditions preserves the countermodel or consequence. It may destroy the countermodel. If this test remains open, keep the stronger interpretation unresolved; do not carry the surrogate's result across that gap.
4. **Compare readings and warrant.** Preserve meaningful alternatives and compare their consequences under explicit assumptions without forcing a winner. Logical weakening can improve a sufficient premise set; it does not by itself establish equal or greater warrant or applicability. Check claimed novelty against the exact prior theorems and dependencies.

An automated pass, such as an `@codex review` returning "no major issues", is a bug review. It does not replace this challenge for a research PR, and it does not make such a PR ready to merge.

For a parent comparison, also challenge the [promised effect](#when-the-parent-question-has-been-answered).
Grant the finding and try to restore the rival, including a different
witness satisfying the same observations. Check the final recommendation
against the closest completed test. Correct an overclaim even when the
underlying theorem is valid.

#### Recurring semantic defects (pre-push checklist)

These are the defects that independent challenges found most often (owner direction, 2026-11-23; items 8–14 from the reviews of 2026-12-09, owner direction 2026-12-10; item 15 from the [reuse audit](notes/reuse-audit-2026-12-10.md) of 2026-12-10). Check each before the first push, and include the list in every research worker brief. Each item gives the defect and the test that catches it.

1. **Model over-reading.** A finite model proves satisfiability or a non-entailment in one encoding. It does not refute, exclude, "capture" or "represent" a position, and it is not "admissible on" a metaphysics unless the entities and relations that metaphysics needs are present. Check: for each model sentence, name the conjuncts that carry it. Words such as "false", "fails" and "excludes" apply only to what a model's own conjuncts falsify.
2. **Asymmetric burden.** If a ground is ruled non-discriminating for one side (for example, ordinary cases fit both views), the same kind of ground cannot count as support for the other side. Check: score every candidate account on the same criterion in one table before writing a ranking. A ranking needs a discriminating reason, and parity is an acceptable verdict.
3. **Citation scope.** A quoted passage is read only as far as its words go. Read the surrounding text, including the continuation of a reply and the author's stated scope ("of every entity", "others in their stead"). A premise the author declines must not be attributed to them. Check: quote the exact sentence next to the use, and mark a reading that was not done as navigation only.
4. **Prose wider than the type.** Check the following:
   - quantifier scope (each possibly absent is not possibly all absent);
   - what an existential conclusion pins (a witness, or the same bearer);
   - "only if" against "if";
   - a theorem's paraphrase against its actual conclusion;
   - a one-step instance of an open rule is labelled a transcription.
5. **Hidden encoding artifacts.** Disclose what a model makes true by construction: rigidity of world-free slots, vacuous clauses, an emptied relation, a shared principle, a forced component relation. If a failure comes from an emptied or degenerate relation, say so. A control with that relation restored, showing the conclusions return, is the clearest evidence.
6. **Labels and senses.** Owner commitment labels (C1, C2, …) are local to their issue or PR. Scope them where they are used ("C2 of #1884"), and point to the defining record or statement instead of reusing a label for a different claim.
7. **Durable process state.** Records, notes and PR bodies must not say "pending" once the event has happened. Before marking a PR ready, check that its body describes that PR, that the review fields of its attempt name the reviewed revision, and that CI references point to the final head.
8. **Bundled or model-specific definition as the sense of a common word.** A definition record that bundles several relations, or belongs to one model's arena, listed as a sense of an everyday word lets every record that links it for another reason pass for that word. Example: `cause` and `causal` given beb654a7, one record for Ontic `ExistsAt` and `Causes` linked by about 1030 records mostly for existence; `true`, `truth`, `contingent` and `contingency` given the PSR arena fe4b7da0 ([pr-2399](reviews/pr-2399.md), P1 and F1). Check: each sense a lexicon entry lists is a sense-level definition of a use of that word.
9. **An ordinary synonym that its own entry excludes.** Example: "is existing at w" for `o.ExistsAt w c` traces to `existing (ordinary)` (66733d4d), whose `technical_separation` sends existence at a world to the EXISTS senses ([pr-2423](reviews/pr-2423.md), delta F1). Check: `truth lexicon show WORD` for every replacement word, and read its `technical_separation`.
10. **A new entry or form that re-traces legacy prose it does not fit.** Example: a single-sense `timeless` entry for ETERNAL_1 re-traced fields that mean tenseless, including uses of LIVING_1; the form `live` sent "live rival" and "live observation" to LIVING_1 and LIVING_2 ([pr-2421](reviews/pr-2421.md), delta P2-1 and P2-2). Check: read the unchanged fields that `truth lexicon check --base` lists for each new entry or form.
11. **"Only", "needs", "requires" or "strictly weaker" from one model or one direction.** Example: "strictly weaker" with only the non-entailment half in Lean, and "needs" cited to a single model ([pr-2400](reviews/pr-2400.md), F1, F2 and R3); "only through" and "needs" for a bridge shown sufficient, not necessary ([pr-2399](reviews/pr-2399.md), R1). Check: a strictness claim cites both halves; a necessity or minimality claim cites a theorem of the converse or a countermodel to each weaker condition.
12. **A sense bound to a law that constrains a primitive instead of the primitive.** Example: RECEPTION_POTENCY_ACT_OR_COGNITIVE_1 took the declaration of the premise `ReceivedPerfectionIsLimitedByRecipient` rather than a primitive `ReceivedIn` ([pr-2422](reviews/pr-2422.md), notes of the first challenge; repaired in f574a346f). Check: a sense's `lean_declaration` is the relation itself; laws about it stay premises.
13. **Rewording to pass a gate that narrows, widens or misquotes the corpus's own phrases.** Example: "the phrase 'subsistent created form' occurs only in …" became a false sentence about "subsistent created principles" and misquoted q.7 a.2 ([pr-2421](reviews/pr-2421.md), delta P2-7); "actual knower" became "thinking thing", saying less than `ProducesActualKnower` ([pr-2422](reviews/pr-2422.md), delta P2-1); de4fd949 stopped quoting the corpus's `gives being` and narrowed GIVER_OF_BEING_1 to its strict reading ([pr-2423](reviews/pr-2423.md), delta F2). Check: compare each reworded sentence with the Lean and the old text; write mentioned phrases as code spans.
14. **Strawman: a rival squeezed into an existing sense, or kept only in its proponent's terms** (owner direction, 2026-12-10). Rivals are stated in the corpus's sense-labelled vocabulary; when a rival needs a meaning the corpus lacks, add the sense (DEF record, disambiguation, Lean declaration) first. Example: the verdict on 39a0738c (excluded middle fails) does not reach the truth-value-gap thesis, which the corpus has no sense for; b0d59ee5 was classed as incoherent although its type is consistent ([pr-2418](reviews/pr-2418.md), class (a) table and P1-2). Check: name the sense each rival statement uses and why it is the rival's own.

15. **A reuse claimed in prose but not made in Lean, or an existing law re-encoded under new names.** Example: the #2250 note says the identity/ranking result `28f1b4f2` "is reused", but no Lean declaration of the PR references it. Its role laws (`IndexedRoleAccount` … `RoleIndexAuditLaw`) re-prove, by congruence, the "simple bearer, shared realizer, so a difference needs an extra discriminator" collapse that `ImitabilityPlurality.IdentityAndRankingLaws` and `IntentionalUnity.LocalOperationUnityLaws` already state ([reuse audit](notes/reuse-audit-2026-12-10.md), §3; follow-up #2433). Check: every `scout: reuse:` line of `truth reuse-claims --base <merge-base>` is resolved by composing the cited declaration or rewording the claim. For each new structure, primitive or law, name the closest existing declarations and why the new one differs ([reuse review](#reuse-review)).

Retain disagreements rather than treating reviewer agreement as proof. A stronger assumption bundle becoming inconsistent does not invalidate a model of the original bundle. A local or reachable-world result does not establish its global counterpart, and a bounded unsuccessful rival search does not exclude unexamined rivals.

### Committed reviews

Owner direction, 2026-12-10: review findings are never thrown away. Reviews kept only in scratch files were lost, and later work met the same cruxes again.

1. **Commit every review.** Each independent semantic challenge, re-check and delta review goes to `docs/reviews/pr-NNNN.md` in the [format](reviews/README.md#format): a header (PR and title, reviewed heads, reviewer role, final verdict, repairs applied, the records the PR changed) and the report verbatim. The challenger writes the report; the coordinator commits it to the reviewed PR's branch before that PR merges and appends each later round to the same file. A review made after the merge goes in a follow-up PR. A review that exists only in scratch, chat or a PR comment is lost; the PR body links the file instead of restating it.
2. **Write for retrieval.** Name records by uuid or its first eight hex digits and use the corpus's sense labels. At merge, the `repairs` field records the merged head and which repairs were re-checked.
3. **Read before building.** Before changing a record, run `truth reviews ID` (the same block ends `context`, `dossier`, `related`, `brief`, `semantics` and `lexicon show`; `lexicon check --base` names the reviews of each entry whose senses or forms change and of each sense the change attaches). Each challenger brief includes the earlier findings on the records under review.
4. **Cite and reconcile.** A PR that touches records with earlier findings cites the files and says how it builds on or departs from them. Repeating a reading, sense attachment or approach that a review rejected needs a stated reason. A finding is a judgment at the reviewed revision, not a proof or a status: departing from it with a reason is allowed, ignoring it is not.
5. **Summary-only files** (`kind: summary`, backfilled from merged PR bodies and comments) keep what survived of a lost report; read the PR they name before relying on them.

### Reuse review

Owner direction, 2026-12-10, from the [reuse audit](notes/reuse-audit-2026-12-10.md). Workers found earlier research when they planned. Duplication entered when they built Lean: a module re-encoded a law that an earlier module of the same program had proved, while its note claimed a reuse that no Lean backed. No review asked about it. Every review of a PR that adds Lean vocabulary or laws (the [Review guidelines](../AGENTS.md#review-guidelines), item 5, and the independent semantic challenge) therefore also does the following:

1. **Name the nearest existing declarations.** For each new structure, primitive (an opaque or parameter relation) or law (a `Prop` structure of clauses, or a theorem schema), find the closest existing declarations. Sources:
   - `truth related` on the statements the new declaration's statement links or sits beside;
   - a grep of `TruthCore/` for the head constants and the shape: `Function.FactorsThrough`, `Subsingleton`, `Injective`, a fixed-control dependence, a realizer factorization;
   - the modules of the same research program, including parallel lanes merged in the same train.

   Name them in the review with their result ids.
2. **Say why the new one is not one of them.** Accept a different carrier, a different quantifier scope or a different sense, each named. Otherwise ask for one of these repairs:
   - import and compose the existing declaration;
   - a relating lemma (the new law as an instance of the old, or the reverse);
   - a recorded difference in the note.

   A re-proof by `rfl` or congruence of a clause that an existing result states is cited, not repeated.
3. **Check every prose reuse claim against the Lean.** "Reuses", "imports", "composes" or "builds on" in a note, record or PR body must correspond to a Lean reference: the result's theorem, the declaration, or an import of its Solution. An unbacked claim is prose claiming more than the Lean (P1).

   **The reuse-claims gate** (owner decision, 2026-12-11; this is its one rule statement). `truth reuse-claims --base <merge-base>` runs in `scripts/preflight.sh` and in CI on every PR and fails on a `fail: reuse:` line:
   - **what fails:** a sentence that is new or changed since the base, in a note (`docs/notes/`) or record prose field that is about the diff's Lean, which claims reuse of a result or of a backticked Lean declaration that existed at the base and is backed by no Lean file the diff changes. Prose is about the diff's Lean when the diff adds the record, or when the note or record names a Lean module the diff changes or a record the diff adds;
   - **what never fails:** a sentence the base already has, also when its note or record was renamed or the sentence moved between changed files; a claim in a diff that changes no Lean file, and a claim in prose that is not about the diff's Lean, such as an audit, a plan or a memo on earlier work (both counted as unchecked); a claim quoted in quotation marks; an unbacked claim on a statement or definition, which prints as an advisory `scout: reuse:` line because such a record stands for a sense and its one `lean_declaration` need not be the declaration a faithful reuse names ([measured](notes/reuse-audit-2026-12-10.md#8-the-gate-is-blocking-2026-12-11));
   - **three ways to resolve a failure,** none of which is an allowlist or a marker (the gate has neither):
     1. back the claim in Lean: name the cited theorem or declaration, or import the result's Solution module, in a Lean file of the diff;
     2. correct the prose to what was done: where the diff restates, re-proves or only resembles the earlier work, say so ("restates", "is analogous to") with the id and name the difference;
     3. where earlier work does the reuse, name it as the subject ("result X composes Y"): the claim is then checked against X's Solution.

   Rewording a true reuse into a vaguer verb to get past the gate is the gate-passing that [AGENTS.md](../AGENTS.md#no-new-debt-scouts-rule) forbids. The gate reads text; this review still checks the claims it cannot see ([command](../truth/README.md#reuse-claims)).

A pattern analog, meaning the same mathematical shape over a different carrier or meaning, is not a duplicate. It is recorded as such, so that a later reader does not take it for an independent finding. The check and this review certify nothing about warrant. They keep the corpus from presenting one law as two findings.

### Revision boundaries

Integration must also enforce these boundaries:

- **Context compatibility.** Compose only matching meanings, domains, logic and model classes, or record an explicit justified bridge. Similar words or theorem shapes do not supply that bridge.
- **Joint support.** Preserve complete jointly required premise bundles and alternative routes. An incompatibility of `{A, B, C}` does not show pairwise incompatibility or select which member to reject. Coverage and exclusivity are separate obligations, needed only for inferences that use them.
- **Nonvacuity.** Record whether the relevant bundle has a joint model, a demonstrated contradiction, or unresolved satisfiability, always relative to its background. Seek witnesses where practical; do not require a model for every investigation. A deduction from a known inconsistent bundle remains a formal consequence, but supplies no affirmative support for its conclusion. Preserve the incompatibility and reassess affected support routes.
- **Dependency audit, not independence quota.** `A → B` and `B → A` by themselves supply no new warrant for either. Audit shared sources, unsupported bridges and cycles before claiming *independent corroboration*, but consider the cumulative web and any prima facie or practice-based grounds it contains. An argument can improve understanding or support options without an entirely separate evidential ancestry.
- **Revision.** When a definition, premise warrant or judgment changes, identify affected downstream uses and flag their interpretations or qualified conclusions for reassessment. Preserve valid theorems about the earlier meaning. Withdraw only the defeated support route; assess surviving routes separately. Keep the reason and evidence for each judgment revision.

Apply three checks to any change in this policy: a correct proof of a mistranslated claim keeps its formal result but loses the claimed interpretation; an inconsistent assumption bundle yields an incompatibility rather than an affirmative victory; two arguments sharing an unsupported bridge leave that common dependence visible. A reversal of a provisional judgment must propagate through its qualified uses without pretending that a theorem's encoded statement changed.

## Priority and cumulative progress

Select work by the importance of the live question, the expected value of discriminating evidence, shared dependency impact, current support and objections, tractability and time already deferred. A low-confidence consequential bridge can deserve higher priority than another proof of a favored position. `frontier`, `thickness`, `orphans`, dossiers and source candidates inform the queue; none alone determines it.

Default to reserving at least one of every five worker starts for a neglected plausible interpretation or a challenge to influential support. Record a reason when no such target is available, and raise the priority of repeatedly deferred relevant work. The coordinator may adjust this allocation to current research needs with an explicit rationale in the existing handoff; do not silently remove exploration capacity.

At each [return to the parent](#when-the-parent-question-has-been-answered), update its assessment. After ten completed turns, at a substantive stopping point, or after a consequential revision, give a broader synthesis across the case: what is now favored and why, which combinations were excluded, which bridges gained or lost support, and which shared dependencies remain decisive. Adjust the interval for short runs. Count broader meaningful coverage, alternative conditional support bundles, clearer distinctions, informative results, weakened assumptions, exposed dependencies and precise exhausted approaches as progress, regardless of formal closure. Counts and route cost follow the [progress-report rule](../AGENTS.md#argument-breadth-and-cumulative-warrant): scale and explicitly selected diagnostics, never a quality score, quota, recurring complaint or routine progress figure. Assess throughput by accepted meaningful findings per elapsed run, with their time/resource costs and dominant review, build or CI waits recorded in existing logs or the current handoff. Claim and PR counts are not substitutes for this evidence. Convergence means improving the assessment and locating remaining disagreement; it does not promise a final foundation or a monotonic increase in certainty.

The [configuration elimination method](configuration-elimination-loop.md#certified-forks-for-selected-investigations) and [#565 pilot note](notes/argument-first-pilots-565.md) supply particular proof tactics, not mandatory preliminary stages for every turn.

### Model selection and unattended batches

Treat model selection as a role-specific experiment for research, synthesis and challenge review. A different model family may be tried for the challenger when available; do not assume that diversity or agreement establishes correctness. The [review calibration cases](notes/research-review-calibration.md) provide known failure patterns and valid controls. Compare models with the same evidence and budgets, using fresh briefs without the answer key or earlier verdicts; use unexposed variants once a case has become a teaching example. Record substantiated errors missed, false objections, successful repairs, time and available cost measurements in the existing handoff. Do not infer research ability from review scores alone.

Calibration and sampled audits are periodic work, not a requirement to benchmark models or repeat every review each cycle. For a bounded unattended batch, reserve independent audit capacity and record consequential errors that escaped review, human interventions and useful findings per elapsed time. Correct escaped errors and affected uses through the same repair procedure. Continue unattended research under the continuation rule and within the authorized scope; absence of a finding is not proof that no error remains. The owner receives periodic research syntheses and necessary decisions, while routine review and repair stay inside the loop.

### GitHub research issue contract

A research issue is a **scoped question for the work loop**, not a predetermined
conclusion, exhaustive proof plan, duplicate corpus record or permanent activity
log. Keep the current actionable brief easy to find. Author or reconcile it
using these seven parts; link to canonical records for details rather than
copying them into the issue:

1. **Question and scope.** State the discriminating question, explanandum,
   interpretation, domain and relevant logical background. Distinguish it
   from adjacent questions; do not assume the desired answer.
2. **Graph destination.** Name the existing statement/argument/root-route
   target, or the *proposed* bridge to it and the substantive blocker. Mark
   unbuilt connections **OPEN**. A useful rival analysis can connect through
   a named incompatibility, prerequisite or explanatory comparison; do not
   invent a verified edge just to make it look connected.
3. **Reuse and current baseline.** Point to known statement, argument,
   definition/sense, result, attempt, dossier and prior issue/PR IDs as
   applicable. Search for reusable arguments and countermodels before adding
   records. Refresh these pointers and the `main` revision at **dispatch**;
   an issue written yesterday is not a frozen authority over today's corpus.
4. **Rivals and decisive tests.** Represent the strongest relevant positive
   alternatives explaining the **same** thing, with their actual commitments.
   Say which differences or observations would favor one, weaken another or
   expose an incompatibility. For a proposed symmetry-breaker, compare
   like-for-like scope, background and explanatory criteria; do not assign
   equal priors or declare defeat by stipulation. Objections must identify a
   substantive premise, mechanism, counterexample or inference gap—not a
   merely imaginable escape.
5. **Research paths, not a mandated result.** Offer promising routes:
   premise weakening, implications, competing interpretations, concrete
   countermodels, warrants, positive rival mechanisms and type-correct
   bridges. Let findings redirect the investigation. Preserve direct and
   derived support options and consequential alternative senses; require
   neither a fixed depth nor a complete argument tree upfront.
6. **Expected useful outcome and checks.** Specify what would make one
   coherent contribution: a verified conditional inference, meaningful new
   support route, refined bridge, concrete model boundary, warranted rival
   comparison, or a precise blocker with a next test. Identify relevant
   Lean/Comparator/NanoDa, corpus, binding and semantic-review checks where
   applicable. Conditional results retain their open premises; valid Lean
   does not by itself establish fidelity, warrant or the intended graph edge.
   Neither a proof nor an immediate improvement in root-frontier metrics is
   compulsory.
7. **Completion and next step.** After review, record exactly what landed
   (records, theorem/model, PR and computed `truth frontier-diff` where
   applicable), what remains **OPEN**, and the next distinct test or
   reopening condition. Separate delivered work from philosophical
   resolution. Close an issue only when **its stated scope** is delivered;
   requeue genuine remaining research through the current handoff or a
   distinct, linked issue, never a duplicate activity tracker.

**Requested delivery and acceptance.** At creation and dispatch, state which
contribution the issue requests and what evidence will demonstrate completion.
For a mixed issue, distinguish its promises; keep each independently reviewable.
These are descriptions of scope, not new corpus fields or compulsory labels:

| Requested contribution | Evidence of completion |
|---|---|
| Research or comparison | A reviewed finding in the existing records/note, its effect on the named question, retained assumptions and a next distinct test or reopening condition. A precise negative result or blocker can complete this scope; neither a proof nor a new consumer is compulsory. |
| Argument integration | The promised connection implemented through canonical argument/result records and an actual consumer toward the named target, preserving the complete premise bundle and intended meanings/witnesses. An existing consumer suffices; a conclusion that is itself the selected target needs no additional edge. |
| Tooling, documentation or maintenance | The requested observable behavior or policy change and relevant validation. Explain its research use when relevant; formal result IDs and a philosophical consumer are not required for such work. |

An integration issue may produce useful partial research, but a connection plan
does not satisfy its promised implemented connection. Report the partial result
and retain the missing acceptance work; do not silently redefine the issue as a
research-only task or manufacture a redundant or circular edge to close it.
If current `main` already delivers part of the request, link that evidence and
dispatch only the unresolved delta. Scope completion does not require a decrease
in open-premise counts or independent proofs of all retained assumptions.

**Deferred-research issue retirement (owner direction, 2026-11-15).**
GitHub is the **active execution queue**, not a permanent catalogue of every
unresolved proposition. Before filing any new issue, check existing scoped
issues, statements, definitions/senses, arguments, attempts, dossiers and
subject notes; keep new interpretations, failed attempts and alternative
premises there unless a distinct **currently selected and answerable** research
assignment actually needs its own issue. Keep roughly 8–10 active dispatch
issues in the single #143 handoff, selected for substantive value; it is a
working priority, not a quota on philosophical investigations.

An owner-approved **deferral** is a separate GitHub disposition from
completed research. First preserve the substantive question, relevant
statement/sense and source references, known established and failed findings,
and the next discriminating test or reopening condition in an **existing**
case/subject note or relevant corpus record. Link that note in a GitHub
comment, retain the issue's full historical discussion, then close it with
GitHub's **not planned** reason and the explicit words **deferred, not
resolved**. Do not close genuine research merely to change a metric before
it has been preserved. A deferred issue is not a verified result, established
premise, defeated rival or delivered acceptance; no Lean/corpus status changes
on administrative closure. When the question becomes the next selected
investigation, consult its evidence first and reopen the issue or create only
one genuinely separate scoped successor. The existing root epic #143 remains
the active handoff. The normal completed-issue rule above still applies to
work that was actually delivered.

**Dispatch and reconciliation.** Before assigning an issue, compare its requested
outcome with the owning record on current `main` and any open PR delivering
that outcome. If it is on `main`, link the evidence and close the completed
issue. If a PR already delivers it, carry the issue through review and merge
with that PR. When a worker returns an older handoff, run the
[revision lookup](../truth/README.md#checking-a-returned-worker-revision)
with its commit and PR or owning attempt. Read the scope and disposition of
the recorded review. If the returned work is already included and that finding
was accepted, carry its qualifications forward. If the revisions differ,
check what changed in the finding or its dependencies and send only the
affected claims through the existing repair procedure. Treat an unresolved
revision match as a reason to inspect the cited records.

For unfinished work, give the worker the first undelivered acceptance item
in the [worker brief](../AGENTS.md#worker-brief-and-handoff). For example, the
starting result for the comparative-ascent question in #1919 is `1fd78e87`.
On the common scale, a giver that realizes a level above the recipient's
ceiling ranks higher in esse under the stated bridge from degree to being.
Can we independently identify that ceiling and a level this very giver actually
realizes above it for one actual giver–recipient pair? Such a finding would
support the comparison for that pair. An extra determination below the ceiling
can leave their peak degrees tied. [Registered result](../corpus/results/1fd78e87-12d3-4144-96e4-4f6b5e138958.json) · [Application](notes/contingency-receptivity-c2.md#when-does-a-missing-perfection-make-a-bearer-strictly-less)

A reopening condition in a reviewed result can remain in the owning record
after the issue closes. On
completion, reconcile the accepted findings against current `main`, update
the existing issue's visible current status and links, and leave historical
details in comments or canonical records. Do not treat issue closure, a PR,
or an optional acceptance block as evidence that a premise is true. Apply
[final outcome review](#final-outcome-review-and-repair), [revision boundaries](#revision-boundaries)
and [worker handoff](../AGENTS.md#worker-brief-and-handoff)
before relying on consequential new connections.

### Machine-checkable issue acceptance (#949)

An issue can declare its completion evidence in **one** fenced block in its body
or one designated comment. This is an optional reconciliation aid, not another
corpus registry or a permission to close issues automatically:

````markdown
```truth-core-acceptance
results: [RESULT-ID]
theorems: [TruthCore.Namespace.theorem]
statements: [STMT-ID: closed, STMT-OTHER: sourced]
configurations: [CONFIG-ID]
attempts: [ATTEMPT-ID]
```
````

Each field is optional; at least one nonempty bracketed list is required. IDs
are comma-separated and unquoted. `results` requires an existing
`solution-present` result record. `theorems` requires a registered result's
theorem and its corresponding source declaration in the checked-out revision.
For statements, `closed` accepts any computed frontier closure, `proved`
requires the non-transcription `proved` closure, and `sourced` requires an
attributed source claim with a locator. Configuration and attempt IDs require
records to exist; a failed attempt is **not** evidence of derivability.

Issue reconciliation runs in the Rust CLI: `truth issues` and the
issue-linked `truth dossier --issues-from` read one offline issue snapshot and
never call GitHub; take the snapshot with `gh issue list` first. Their Python
versions were retired under [#954](https://github.com/moritzbrantner/truth-core/issues/954)
(R2). Base-revision commands follow the [head-rules-on-base-data rule](agent-operations.md#7-verify-the-three-boundaries)
(R3); no base revision's Python runs. Do not create
a second issue-status implementation.

```bash
gh issue list --state open --limit 1000 --json number,title,body,url,comments > /tmp/truth-core-issues.json
target/release/truth issues --from /tmp/truth-core-issues.json
target/release/truth --json issues --from /tmp/truth-core-issues.json
target/release/truth issues --from /tmp/truth-core-issues.json --for STMT-ID
target/release/truth dossier STMT-ID --issues-from /tmp/truth-core-issues.json
```

The report distinguishes `delivered`, `missing`, `malformed` and `untracked`;
its JSON includes a reverse index from canonical IDs to issue numbers. It is a
read-only projection of the checked-out corpus and optional issue snapshot,
not a live Lean/Comparator/source verification or proof of philosophical truth.
Run it on `main` to reconcile the current main branch; a feature checkout
reports that checkout's hypothetical state. Human/coordinator review decides
whether an issue can actually close.

## Semantic grounding of metaphysical relations

This section is the authoritative list of questions behind the
[semantic grounding requirement](../AGENTS.md#semantic-grounding-of-metaphysical-relations)
in `AGENTS.md` for newly introduced or substantially reinterpreted relations involving
causation, dependence, grounding, contingency, necessity or explanation. Before philosophically significant relations
support a metaphysical conclusion, answer these questions in their existing
definition/disambiguation records or linked research notes, with evidence and
explicit **OPEN** burdens where answers remain
undefended:

1. **Meaning.** What does the relation mean in ordinary language, without relying
   on its symbol or formal properties to explain it?
2. **Phenomena.** What are its clearest concrete examples and counterexamples,
   and why do they instantiate or fail to instantiate this meaning? Explicitly
   record why examples remain unavailable when that is the case.
3. **Exclusions.** Which nearby cases fail to instantiate it, and what excludes
   them? Distinguish efficient causation, grounding and conservation rather than
   treating their names as interchangeable.
4. **Properties.** What substantively supports each property the argument uses,
   especially asymmetry, transitivity and well-foundedness, for this interpreted
   relation on the stated domain? A physical example or the word “essential” is
   not a proof of well-foundedness. A finite or inductively generated model proves
   properties of that construction; it does not silently discharge well-foundedness
   of actual dependence. State whether a property concerns one local relation or
   a union of relations: properties of each component need not hold for the union.
5. **Abstraction.** Why does an interpretation illustrated by physical causation,
   electricity, motion or support license the proposed claim about existence or
   general metaphysical dependence? Identify and defend the bridge, its domain
   and limits; shared vocabulary or relational form does not supply it.
6. **Rivals.** How does the interpretation fare against serious competing accounts
   of the same phenomena and explanatory task? Preserve their strongest objections
   and any unresolved disagreement.

Prioritize the property warrant and the abstraction bridge
(questions 4–5). A pure relational theorem establishes a conditional mathematical
consequence, not the causal applicability of its relation. Such theorems remain
useful and may be developed with open interpretive burdens. Any philosophical
support remains explicitly conditional or provisional to the extent those
burdens are unresolved; the theorem does not settle its own applicability. Preserve
the exact assumptions and unmet burdens in the existing records; this requirement
adds no registry or verification gate and changes no source-fidelity standard.
Property warrant may be prima facie, conceptual, practice-based, empirical, or
part of a larger coherent explanatory case, with assumptions and defeaters
explicit. It need not be independent of the surrounding network or a kernel
proof of every premise. Source attribution and formal consequence remain distinct
from that philosophical assessment.

## Progress includes breadth, depth and connections

Report root-facing premise effects as [premise reporting](agent-operations.md#8-self-sweep-before-requesting-review) specifies (the computed `truth frontier-diff`, including **no change**; no aggregate counts); inspect `truth frontier --routes` for a selected structural route-cost question. This is a separate formal-frontier report, not the verdict on the research: valuable exploration can add distinct propositions, rivals, arguments, interpretations or conditional routes while leaving the frontier unchanged. Give meaningful breadth its own credit and explain its purpose or connection plan.

- An open premise is **bare** (no source claim states or supports it), **supported** (only a `supports` relation backs it, its note recording the gap, or only a bibliographic citation without pinned bytes or a permanently unavailable witness states it) or **stated** (a claim on a pinned source states it); supported and stated premises are undefended (#987). These are source/closure descriptions, not an ordering of philosophical credibility or research priority.
- A transcription (`opaque_atoms`, `single_application`, `assembly`, `instantiation`) does not close an open conclusion; it propagates closure only when **all** its premises are closed. An alleged refutation counts only when verified **and** all its premises are closed.
- Replacing one open premise with narrower leaves ("relocation") is legitimate exploration even when it adds bare premises; `frontier-diff` preserves individual status changes and `thickness` reports the derivations gained (owner decision 2026-11-07, superseding the no-bare rule of #987). Retain the direct-assumption option for the original premise alongside any derivations; do not rank added support negatively because an expanded route is longer. Report supported leaves as supported, not as stated.
- **Account for connections** under [Connect every library to the case](../AGENTS.md#connect-every-library-to-the-case): new families need a root-route purpose or connection plan, and connection alone discharges no premise. The priority policy above decides, without automatically favoring idle work or a complete sense fork.
- Neither source attribution, a conditional theorem, a narrative, nor an unverified model proves a premise. Preserve exact semantics, assumptions, and surviving rivals; see [configuration elimination](configuration-elimination-loop.md).

## 1. Campaign: a meaningful source objective

A coarse GitHub issue names a coherent source objective and completion criteria; it is not a second status tracker. Choose source reading when a live argument needs that evidence, not just to grow coverage.

## 2. Candidate: the next contiguous source range

`corpus/candidates/*.json` queues chapter-sized or similarly coherent ranges. Use `target/release/truth next` when doing source ingestion:

1. Run `target/release/truth next` for the highest-priority candidate; each candidate is a coherent chapter/range, not a sentence or proposition.
2. Materialize the verified witness; read the whole range and context before splitting it.
3. Proceed in source order. Record substantive readings and inferential steps, reuse existing identities, and preserve defensible alternatives. Skip filler; not one claim per sentence. Apply the [atomic work item](agent-operations.md#one-atomic-work-item) to each substantive reading or argument.
4. Stop at one argument cluster or a reviewable batch of roughly 5–10 source claims. Keep the same candidate and advance its locator after a partial batch; delete it only when its range is exhausted.
5. Seed the prescribed successor campaign/range before closing the current one (see [campaign handoff](#campaign-handoff)). Continue without reprompting unless evidence is unavailable, a genuine owner scope/modeling decision is needed, a cross-cutting defect blocks verification, or the successor is ambiguous.

## Worker ownership and integration

Use the installed [work-loop](https://github.com/moritzbrantner/dotfiles/blob/main/skills/work-loop/SKILL.md)
for ordinary execution and integration, with this repository's research policy
as the specific exception: research priorities, two distinct targets and reserved
challenge capacity, isolated warm clones, and continuation without a default
work cap remain as defined here. Required semantic challenge is part of research;
execution defaults neither presume a philosophical answer nor waive that review.

- **One worker per slice through repair.** The originating researcher owns its
  code and corpus changes, semantic repairs and CI repairs. The coordinator owns
  priorities, shared instructions, synthesis and integration; it does not repeat
  the research or edit alongside that worker. If replacement is necessary, end
  the original ownership and transfer the current head, findings and check
  evidence explicitly. Start unrelated slices with fresh workers; recursive
  delegation requires explicit authorization. Handle structured status output
  and short summaries in the coordinator rather than spawning agents for them.
- **Scoped context.** Use `fork_turns="none"` or the runtime's isolated-context
  equivalent; disclose an unavailable isolation mode once. Supply the
  [research brief](../AGENTS.md#worker-brief-and-handoff), checkout/branch/base,
  commit/push/PR authority, exact reuse and service setup, plus resolved policy
  paths, `sourceRevision` and local exceptions. Read applicable files once;
  resolve again when policy inputs change or a gate requires current evidence,
  not merely at a handoff. Repairs receive the current PR/head, first failure,
  relevant findings and existing check evidence, not the coordinator's transcript.
- **Review the prepared outcome.** Complete the claim/type self-sweep and
  [semantic challenge and repair](#final-outcome-review-and-repair), refresh
  dependencies from `main` and regenerate shared files before requesting the
  final required current-head PR review. Recheck consequential assertions
  affected by that refresh. Later edits still require the applicable current-head
  reviews and checks; reuse unaffected semantic reviews and local-check evidence.
- **One owner per check.** Use focused diagnostics during development and the
  required delivered-head CI. A coordinator handoff alone invalidates neither
  check evidence nor a reviewed claim. Rerun affected checks for changed inputs,
  concrete failures or a required gate; return failures to the same worker.
  Keep evidence links and pending job identities in the existing handoff, not
  full logs or duplicate verification runs.
- **Coordinator-only integration and waiting.** Workers return their PR/head
  and remain available for repairs; they do not merge, arm auto-merge, start
  landing processes or register PR watches. The coordinator inspects the actual
  diff, current head, mergeability, unresolved findings and checks, and uses
  `workctl pr` / `workctl merge` under the current
  [integration contract](https://github.com/moritzbrantner/dotfiles/blob/main/skills/work-loop/references/integration.md).
  Every check on Truth Core's head must be green before merging, enqueueing or
  arming auto-merge; required reviews and branch protection remain in force.
  A train that merges parallel lanes of one program ends with the
  [reconciliation pass](#reconciling-parallel-lanes-of-one-program).
  Use one runtime-owned wait: the T3 PR watch, or the supported `workctl` wait/land
  outside T3, never both or a parallel local merge queue. Independent research
  continues meanwhile ([parallel lanes](#parallel-lanes)).
- **Retain prepared workspaces.** Designate reusable warm clones separately from
  disposable task clones. Exclude retained clones from `workctl land --clone` cleanup,
  which removes `target` after CI owns a PR and the clone after merge. Preserve
  the Rust `truth` binary, compatible Lean build seed and prepared dependencies
  under [worker startup](worker-startup.md); readiness remains distinct from
  verification. Isolated ownership and existing heavy-job/service locks apply.

### Observing the next ten investigations

For the next ten scoped investigations after adopting this contract, keep the
[work-loop efficiency record](https://github.com/moritzbrantner/dotfiles/blob/main/skills/work-loop/references/efficiency.md)
in the existing coordinator handoff. Identify the investigation and parent issue,
if any, and include blocked, unfinished, failed and no-result attempts. Record
useful findings, worker/reviewer counts, repairs, elapsed waits, and available
coordinator/child usage with source run IDs. Apply the guide's rules for partial
coverage and counting each run once; shared overhead stays shared when attribution
is unavailable. Missing telemetry is unknown, not zero. Compare like work and
report quality outcomes before claiming savings. This is an observational sample,
not a research cap, new tracker or delivery gate; the continuation policy governs
work after the tenth observation too.

## PR boundary

Ship one coherent verified argument cluster, a complete candidate range, or a reviewable part of it (about 5–10 claims at most, not a quota). Report premise effects and remaining gaps; persist substantive failed attempts before handoff. A PR boundary does not end the investigation.

### PR completion contract

Every PR gives a concise account of the following, linking existing evidence
rather than duplicating it. Use the [PR template](../.github/pull_request_template.md)
and the [issue template](../.github/ISSUE_TEMPLATE/research.md) as prompts; CLI/API
submissions follow the same contract. Mark an inapplicable item with its reason.
This is a scoped author/reviewer requirement, not a new automatic proof gate.

1. **Requested versus delivered scope.** Link the issue or owner request and
   identify the acceptance items delivered, partly delivered or still open.
   Distinguish canonical changes from issue-comment research and proposed work.
   For argument research, link the [parent assessment](#when-the-parent-question-has-been-answered)
   or name the unfinished comparison and its next test. A partial PR may
   merge while leaving the parent question open. Reference unfinished
   issues without closing them. Close only the scope delivered on `main`.
2. **Evidence for claimed connections.** For each claimed new or revised formal
   connection, identify its source and destination statement IDs, argument/result
   and bound theorem, the complete jointly required premise bundle, and the
   actual downstream consumer toward the selected target. Link canonical bundles
   rather than copying their entire contents into the PR. Preserve the selected
   senses, domain, frame and particular witness, using shared vocabulary/frames
   and explicit bridges under the existing rules. Distinguish a registered
   connection from an ordinary Lean helper or a proposed adapter. If the new
   conclusion is itself the selected target, say so; no artificial extra consumer
   is required. Research-only findings may instead change an assessment or expose
   a missing connection. Keep any unbuilt integration plan and blocker explicit.
3. **Retained obligations and actual effect.** State the useful change and its
   limits: support option, weaker sufficient assumptions, clarified meaning,
   tested incompatibility, assessment revision or tooling behavior. Retain open
   premises, shared dependencies and conditional scope; label transcriptions.
   Include the existing claim/type comparison and computed `truth frontier-diff`
   evidence where applicable. For non-proof work state the intended absence of
   premise change and link the CI delta when available. Neither graph connectivity,
   proof counts nor frontier totals substitute for philosophical warrant.
4. **Reconcile affected current assessments.** When work answers a recorded next
   test or changes a current assessment, update the relevant existing attempt's
   scoped `current_assessment`, or publish a successor assessment with explicit
   `supersedes` wording, under the [existing format](premise-dossiers.md#current-assessment-and-publication-disposition).
   Give the next unresolved test or reopening condition; a still-active dispatch
   must not ask for the completed test again. Reconcile the linked subject note,
   issue's visible current status and designated handoff. Preserve historical
   findings, valid earlier proofs and assessments of other scopes, including
   disagreements. Replay the original statement lookup and the parent
   comparison on the proposed head. Can a fresh worker recover the answer,
   surviving rival and reopening condition from both ends? If a completed
   test still looks actionable, repair the scoped record or add a precise
   cross-reference to the existing handoff before redispatch. Give the
   lookup and outcome in the PR. A later note or GitHub comment alone does not replace this
   scoped reconciliation. Declare `revisions` and assess affected downstream
   uses only for actual changes of meaning, warrant or influential judgment;
   ordinary completion/publication bookkeeping does not require them.
5. **Validation and landing disposition.** Link relevant check evidence and the
   final semantic review committed under `docs/reviews/` (with every earlier
   review the change builds on or departs from), with its checked revision and
   qualifications;
   distinguish passed, pending, failed and unavailable checks. Reuse unchanged
   evidence and apply the existing final-head integration gates. Before merge,
   refresh `main`, recheck affected acceptance items and reconcile overlapping
   work. After landing, the coordinator records the merged PR/revision, updates
   applicable publication dispositions to `merged`, and reconciles issue closure
   and the handoff. Never mark a proposed delivery as merged in advance.

Review the affected scope, not a repository-wide historical backlog. If a
required connection or reconciliation is missing, report that acceptance item
as incomplete and retain the useful partial result. Do not require a fresh proof
for each primitive, a new edge for each local lemma, or a new tracker to satisfy
this contract. Research-only completion remains valid under its declared scope.

## Parallel lanes

When resources permit, start with **two concurrent investigations of distinct propositions in different argument families**, reserving challenge-review capacity. With four agent slots, use a coordinator, two researchers and one challenger. Each researcher gets a fresh bounded brief, an isolated warm checkout and disjoint file/argument ownership under the existing A/B/C lanes in `AGENTS.md` (#416).

Before launch, record both target propositions, their parent questions and their root-route or named connection purposes, and explain why neither investigation requires the other's result. Shared stable definitions are permitted. Disjoint files, separate lemmas or two subquestions about the same disputed modal premise do not satisfy this research-breadth requirement: cycle 3's origin-tolerance and F2′-versus-F2 investigations were both within the same modal family. For example, a modal-origin investigation and an epistemic-warrant investigation with an explicit root connection plan can qualify; an origin countermodel and another arrival tested on that countermodel do not.

The coordinator routes bounded repairs to the originating researcher and owns synthesis and integration with the challenger while preserving the two distinct research targets. A substantial repair may become a research assignment, but does not silently consume both research slots with one family. Record a reason for an explicit owner-focused exception, actual resource/dependency constraints or lack of a second useful target; do not invent peripheral work to fill a slot. If the second target needs a proposed bridge rather than an existing route, name the bridge and blocker and report the work as unconnected until that bridge is established.

Freeze a shared semantic baseline in the briefs: revision, selected definitions/senses and theorem dependencies. Shared definitions and bridges belong to explicit dependency tasks with a designated owner; the coordinator owns shared integration. If a definition changes, stop reusing affected semantic or verification evidence for the changed baseline until the meanings and dependencies are reconciled. Independent work on unchanged dependencies can continue.

Review and integrate findings as they return. Keep other independent investigations running while one result awaits review or CI; there is no whole-batch barrier. Serialize heavy builds and mutations of shared checkouts or Lean-service state under the existing locks, while allowing independent reading, reasoning and isolated edits to proceed. Reuse the existing CLI, service, checks and one handoff; this policy adds no scheduler or schema.

Shared Lean imports and documentation tables follow [generated shared files](agent-operations.md#generated-shared-files).

### Reconciling parallel lanes of one program

Owner direction, 2026-12-10, from the [reuse audit](notes/reuse-audit-2026-12-10.md). Lanes of one research program (for example the #2145 lanes) often run in parallel and cannot import each other's unmerged modules. When a train merges two or more such lanes, the coordinator runs **one reconciliation pass** after the merge:

1. For each pair of sibling modules from the train, and for each new module against the program's earlier modules, list the new structures, primitives and laws that share a shape or a sense, using the [reuse review](#reuse-review) step 1.
2. For each such pair, do one of the following:
   - connect them: one module imports and composes the other, or a relating lemma states the one as an instance of the other or relates their senses;
   - or record, in the program's one handoff (the program issue or its current checkpoint), why they stay separate: a different carrier, scope or sense, named.
3. Open a follow-up issue for each connection that needs research rather than a lemma, and link it from the handoff.

The pass is one bounded step, not a new review round. It reuses the merged evidence and adds no gate. Example: #2249, #2250 and #2258 merged in one train on 2026-11-29. #2250's role laws and the earlier `ImitabilityPlurality` and `IntentionalUnity` laws were left with no relating lemma and no recorded difference (#2433). #2261 read the train's modules "without importing or reconciling" them (#2434).


## Completion and coverage

A source range is complete once read and its relevant substantive content represented or explicitly judged out of scope; it need not generate a claim for every sentence. A bounded frontier slice may end with a useful finding, a precise blocker, changed priority, exhausted approach or budget cap. Record what remains and what would justify continuation. Settling the proposition is a separate matter; a conditional result with open premises is not established.

## Failed proofs feed research

Record the missing inference, attempted approach and any countermodel actually found; an unsuccessful search supplies no countermodel by itself. Consider whether the failure exposes an incompatible bundle, useful distinction or warrant question. Pursue the next discriminating step when justified, without inventing an axiom, stronger source reading or automatic queue entry for every primitive.

## Campaign handoff

When a source campaign finishes, record its known successor and seed its first source-range candidate before closure. Keep one current handoff. The master selects further work while preserving the research continuation rule; a successor candidate does not outrank the research queue automatically. Ask the owner only for a concrete unresolved action or scope decision needed now, not to settle a philosophical disagreement.

## Campaign ordering

Prioritize the active frontier slice and its blockers; source campaigns follow those needs. Within a campaign, finish the current range, backfill necessary foundations, then continue the source while useful. The original Aristotle `Physics` III → I–II → IV–VIII order remains a fallback, not a competing global priority.
