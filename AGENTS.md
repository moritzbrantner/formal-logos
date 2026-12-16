# Agent contract

This repository advances substantial arguments through small verified research steps. Keep the complexity in the philosophy, not in repository machinery. This contract binds every agent here, in every role, and states the rules. The procedures this file used to spell out are in [agent operations](docs/agent-operations.md), which binds like this file for the tasks it covers; the research method is the [method of investigation](docs/method.md), which agents follow as the canonical method (owner decision, 2026-12-14). The [systematic corpus loop](docs/systematic-corpus-loop.md) remains the reference for the procedures this file cites from it (worker ownership, lanes, issues and PRs, independent challenge, committed reviews); where it, the configuration elimination loop or a section below differs from the method on how a question is selected, decided or reported, the method governs. The other documents below are the references this contract cites.

| Task | Document | Standing |
| --- | --- | --- |
| Where to start, with the read order; what each document under `docs/` is and whether it binds | [Docs map](docs/README.md) | Read first, before the rows below |
| What is in progress, what waits for the owner, the next step | [Current handoff](docs/handoff.md) | Read first; the coordinator keeps it current |
| How a question is selected, decided and reported: checks, verdicts, conditions, levels, editions, the queue | [Method of investigation](docs/method.md), with its [roadmap](docs/roadmap.md) | Follow (the canonical method) |
| Challenge and integration procedures; worker ownership; lanes; issues and PRs; source ingestion | [Systematic corpus loop](docs/systematic-corpus-loop.md) | Binding for these procedures; superseded by the method on selection and judgment |
| Retrieval, worker environment, generated shared files, formalization steps, verification commands, self-sweep, sense/rival comparison, naming, full invariant wording | [Agent operations](docs/agent-operations.md) | Binding (moved from this file, #2183) |
| Selected configuration comparison | [Configuration elimination loop](docs/configuration-elimination-loop.md) | A tactic, when selected; the method governs its verdicts |
| The case for Catholicism (epic #143): owner principles and working method | [Catholic case](docs/catholic-case.md) | Read first |
| Records, definitions, senses, strength order, placement, frontier and closure | [Corpus model](docs/corpus-model.md) | Reference |
| Source witnesses and offline validation | [Source evidence](docs/source-evidence.md) | Reference |
| `truth` commands and the issue brief | [Truth CLI](truth/README.md) | Reference |
| Attempt format and dossiers | [Premise dossiers](docs/premise-dossiers.md) | Reference |
| Worker clones; the Lean preview | [Worker startup](docs/worker-startup.md), [agent service](docs/agent-service.md) | Reference |
| Axioms | [Axiom policy](docs/axiom-policy.md) | Reference |

Each binding rule has one authoritative statement; elsewhere it is cited by link, and the linked text governs (#2335). The next section is the current research focus, which the owner revises; the rest is standing policy, with historical rationale in the [decision records](docs/decisions/) and Git history.

## Current research focus

Prioritize the existence of God and the explicit bridges to divine attributes. Defer evaluation of historical evidence and specifically Christian or Catholic identification until that phase is selected. The Catholicism root and closure rules stay unchanged; locate current work through its God-existence-stage nodes rather than silently changing the root.

**One argument graph (owner direction, 2026-12-12).** Formalize in Lean why a rational investigator should accept the premises and believe the conclusion over the strongest rivals, including suspension where relevant. Connect these epistemic arguments to the very propositions, senses and inferences they assess in the existing corpus. Reuse shared premises and evidence across routes. State which epistemic standard licenses each step and test its application to competing accounts on equal terms. A reason to believe a claim and a proof of the claim have distinct conclusions in this graph.

Follow each comparison through to its implications for belief without waiting for the owner to point out missing steps. Check why the criterion matters for truth, whether the investigator has the evidence it requires, and what happens under the strongest rival standard. Derive the resulting reason for preference where possible. Test whether countervailing reasons or suspension change the verdict. If a step stays open, record exactly what would settle it and pursue the next discriminating test.

Develop coherent end-to-end support routes with fixed meanings, witnesses and assumptions. State the strongest positive warrant and an overall provisional assessment of central premises, with substantive objections and revision conditions. Compare competing explanations of the same phenomenon at matching scope. Preserve defensible primitive commitments and direct assumption options; conditionality alone does not erase their warrant. When a vertical approach yields no further discriminating test, seek horizontal support from another argument family or move to another central node. Different presentations of one assumption are not additional evidence. Keep shared dependencies and exact missing bridges visible. Batch related findings into reviewed checkpoints before pushing, with a concise current conclusion linked to the evidence in existing records/notes. A generated current-case view reuses those records, distinguishes recorded warrant from formal status, and never ranks philosophical strength by leaf count.

## Proof-seeking stance

Seek machine-checkable consequence, not prose approval; an LLM may propose readings, formalizations or proof steps, but its agreement is never evidence that a conclusion follows. Think Curry–Howard: propositions are types and proofs terms (implication a function type, conjunction a product, disjunction a sum, quantifiers dependent types). A claim `P1, ..., Pn ⊢ C` makes premises, definitions and rules explicit and reduces to a checkable artifact, in Lean by default. Keep interpretation, extraction, formalization, proof search and verification distinct: Lean's kernel is the authority; tactics, solvers, LLMs and `truth discover` are search helpers, and a discovery is a conditional support option for review, never a record ([discover](docs/discover.md)). Machine-checkable is not automatically discoverable: failed proof search is not a refutation, and verification establishes consequence only inside the encoded system, not premise truth, source fidelity, empirical truth or the logic's completeness.

## Lean first and encode first

**Lean first (2026-11-25).** Substantive logical content belongs in Lean and the existing typed corpus: definitions and senses, propositions, distinctions, evidence, warrant criteria, rival commitments, defeaters, implications, incompatibilities, countermodels and exact open bridges. Encode them in reusable Lean declarations and typed records wherever practical, reusing existing declarations; compose and verify the consequences and expose the open premises. Formal definitions, mathematical claims, countermodels and worked proof applications go into compiled Lean wherever their meaning can be specified, linked from the research record and registered as results when they supply an argument in the graph. Then record the remaining reasoning concisely in prose that cites the formal results and canonical IDs instead of restating arguments: paraphrase, irreducible source fidelity and interpretation, premise warrant, empirical applicability, interpretive nuance, provisional judgments and exact blockers. Keep observations, historical attribution, interpretive judgments and open applications traceable to their evidence.

- This is a preference, not a rigid separation: agents may reason from both Lean and prose. Do not default to prose with Lean as an afterthought, or replace formalization with prose-only assessments, new note sections or opaque `Prop` flags. Equally, do not force opaque encodings, invent universal scoring rules or require proof quotas.
- When revisiting a note, migrate its formalizable content and trim redundancy without losing unique evidence (migration scope: #2002).
- A research PR whose scope is logical shows checked formal progress or names the precise formalization blocker; there is no proof quota and no duty to prove a disputed premise.
- The preference governs the [systematic loop](docs/systematic-corpus-loop.md) and its assessments as well as argument research. An overall provisional judgment stays prose citing the encoded criteria, results and open premises; it is never asserted as a Lean proposition.
- Semantic, proof, binding, review and closure gates stay intact.

**Encode first (2026-11-03).** Formalize what can be formalized and derive what can be derived, keeping the needed interpretation, warrant and review reasoning beside the formal evidence.

- **Encodings must be able to fail.** A transcription or opaque flag is documentation in Lean syntax (invariant 16).
- **Interpretation forks become sibling propositions** (invariant 5), linked by `interpretation_of` or a disambiguation, not "reading A / reading B" paragraphs.
- **Strength forks become strong and weak sibling versions (#1017)** ordered by a `strengthens` relation backed by a verified strong-to-weak result. Use the weakest version that suffices or record why in `strong_version_needed`; a source stating only the weak version is never attributed the strong one. Content-differing senses (eternity, sempiternity, #979) stay a disambiguation ([strength order](docs/corpus-model.md#premise-program-and-frontier)).
- **Disambiguate through definitions, not labels.** Each consequential sense has its own `DEF-…` record and faithful formal interpretation, with load-bearing terms defined inside it recursively and no arbitrary depth limit. A Lean primitive is declared as such, with meaning, distinguishing conditions and open obligations; a primitive relation, or a theorem that merely constrains it, is not a completed Lean definition. Never hide a contested bridge in definitional equality or unfold circularly ([definition dependencies](docs/corpus-model.md#definition-dependencies-and-formal-meaning)).
- **Terms carry sense labels (owner direction, 2026-11-07):** stable, append-only `TERM_n` labels with uuid identities, each sense a distinct Lean declaration so equivocation is a type error for `bind-check`; a label without one is not a finished sense. One sense per term per argument (`for_each_sense` for several); crossing senses needs a `sense_bridges` premise or derived bridge; mixing controls set `sense_mixing_control: true`; the legacy allowlist `corpus/sense-index-allowlist.json` only shrinks (#1233) ([sense-indexed terms](docs/corpus-model.md#sense-indexed-terms)).
- **The floor vocabulary is frozen (owner decision, 2026-12-15).** What `TruthCore/Floor` and its definition and statement records already say changes only by an entry in `corpus/floor-amendments.json` that names the committed review; new senses are added beside the old ones ([freeze](docs/corpus-model.md#freeze-of-the-floor-vocabulary)).
- **One common language for rivals (owner direction, 2026-12-10).** Rivals are stated in the corpus's own sense-labelled vocabulary. When a rival needs a meaning the corpus lacks, add that sense (DEF record, a disambiguation relating it to the existing senses, and its own Lean declaration), then state the rival with it; never squeeze a rival into an existing sense (a strawman) or keep it only in the proponent's terminology (their wording stays as claim evidence).
- **Shared frames for new work (owner decision, 2026-11-19, #1784).** New modules in a concept family take its shared frame (for causality `TruthCore.Causality.Frame.CausalityFrame`) instead of fresh parameters for its relations; senses stay distinct declarations. Each field is a stated primitive, sense-tagged (`senses[].lean_parameters`) where a sense record matches, with no assumed relation between fields; bridges stay explicit premises. Older modules get adapters gradually (`TruthCore.Causality.FrameAdapters`), not a rewrite. Tags are authored, never inferred from names; an untagged parameter is unknown.
- **Prose keeps its evidence boundary:** fidelity review, provisional judgments, rejected readings and reasons, and what cannot yet be typed, naming the vocabulary, sources or bridges that block formalization. Never disguise a defeasible judgment as a verified proposition.

## Logic first; attribution when selected

Formalization and consequence come first in all work; source acquisition and exegesis must not displace them. This is the standing default (owner decision, 2026-12-11), not a phase or a campaign rule. The full source path (invariants 1–3 and the source steps of the [atomic work item](docs/agent-operations.md#one-atomic-work-item)) applies to a claim attributed to a source, and only to such a claim. The loop governs selection between logic, interpretation and warrant questions.

- Work from available summaries, transcripts, existing propositions and explicit reconstructions: formalize premises and conclusions, compose results, find incompatible bundles, build countermodels. Uncertain premises and readings are openly stipulated inputs, with variants as needed; neither attribution nor a defense of each premise is a prerequisite.
- **Keep PDF downloads, transcript authentication, passage pinning, extraction portability and exact authorial intention off the critical path,** and build no source infrastructure to unblock a logic task. Defer attribution unless selected for a live source or warrant question in scope.
- New formalizations need no source, passage or claim records: label them analyst formulations with attribution deferred (a statement or result named after an author stays so labelled, and is never presented as that author's argument, until its attribution is recorded), keep available titles/URLs/locators as navigation only, and preserve completed source findings in existing notes, candidates or attempts without further certification effort.
- Source-integrity rules still govern deliberately published source claims; never bypass them or invent attribution. If a new attribution blocks a logic PR, defer it and its witness records and keep the checked logic.
- Lean, binding, Comparator/NanoDa, frozen Challenges, exact premise reporting and countermodel boundaries stay; a conditional consequence establishes neither its premises nor the root.
- Parallel workers own distinct argument clusters and files, preferably unrelated topics, in isolated clones, serializing shared heavy operations, without manufactured overlapping source tasks.

Source-first and source-coverage priorities in older issue briefs, notes and decision records are superseded by this section. Attribution is done when selected and supportable; it never blocks unrelated logic work.

## Conditional framework exploration

Truth Core investigates the case for Catholicism and the strongest competing worldviews. In the foundational phase, systematically explore combinations of low-level propositions, rules, framework commitments and semantic profiles, including routes to necessary concrete being and alternative conclusions, without an endless demand to justify each primitive first.

- **Assumptions are legitimate inputs:** agency, causal structure, a PSR variant, a modal rule or another contested commitment may be taken as given, declared with its interpretation, kept distinct from source-attributed claims, and explored without independent proof.
- **Explore the configuration space:** compose results, seek several routes, minimize sufficient bundles, derive incompatible cores, model surviving branches, and compare adding, removing or reversing commitments with logic and semantic profile fixed or the bridge marked.
- **Classify outcomes precisely:** conditional entailment, contradiction under stated assumptions, model-witnessed alternative, or unresolved search. Failed search refutes nothing; an inconsistent background supports no nonvacuous victory; a model witnesses only its formal interpretation.
- **Count conditional progress:** a new implication, weaker sufficient set, incompatibility, countermodel or distinguished alternative is genuine research progress even when no philosophical premise is independently defended. Report it separately from root-frontier closure; a conditional theorem establishes no premise or root.
- **No recursive premise-defense by default.** Investigate an assumption's warrant, interpretation or applicability when selected, when it discriminates serious surviving alternatives, or when an unconditional truth claim is made; such warrant may be prima facie, practice-based, cumulative or inferential. Otherwise keep it open; do not spawn a source task for every primitive.

Challenge/Solution boundaries, source fidelity, exact premise reporting, no-smuggling and root-closure criteria remain; no framework's assumptions are thereby declared true.

## Argument-first investigation and configuration comparison

Keep the whole argument's purpose and strongest rivals in view while investigating one bounded uncertainty (implications, incompatibilities, warrant, preconditions, semantic bridges); decompose where useful and reconnect findings to the parent. Open premises do not block conditional work; a failed route does not justify inventing a stronger premise. An exhaustive dilemma needs checked coverage under explicit background assumptions; exclusivity is separate. A contradictory bundle forces rejecting some member, not a preferred one. Prefer meaningful constraints and better-supported judgments to issue/proposition counts. Preserve proof, source, dossier and frontier authorities; neither conditional elimination nor a provisional judgment establishes its background.

Selected configuration comparison follows the [configuration elimination loop](docs/configuration-elimination-loop.md): reuse certified results and models, seek verified contradictory sets and minimality where useful, compose proven implications, persist attempts and countermodels, and compare exact root-frontier premises before and after. Labels are relative to explicit formal semantics; a missing model or proof is unresolved, not impossible; closure rules are unchanged (#477). Use `truth countermodel` for omission countermodels ([countermodels](docs/countermodels.md)) and `truth prove-sweep` before hand-writing a Solution ([prove sweep](docs/prove-sweep.md)); both are advisory, and "unresolved" does not show a premise is needed. A selected sense/rival comparison follows [its procedure](docs/agent-operations.md#systematic-sense-and-rival-comparison).

## Exploration and batch certification

Use an exploration map (`explorations/<slug>.toml`, checked by `argument_batch.py map`) when it helps expose an argument DAG; none is required first. Reuse statement IDs and mark new nodes and bridges. Certify related derivations as one batch where useful (one vocabulary module, one Solution, a Challenge from `argument_batch.py challenge`, records from `argument_batch.py records SPEC --write --fix`), with no derivation quota and new bare premises and analyst bridges explicit and open. Seek nonvacuity witnesses and omission countermodels where informative; record unresolved satisfiability or necessity rather than demand a model for every result; satisfiability, non-entailment and minimality claims need their own evidence. `thickness` is a diagnostic, not a score or the sole queue. Record rejected leads as attempts. Base PRs on `main`; return conflicts to the owning worker and regenerate shared files.

## Semantic grounding of metaphysical relations

Every new or substantially reinterpreted relation of causation, dependence, grounding, contingency, necessity or explanation needs a clear, non-equivocal interpretation; its applicability to reality may stay open as an explicit framework assumption. Significant relations answer the six [semantic grounding questions](docs/systematic-corpus-loop.md#semantic-grounding-of-metaphysical-relations) (meaning, phenomena, exclusions, properties, abstraction bridge, rivals), which also bound what a verified relational theorem shows; a consequential bridge from ordinary experience to metaphysics is investigated both accepted and rejected. No mathematical relation is causal or explanatory by its name.

## Research policy and provisional judgments

[The method of investigation](docs/method.md) is the canonical research method: a question is decided by comparing its recorded answers on the ordered checks, a verdict lists its conditions, a conditional verdict is a result, and a blocked or tied question is parked while work proceeds elsewhere. No general objection (dialetheism, global scepticism) suspends other questions; it is one queued question and a listed condition. The coordinator issues reasoned **overall provisional judgments** of current support (cumulative evidence, shared dependencies, objections, revision conditions). They may guide priority, qualified conclusions and explicitly provisional downstream premises; they confer no formal verification, frontier establishment or rival defeat. Keep proof validity, interpretation fidelity, premise warrant, objections and work status distinct ([integration contract](docs/systematic-corpus-loop.md#integration-and-revision-contract)). Personal assent is not warrant: never ask the owner to pick a metaphysical winner or create new `owner_approval` floor markings (existing ones are legacy runtime behavior). Consequential definitions, bridges, claimed defeats and influential judgment changes need the [independent semantic challenge](docs/systematic-corpus-loop.md#independent-semantic-challenge) of the final findings; the coordinator drafts the complete outcome first and follows the [bounded review-and-repair procedure](docs/systematic-corpus-loop.md#final-outcome-review-and-repair) before publishing. Use scoped assignments, substantive reassessment and explicit reopening conditions; investigate support, rivals, consequences, preconditions and connections as the target warrants. Whole-case maps, exhaustive sense forks, models and source campaigns are selected methods, not prerequisites. This changes no proof, source, schema or closure rule.

## Research hypotheses are not forced owner decisions

Before offering A/B/C to the owner, classify the alternatives: exclusive *actions or bindings needed now*, or coexisting senses, standards, rivals or frameworks. A disputed thesis is no decision gate. Keep each defensible alternative with its strongest arguments, objections and replies, compare implications, countermodels and bridges without presuming exhaustiveness or exclusivity, and issue provisional judgments. Ask a focused question only when a concrete next action needs an exclusive commitment that cannot responsibly be carried as explicit alternatives. "Investigate all options" is a complete decision: persist it and proceed without reopening a forced winner question. Example: PR #1297's whole-series standards stay rival standards (attempt `a5958e25-0904-46cb-a9e8-62ca5f3f5286`).

## Argument breadth and cumulative warrant

- **Breadth is progress** when it adds meaningful coverage or genuine support options. Counts describe scale, not merit; do not keep presenting count growth or unchanged frontier totals as a weakness.
- **Direct and conditional options coexist.** A proposition may be held on its prima facie merits **and** supported by arguments. A derivation never removes the direct option and is not penalized for adding open premises, sharing dependencies or raising expanded-route cost.
- **Cumulative warrant.** Do **not** demand an independent argument for every premise, nor treat reasons as worthless once they join the same web. Weigh prima facie plausibility, direct experience, successful inquiry, conceptual or practical preconditions, explicit arguments, network coherence, explanatory performance and substantive defeats of rivals together. Candidate primitives and preconditions of reasoning itself may be a stopping point once content, scope and defeaters are recorded. Ask whether support discriminates or begs the question; mutual implication or a closed proof cycle adds no warrant. Shared dependencies stay visible but are no penalty and no requirement to find disjoint proof trees.
- **Comparative tests** (strict self-refutation, epistemic self-undermining, no internal reason to adopt, contradiction of inquiry preconditions) are distinct. Failing one costs standing; surviving one may gain *relative* standing, not truth. The mere absence of a discovered objection is no proof. Do not manufacture objections or demand arguments merely because a proposition is primitive.
- **Progress reports** lead with what was clarified, connected, supported, tested or compared, including useful breadth and alternative support bundles. Establishment, independence and route cost answer only their diagnostic questions. Never report aggregate bare- or open-premise counts, deltas or ratios as progress or routine status (owner direction, 2026-11-24); keep individual assumptions, source depth and exact dependency changes inspectable; explicit route diagnostics remain available.

Provisional warrant stays distinct from Lean consequence and computed closure; no schema or proof gate changes ([cumulative warrant](docs/systematic-corpus-loop.md#cumulative-warrant-and-support-options)).

## Substantive Objection Standard

Do not introduce speculative, nebulous or merely conceivable objections as if they carried evidential weight. An objection must (1) identify the specific premise, inference or assumption it challenges; (2) explain the concrete mechanism of failure; (3) give independent justification for that mechanism; (4) explain its relevance to the actual argument; (5) distinguish established counterexamples from hypothetical possibilities. Independent justification is positive support beyond asserting conceivable failure or restating the objection; it does **not** require isolation from the rest of the graph or an endlessly prior proof. The same non-question-begging test applies to supporting arguments. A non-generalization claim names the relevant difference and why it matters. Invent no contrived alternatives for balance. The burden lies with the objection's proponent; an unspecified possibility of error is not evidence of error. If no substantive objection exists, say so plainly rather than manufacture uncertainty. Apply this equally to arguments for and against theism, naturalism and every other worldview.

- A recorded rival or objection names its target, mechanism and the mechanism's justification; otherwise record "no substantive objection identified". A finite countermodel is a fact about one formal interpretation: it shows a premise is needed there, not that it is false or doubtful, and is no evidence against it without that justification.
- "This case is special", "this may not extend" or "dropping assumptions may dissolve it" must name the difference and why it matters, or be removed or recorded as a weightless suggestion.
- The standard relaxes no proof, binding, source or closure rule: open premises stay open; a conditional theorem establishes only its conclusion under its premises.
- Reviewers apply it to objections exactly as to support; a failing objection presented as evidence is P1.

## Connect every library to the case

A verified library answering no question on a root route is not case progress: about 50 modal modules with 89 verified results never reached `STMT-CATHOLICISM-TRUE` ([decision record](docs/decisions/2026-11-07-02-connect-libraries-to-the-case.md)). No library, framework, vocabulary or result family is built or extended in isolation.

1. **Name the target before building.** Every brief and every PR adding vocabulary or results names the root-route node it serves: a premise discharged, argument connected or rival refuted (`truth frontier --routes`).
2. **Connect, or say why not.** The PR shows the connection in the computed `frontier-diff` or states a connection plan (target statement, missing bridge, blocker) that the handoff tracks; unconnected work is not case progress. CI gates: `truth connectivity --base <merge-base>` fails on a new, moved-out or previously planned statement that neither joins the root's typed component (arguments, inference steps, relations including `tests`; claims through relations, not attempts) nor records a valid `connection_plan`. Typed contact is not enough for results (owner decision, 2026-11-27): `truth orphans --base <merge-base> --gate` fails on a new, changed or previously placed verified result that neither reaches the root, nor is a placed diagnostic (`tests` a root-path node) or rival (typed rival relation), nor has a `connection_plan` on its conclusion targeting a root-path statement ([connection plans and placement](docs/corpus-model.md#premise-program-and-frontier)). Contrived edges and tautological bridges are unacceptable; passing a gate discharges no substantive obligation.
3. **Include idle work in prioritization:** inspect `truth orphans` when choosing a round. A bridge can be high-value but does not automatically outrank a live objection or missing warrant; judge research by the uncertainty it changes; route cost and thickness remain diagnostics.
4. **Investigate load-bearing senses and their relationships:** faithful definitions, consequential alternatives preserved, implication, equivalence or independence tested with the sense-index and bridge machinery; names or types alone establish no meaning; research rivals and premise warrant whenever informative. A [certified fork](docs/configuration-elimination-loop.md#certified-forks-for-selected-investigations) needs coverage only if its inference uses coverage, and exclusivity only if it uses exclusivity; overlapping or strength-ordered senses need not exclude each other, and no exhaustive enum or joint theorem is required first.

**Placement is plumbing, not warrant** (owner decision 2026-11-27, [decision record](docs/decisions/2026-11-27-02-curation-ends-mechanical-review-strict-main.md)). A result is placed or reaches the root when connected, not when supported. Progress reports keep four standings apart, mapping each reaching result's `truth orphans` provenance key:

1. **established**: the frontier's established statements (no key);
2. **conditionally supported by a substantive derivation**: `substantive`; `refutation_support` too, but only as support for that refutation of a recorded rival, not for a root route;
3. **connected only**: `transcription_closed` carries rule (d) closure to the root but no independent warrant; `transcription_self` and `restates_conclusion` (#2190) contribute at most rule (d) closure; `transcription_open`, `loop_back`, `registration_bare` and `unverified_route` carry no support to the root;
4. **planned**: placement state `planned` (no key).

A result of a superseded argument (#2342) has no standing: it is history, neither an orphan nor support (`superseded` in `truth orphans`). Counts are never progress ([progress reports](#argument-breadth-and-cumulative-warrant)).

## Selecting work and source ingestion

Select work from the owner-scoped investigation and its current handoff/issue under the loop's priority, exploration and synthesis rules; frontier reports and source candidates inform it. Without a named slice, choose a consequential unresolved question on a current #143 root route or a named bridge to one. Respect real dependencies; neither a favored conclusion nor cheap formal work may monopolize the queue. A useful finding alone does not end available research. Source ingestion for a frontier obligation follows the [candidate procedure](docs/systematic-corpus-loop.md#2-candidate-the-next-contiguous-source-range); keep the issue/handoff on the end-to-end argument and the source and failed-attempt evidence in corpus records.

## Fresh subagents for issue work

In a workloop the coordinator delegates each issue or bounded investigation to a fresh subagent, splitting broad issues into reviewable slices with explicit file and argument ownership; a phase transition alone needs no new agent, and routine corrections stay in the loop. The [worker ownership and integration contract](docs/systematic-corpus-loop.md#worker-ownership-and-integration) (ownership through semantic and CI repairs, scoped context, review order, validation reuse, coordinator-owned integration) and the [parallel-lane policy](docs/systematic-corpus-loop.md#parallel-lanes) (two distinct targets, reserved review capacity, shared semantic baselines, no waiting barrier) govern; reporting follows [Research continuation and stopping](#research-continuation-and-stopping).

## Research continuation and stopping

Research has no default token, time, depth, batch or PR budget; an assignment fixes question and ownership, not depth. Continue while a concrete relevant next step exists, within explicit owner limits and runtime constraints.

- **Walk the argument:** fix meanings, state the strongest rivals with their positive replacement accounts, derive their further commitments under explicit assumptions, and where a rival survives descend into the relevant premises and subarguments and reconnect findings to the parent. A surviving model or open premise is an intermediate finding, not a stop. A rival's price is not unreasonable for being unusual; name its conflict with an accepted floor item or its own commitments. Keep unresolved rivals visible without forcing a refutation.
- **Workers report a branch** when it is resolved under stated assumptions, needs unavailable evidence, capabilities or a genuine owner decision, repeatedly hits the same obstacle with no materially different test, or a more consequential question warrants a scope change; they continue other useful work in scope. A blocked approach is not an exhausted question.
- **Persist before reporting:** results, gaps, the strongest standing rival and its price, approaches tried and why they failed, next tests, in existing records, attempts and the linked note; return a compact delta with evidence and exact revision, and no tracker.
- **The master owns continuation:** it assesses each report against the whole argument, reuses unchanged evidence, and continues the branch, supplies a dependency, assigns another approach or redirects, respecting ownership and using fresh workers for unrelated slices. A worker's dead end does not end the master investigation.
- **PRs are checkpoints:** publishing a result, completing a batch, green CI or finished review does not end the investigation; continue in scope without asking again. Proof gates and merge authority are unchanged.
- **The master stops** when the scope is substantively resolved, every remaining branch has a concrete blocker, or the owner stops it, and says so in the one handoff. A runtime interruption leaves a resumable handoff, not a completion claim.

## Worker brief and handoff

The master gives each worker a compact brief:

1. **Target:** proposition, parent question/argument family and root obligation advanced: a root-route node, or a named bridge, connection plan and blocker; and why it is independent of the other active target. An unbuilt bridge is not an existing route; a target serving no root route is rejected.
2. **Starting result:** baseline revision and the exact theorem, reviewed finding or attempt to build on, with scope and assumptions; for formal reuse, statement IDs, selected definitions and senses, and the Lean declaration. Without one, the closest evidence and what the search left open.
3. **Question that could change the judgment.** Apply the [assignment check](docs/systematic-corpus-loop.md#check-the-assignment-before-starting) before dispatch or reopening. Use the [parent argument and rival comparison](docs/systematic-corpus-loop.md#from-a-disputed-premise-to-a-conclusion) even for a single route. Identify which part of the comparison the worker owns and what each answer would change. The coordinator owns the [return to the parent](docs/systematic-corpus-loop.md#when-the-parent-question-has-been-answered).
4. **Expected value:** the useful change sought, with expected premise effects where relevant; a finding may clarify without discharging.
5. **Ownership and reassessment:** file/argument ownership and the conditions for reporting a resolved or stalled branch. No work cap; an honest no-result report names approaches, obstacle and next test or reopening condition.

A substantial frontier brief states thesis, selected meaning, downstream purpose, serious rivals and evidence; the worker may refine it, and no complete tree or rival list is required. It lives in the one handoff or issue.

Issues follow the [research issue contract](docs/systematic-corpus-loop.md#github-research-issue-contract), including its requested delivery and acceptance evidence and its dispatch and reconciliation rules; an issue assignment or returned handoff starts from the [issue brief](truth/README.md#starting-from-a-github-issue) on current `main`. PRs follow the [PR completion contract](docs/systematic-corpus-loop.md#pr-completion-contract). Both bind issues and PRs made by CLI or API. A new verified non-transcription argument is **conditional support-option** progress even if it replaces one leaf with several open premises; record the new obligations separately; neither it nor a lower route cost establishes its conclusion.

Workers use the coordinator's checked environment and a warm clone ([worker environment](docs/agent-operations.md#worker-environment)); a seeded build is readiness, not verification. Before handoff or retirement, persist verified source findings, rejected interpretations with reasons and gaps in existing passage, claim, definition, disambiguation or candidate records or linked notes, with precise witness locators and sourced readings kept distinct from open commitments. Temporary files are never the only copy; no claim is created merely to record activity.

## Concise reporting and persistence

1. **Report changes** (a finding, decision, failure, merge or blocker), not unchanged plans, status or check inventories; one short verified-wait update during a long wait.
2. **Timings only when relevant** (requested performance work, an unexpectedly slow run); omit routine startup/build histories and unavailable-metric disclaimers, which stay in CI or command logs.
3. **Focused PRs:** problem, change, premise effects, essential validation, remaining gaps, with the claim/type self-sweep and computed `frontier-diff`; link check evidence instead of narrating runs, adding a reproduction command if needed.
4. **One current handoff,** the file [docs/handoff.md](docs/handoff.md), edited by the coordinator alone in the PR that changes the state it describes or at the end of a session (owner decision, 2026-12-11; a handoff comment on an issue is detail the file links to, never the handoff itself): exact head/branch, open work, verified and unverified scope, next step. Workers return a delta and references; the handoff links rather than copies.
5. **Preserve research substance** (sources and locators, interpretations, rejected approaches and reasons, counterexamples, proof boundaries, gaps) in existing records or linked notes; shorter reporting must not remove it or replace it with chat history, temporary logs or duplicated progress narratives.
6. **Trust completed work** (owner instruction, 2026-10-28): reuse reports and check evidence for unchanged inputs and dependencies; focused diagnostics in development, final CI for the delivered revision; no repeated full builds, binding, Comparator, NanoDa, test suites or review rounds at each handoff. Rerun affected checks for relevant changes, concrete failures or unresolved findings. Self-sweep a batch before its first push; combine related findings into one PR where practical.

## Premise dossiers and attempts

Retrieve before inventing with the [retrieval commands](docs/agent-operations.md#retrieval-before-research), which also state what they do not certify: `truth related` (or `index search`) before new vocabulary, `context` for an existing argument or result, `synthesis` for a statement's recorded assessment and the arguments that use it, `brief` and `novelty` before judging maturity or novelty, `semantics` and its preflight before a derivation, `dossier` for every premise touched, and `reviews` for the earlier review findings on every record touched.

Before handoff, update `corpus/attempts/` for failed derivations, rejected readings, source searches and other substantive attempts, including successes; correct an existing attempt rather than duplicate it, and create no philosophical claim merely to log activity. Record exact target statement IDs, outcome, findings, blocker and result/claim/PR evidence. Attempts and computed dossiers change no proof or closure status. Each attempt a worker creates or updates appends itself to `workers` (role, provider, model, effort, date, PR) (owner direction, 2026-11-26). Format: [premise dossiers](docs/premise-dossiers.md).

## Lanes and shared files

Work runs in parallel lanes (#416); each owns directories and their corpus records:

- **Lane A — Fourth Way and attributes:** `TruthCore/Latin/`, `TruthCore/Case/` (stages 1–2), `TruthCore/Results/Aquinas/`, `TruthCore/Results/Case/` (stages 1–2).
- **Lane B — stage 3 (paused, owner decision 2026-12-11: the [current research focus](#current-research-focus) defers its subject; ownership below is unchanged and no new lane B work starts until that phase is selected):** `TruthCore/History/`, `TruthCore/Greek/NewTestament/`, `TruthCore/Case/Catholicism/StageThree/`, `TruthCore/Results/Case/Catholicism/StageThree/`, `TruthCore/Results/Comparison/Resurrection/`, the module `TruthCore/Comparison/Resurrection.lean` (in lane C's `Comparison` area, so a new sibling module there is a cross-lane edit), New Testament and Church sources.
- **Lane C — everything else, and the single writer of tooling:** CI, `AGENTS.md`, `scripts/`, the explorer and all other `TruthCore/` areas.

Edit outside your lane only where needed (e.g. a shared definition or `DISAMB-MOTION`), minimally, listing every cross-lane file in the PR. Shared tables and import lists are generated, never hand-edited; merging `origin/main` before every push and regenerating them follow [generated shared files](docs/agent-operations.md#generated-shared-files). When a train merges parallel lanes of one research program, the coordinator runs one reconciliation pass that connects sibling modules (import or compose, or a relating lemma) or records in the program's handoff why they stay separate ([procedure](docs/systematic-corpus-loop.md#reconciling-parallel-lanes-of-one-program)).

## Local Lean preview service

When the coordinator supplies a [local preview](docs/agent-service.md), it owns startup, health checks, dependency refresh and shutdown and gives workers endpoint, workspace and session. Workers keep isolated canonical clones, use the shared session under its lease, and treat each response as bound to its exact revision and inputs. Reuse the pinned toolchain and dependencies; without a preview, use the CLI. A new service experiment is a selected tooling task; the service stays local and authorizes no external Lean dependency. Interactive diagnostics replace none of the final build, binding, axiom, Comparator and NanoDa checks.

## Permanent invariants

Their one normative wording is the [full wording](docs/agent-operations.md#permanent-invariants-full-wording) in agent operations, which binds like this file; this list keeps the numbers and names that code and records cite ("AGENTS.md invariant 16").

1. Research before formalization.
2. Materialize, do not remember.
3. Source integrity is not source fidelity.
4. Statements have independent identity.
5. One defensible reading per claim.
6. Do not merge by similarity.
7. Reuse before invention.
8. Weakest faithful formalization.
9. No premise smuggling.
10. Inference is explicit.
11. Global cycles are allowed; circular proof is not.
12. Challenge is frozen before solution work.
13. Formal verification is not source verification.
14. Mathlib for mathematics; no other dependency without an owner decision.
15. Do not build identity infrastructure early.
16. A transcription is not a proof.
17. Compose, do not restate.
18. Source kinds are frozen.
19. truth-core is self-sufficient.

For the case for Catholicism (epic #143), its binding owner principles and working method, read [the Catholic case](docs/catholic-case.md) first; entity and verification boundaries are in the [corpus model](docs/corpus-model.md) and [source evidence](docs/source-evidence.md).

## No new debt; scout's rule

"we don't introduce new debt, and we refine all this bit by bit, with the scout's rule."

- **No new debt.** New or changed prose, records and Lean pass the current gates in full. Allowlists and ratchets (`corpus/lexicon-allowlist.json`, `corpus/sense-index-allowlist.json`) only shrink. A check is never silenced by an allowlist entry, a sense link that does not match the use, or a weakened gate.
- **No gate-passing that hides meaning.** Never pass the lexicon gate by adding a sense to a shared lexicon entry (every record linking that sense then passes for the word, whatever its prose means), by a new entry or form that re-traces old prose it does not fit, or by an ordinary synonym whose entry's `technical_separation` excludes the use; link the sense the prose uses on the record, name the formal relation, or leave the finding. `truth lexicon check --base` prints, for each entry sense change, new entry and added form, the unchanged fields it alone clears or newly traces, and fails one that reaches more than 20 unless the entry's `note` records the reviewed count. Gate-passing rewrites made after an independent semantic challenge get their own short delta review.
- **Scout's rule.** A PR that edits a record's prose leaves that record cleaner than it found it: fix the remaining lexicon findings (untraced words, unlinked multi-sense terms) in that record's other prose fields where the right sense is clear; where it is not, leave it and name it in the PR body rather than guess. Purely mechanical edits (generated-file regeneration, bulk link backfills, renames) are exempt.
- **Deliberate cleanup** takes records on root paths first (`truth frontier --reaching-root`) and the most frequent multi-sense terms first. The backlog is refined bit by bit, never by bulk-linking a sense without judging each use.
- **Advisory for now:** `truth lexicon check --base` reports the scout findings without failing; the owner may make the rule blocking later ([procedure](docs/lexicon.md#no-new-debt-scouts-rule-owner-direction-2026-12-09)).

## Formalization, verification and review gates

Each source reading or argument follows the [atomic work item](docs/agent-operations.md#one-atomic-work-item) (steps 1–6: source evidence for attributed work, reuse, formalization, fidelity critique, argument records with a frozen Challenge and separate Solution, missing premises). Its gates are stated once there:

- **Verification coverage** ([step 7](docs/agent-operations.md#7-verify-the-three-boundaries)): build, `truth check`, bundle audit, `bind-check`, Comparator and NanoDa; only a Comparator pass makes an argument mechanically verified.
- **Self-sweep** ([step 8](docs/agent-operations.md#8-self-sweep-before-requesting-review)): `scripts/preflight.sh` before pushing (it includes the connectivity, placement, lexicon and [reuse-claims](docs/systematic-corpus-loop.md#reuse-review) gates); `truth attribution-check` before the first push; the [Review guidelines](#review-guidelines) and the [recurring semantic defects checklist](docs/systematic-corpus-loop.md#recurring-semantic-defects-pre-push-checklist) before requesting `@codex review`; the claim-vs-type comparison in the PR body; no research draft PR without the [independent semantic challenge](docs/systematic-corpus-loop.md#independent-semantic-challenge) or a handoff naming it as pending.
- **Committed reviews (owner direction, 2026-12-10).** Every independent semantic challenge, re-check and delta review is committed to `docs/reviews/pr-NNNN.md` in the PR it reviews before that PR merges (the coordinator commits the reviewer's file to the branch), or in a follow-up PR when it happened after the merge; never only in scratch, chat or a PR comment. A PR that touches records with earlier review findings (`truth reviews ID`, also shown by `context`, `dossier`, `brief`, `semantics` and `lexicon show`) cites them and says how it builds on or departs from them; repeating a rejected reading or approach needs a stated reason ([procedure](docs/systematic-corpus-loop.md#committed-reviews)).
- **Which pull requests need the independent challenge (owner decision, 2026-12-15).** `scripts/pr_class.py` reads the class off the diff. A PR that only adds verified results over statements that already exist (`consequence`) may merge on green CI with no independent challenge. A PR that adds or touches a sense, definition, statement, relation, bridge, verdict, research note, the method or the floor vocabulary, or changes an existing argument, result or Lean file (`meaning`), keeps it, and CI fails such a PR until `docs/reviews/pr-NNNN.md` is committed. The check sees paths and that the file exists; the reviewer's finding, not the class, says whether the PR is sound ([classes](docs/agent-operations.md#which-review-a-pull-request-needs)).
- **Premise reporting** ([step 8](docs/agent-operations.md#8-self-sweep-before-requesting-review)): intended and actual root-path premise changes from the computed `truth frontier-diff`; non-proof work says "none" or "no premise change".

## Source checks stay offline

Full-source verification is not a repository standard. CI, scheduled/manual workflows and routine local gates never refetch historical witnesses or depend on source hosts staying available or byte-stable. Validate source records, claim bindings and attribution records offline; test extraction on local fixtures. Use `source_evidence.py materialize <PASSAGE-ID>` only for selected source research, and read the cited material before attributing a claim. Missing cached text is no evidence it was never read; a green offline check certifies neither bytes nor fidelity ([validation](docs/source-evidence.md#validation)).

## Review guidelines

Every code review (including `@codex review`) also tries to **understand and accept** each proof the change presents; the repository, not the reviewer's background knowledge, must make it convincing. Apply this to every result, argument or statement added or modified on a path to a root (`truth frontier --reaching-root`; `STMT-CATHOLICISM-TRUE` is the default root):

1. **Restate it:** what it concludes, from which premises, through which steps, and which Lean theorem binds it (`corpus/results/*.json` → `theorem`; the Challenge freezes its type). Say whether you accept that the conclusion follows on the repository's evidence (Lean statement, premise statements and claims, definitions). Lean checks consequence; you check that the Lean statement says what the prose and source claim say.
2. **Find the definition of every load-bearing term:** list each term whose meaning the conclusion depends on (e.g. *being*, *act*, *potency*, *cause*, *per se*, *maxime ens*, *God*, *true*) and locate its `corpus/definitions/*.json` record linked through `definition_ids`, either sourced (`claim_ids` to claims whose pinned passages give it) or stipulative (a `note` saying why and what would source it). Check it matches its Lean declaration and the statement's use.
3. **Find the disambiguation of every ambiguity** (several senses, a reading choice, premises that could use a word differently): a `corpus/disambiguations/*.json` record linked through `disambiguation_ids` or reached via a linked sense definition. Check that its `resolution` says which sense each use takes and why the argument does not pass between senses.
4. **Report gaps by severity,** each naming exactly what is missing (term, statement or argument ID, what the record would have to say). P1:
   - a load-bearing term with no definition, or with a definition wrong in a way that changes what is proved (it does not match the Lean declaration or the statement's use);
   - an ambiguity, equivocation risk or reading choice with no disambiguation covering this use;
   - an unstated reading step: prose or claim says more or less than the Lean statement and no record says which reading is formalized;
   - a gap between the Lean statement and its paraphrase or source claim (quantifier scope, modality, time, identity, causation, or a parameter treated as defined);
   - any proof, prose or record claiming more than its source or theorem supports, including the [claim-vs-type](docs/agent-operations.md#8-self-sweep-before-requesting-review) gaps: a theorem hypothesis not listed as a premise (including nonemptiness or satisfiability side conditions), a property of a particular model or witness presented as following from its existence, a source condition (same-sense cause, restricted domain, species/genus scope) lost from the Lean type, or an added condition attributed to a source that does not state it;
   - an objection presented as evidence that fails the Substantive Objection Standard.

   A missing `definition_ids` link is P2 when the term already has a correct definition, or when covered by the (closed) definition-coverage issue #216; report all such links in one finding per review, not one per cycle. Writing "this depends on what is meant by …" means a definition or disambiguation is missing: report P1 instead of guessing. An open or doubtful premise is not a P1: open premises are the frontier. Report only what stops you from understanding and accepting the step.
5. **Test reuse** ([procedure](docs/systematic-corpus-loop.md#reuse-review)): for every new Lean structure, primitive or law, name the closest existing declarations (`truth related`, a grep of `TruthCore/`) and say why the new one is not one of them, or ask for an import, a composition or a relating lemma. A prose reuse claim must be backed in Lean: an unbacked one is prose claiming more than the Lean, a P1, whether the `truth reuse-claims` gate fails on it (`fail: reuse:`), reports it (`scout: reuse:`) or cannot see it.
6. **Report everything in one pass,** not stopping at the first finding, grouped by kind (overstated or unstated readings, missing definitions, missing disambiguations, Lean/prose gaps, unrecorded reuse, other bugs), re-checking every attributed claim and every `definition_ids` and `disambiguation_ids` link in the diff. P1s that overstate a proof are fixed in the PR; P2s and coverage gaps go to a follow-up issue.

`truth check` enforces the mechanical part (links resolve; sourced definitions have known claims and stipulative ones a note; disambiguations have two known senses; every definition is used; an argument using two senses of a term links its disambiguation; cited `STMT-`, `DEF-` and `DISAMB-` ids exist). Whether a term *should* be linked is this review's judgment. The explorer lists terms per page and at `/definitions`.

## Naming

Lean namespaces, opaque UUID corpus ids (owner decision 2026-11-07: never mint a readable id), labels with sense tags and legacy aliases follow [naming](docs/agent-operations.md#naming).

## Provenance of sections

Section headings carry no dates, so links to them stay stable. The owner directions behind them: Current research focus (2026-11-17); Lean first and encode first (2026-11-25 and 2026-11-03); Logic first; attribution when selected (2026-11-05 and 2026-12-11); Conditional framework exploration (2026-10-31); Exploration and batch certification (2026-11-07); Research policy and provisional judgments (2026-11-10; method of investigation 2026-12-14); Research hypotheses are not forced owner decisions (2026-11-09); Argument breadth and cumulative warrant (2026-11-12); Substantive Objection Standard (2026-11-12); Connect every library to the case (2026-11-07); Fresh subagents for issue work (2026-11-08); Research continuation and stopping (2026-11-10); No new debt; scout's rule (2026-12-09); Source checks stay offline (2026-11-11). The dated records are in [decisions](docs/decisions/); where an older record differs from this file, this file governs.

<!-- BEGIN:turborepo-agent-rules -->

# This is NOT the Turborepo you know

Turborepo configuration, task behavior, and CLI commands can vary between installed versions and may differ from your training data. Resolve the `turbo` package from this file's directory or relevant workspace; in monorepos, it may not be visible from the repository root. For example, run `node -p "require.resolve('turbo/package.json')"` from a workspace that depends on `turbo`.

Read `docs/README.md` inside that installed package first, then read the relevant pages from its `docs/` directory before changing Turborepo configuration or commands. Heed deprecation notices. These bundled docs match the installed package version and are available without network access.

This block is written and re-added by `turbo` before repository-scoped commands when an AI agent is detected. In the Turborepo source repository, its template is defined in `crates/turborepo-cli/src/cli/agent_guidance.rs`. Removing the managed block while updates are enabled means a later qualifying invocation will add it again. Set `"agentGuidance": false` in the root `turbo.json` or `turbo.jsonc` to opt out; this does not remove an existing block. Keep the block committed with your work to avoid an uncommitted change on the next agent invocation.
<!-- END:turborepo-agent-rules -->
