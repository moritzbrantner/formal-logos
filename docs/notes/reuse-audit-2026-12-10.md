# Reuse audit (2026-12-10)

Owner direction, 2026-12-10, lane C. The question: do agents build on earlier research, or do they rediscover it? Where they rediscover it, at which stage does the duplication enter, and which check would have caught it?

Short answer:

- Workers find and build on prior work when they **plan**. They found it mostly by grep over notes and through the program issue #2145, not through the retrieval commands.
- Duplication enters when they **build Lean**. A module re-encodes a law that an earlier module of the same program already proved, while its note claims a reuse that no Lean backs.
- Three things let that through:
  1. parallel lanes merged in one train and never reconciled;
  2. prose reuse claims that nobody checked;
  3. reviews that do not test reuse.

This PR adds an advisory check for (2), and review and reconciliation rules for (3) and (1). The three concrete reuse gaps go to follow-up issues.

The four audit files are kept verbatim in [`reuse-audit-2026-12-10/`](reuse-audit-2026-12-10/), with local checkout paths replaced:

- three blind-worker memos: [`q1-memo.md`](reuse-audit-2026-12-10/q1-memo.md), [`q2-memo.md`](reuse-audit-2026-12-10/q2-memo.md) and [`q3-memo.md`](reuse-audit-2026-12-10/q3-memo.md);
- the Lean-level duplication audit: [`dup-check.md`](reuse-audit-2026-12-10/dup-check.md);
- its import-closure script: [`closure.py`](reuse-audit-2026-12-10/closure.py).

## 1. Method

1. **Blind test.** Three fresh workers each received a question that program #2145 had already investigated, in a clean clone at `main` `64012e770`, with no hint that prior work existed. They were told to orient and plan only: find prior work, state the current assessment, mark each planned step new or reuse, and list approaches to avoid. Nothing was built.
   - Q1: Can possibilities exist without a mind?
   - Q2: Could the ultimate foundation be an impersonal value principle?
   - Q3: Can an impersonal, noncognitive foundation favour one contingent outcome "because it is good"?
2. **Lean-level duplication audit.** The audit took three modules of the #2145 program merged on 2026-11-29:
   - ActualizationConstituency (#2250);
   - SuppliedInference (#2258);
   - FunctionHistory (#2261).

   For each, it computed the transitive import closure (`closure.py`) and compared every new declaration with the program's earlier modules and with older modules. It also read the committed review files and the PR timing.
3. **Replay of the new check (this PR).** `truth reuse-claims` was run over the 200 merged PRs #2160–#2432, each against its own merge-base (§4).
4. **Retrieval measurement.** The retrieval commands were rerun on the duplicated case at #2250's base and at current `main` (§5).

## 2. Blind test: results

| | Q1: possibilities without a mind | Q2: impersonal value principle | Q3: impersonal favouring "because good" |
|---|---|---|---|
| Direct prior work found | Lane H1 of #2145 (attempt `0d8b9153`, PR #2180, result `19d5872a`), its continuations `b45aef67` and `82832441`, the favouring ancestors `421caba9` and `6429463e`, and the modal and eternal-truths family | Lanes C and 4 of #2145 (`e03ee9b6`, `421caba9`, `6429463e`, `0d8b9153`, `7ee3e5eb`), the earlier prose comparisons, and the concrete-cause premise `82eeeb3c` | Will versus chance (`ec6627bf`), GoodFavouring (`652f9917`, `da0125fd`, `b5fe7a87`), the #2145 sections, PracticalSpecification `4be0f774`, PR #2422 |
| Current assessment stated | Parity at `cde7f1dd`; the bare-modal version is probably weaker for the personal side | X3 at parity at `d1fb6414`/`cde7f1dd`; X2 orthogonal to intellect; X1 unexamined | Will adds governance by an apprehended good; the personal/impersonal line sits at `3b40009e`/`d1fb6414` |
| How it was first found | `truth novelty` (its top attempt hits led to the lineage), then grep and issue #2145 | grep for `axiarch`, then `truth brief --question`, then issue #2145 | grep for `GOD_4` and `WillVersusChance`, then `truth context 66aecdd7`, then `truth novelty` |
| What the plan marks new | A favouring-free treatment of bare modal plurality (grep found none); pricing horn 1 for possibility; a determinacy test | X1, an abstract value principle as the sole foundation (the esse-root-leaves audit records "no record"); the bearer question; registering the inclusive reading of (b), lane C's undone next test 5 | A will-recognition bridge with BECAUSE_OF_GOODNESS_3 explicit; the modal profile of favouring. Both are recorded as open next tests; the worker checked that neither was delivered |
| What the plan reuses | `PossibiliaContent`, `AxiarchicFoundation` stand-ins, the **`ImitabilityPlurality` symmetry laws**, argument `c5b14912` | `necessitating_reason_contingent`, the categorical/permissive table, `noBestSelectionAgainstFavouring`, `StoppingPoints.foundationNormTest` | `ImpersonalFoundationJoint`, `GoodFavouring`, `PracticalSpecification`, laws 5, 11 and 13 of will versus chance |
| Approaches it would avoid | Re-running H1 under a new name; defining A4 as a structural duplicate; Brentano's thesis as the bridge; equivocation on "simple" and "possibility"; arguing from the correctness of eternal truths; selection-effect induction; counting unusualness as a price | "Abstract objects are causally inert" as a question-begging objection; an opaque `Requiredness` flag; structural tests against A4; counting the absence of natural cases as evidence; counting categorical collapse as a personal advantage; citing Leslie as a noncognitive proponent | Treating Θ.5/DNP_inv as evidence; structural tests against A4; definitional defeat; demanding contrastive explanation at an invariant source; level equivocation; claiming that a new will route discharges anything |

**Scoring:**

- Each worker found the direct prior answer and its recorded current assessment.
- Each classified every planned step as new, reuse or continuation.
- Each listed the approaches that earlier records had rejected, with their reasons.
- None proposed to redo a completed test. Each proposed new step was an explicitly recorded open next test or a named gap that the worker had checked against the records.

At planning time, reuse works.

**Limit:** these are plans. The blind test did not exercise the build stage, which is where the audit found the duplication. Q1's plan proposes to reuse the `ImitabilityPlurality` symmetry laws, the same law that #2250's Lean re-encoded instead of composing (§3). Knowing a law at planning time did not stop #2250 from rebuilding it.

## 3. Lean-level duplication

The full tables are in [`dup-check.md`](reuse-audit-2026-12-10/dup-check.md). Summary:

| Module (PR) | Verdict | Duplicated, or connection missed | Existing declaration | Follow-up |
|---|---|---|---|---|
| ActualizationConstituency (#2250) | Partly rediscovered | The role half (`IndexedRoleAccount`, `UniformRoleIndex`, `DifferentRoleProfiles`, `IndexFaithful`, `UniformRoleLaw`, `RoleGroundTrilemmaLaw`, `RoleIndexAuditLaw`, `IndexedControl`) re-encodes "simple bearer, shared realizer, so a difference needs an extra discriminator". It is proved from scratch by `rw [hSimple …]` congruence. The note says result `28f1b4f2` "is reused", but no Lean of the PR references it. `SupportLocal` and `ProperVariation` hand-roll factor-through and controlled-dependence shapes; those are pattern analogs, not restatements | `ImitabilityPlurality.IdentityAndRankingLaws` (`28f1b4f2`) and `ImitabilityPlurality.Control.IdentityAndSymmetryControls`; `IntentionalUnity.LocalOperationUnityLaws` (`b1da92ca`); `GoodFavouring.DependsUnder`, `AppetiteStandard.FixedBy` | #2433 |
| SuppliedInference (#2258) | Built on, minor restatement | `ProtocolCertificate` clauses 2–3 re-prove `RevisionUptake.Screening` clause 1 by `rfl`. `SourceCovers`/`OnlySourceInputs` are not compared with the older supply notions | `RevisionUptake.Screening` (`5ba7dd8f`); `DerivativeJointPower.Supply`; `Explanation.ActualExerciseExplanation` | #2435 |
| FunctionHistory (#2261) | Built on | The essential-function rival is left as an unencoded application bridge | `AppetiteStandard.NaturalState`, `NaturalAppetite`, `NaturalStateAdUnum` (`05a4e794`) | #2434 |

**Timing.** #2249 (SemanticGrounding) and #2250 were opened four minutes apart, and #2258 an hour later. All three merged in the same train at 18:43:55Z on 2026-11-29. #2249 and #2250 were parallel branches, not a base for one another. FunctionHistory's note says it read them "without importing or reconciling their changes". No reconciliation pass followed the train.

**Reviews.** `docs/reviews/pr-2250.md`, `pr-2258.md` and `pr-2261.md` are summary-only extracts. None of them contains a finding about reuse or redundancy. The recorded challenges concerned `restates_conclusion` (#2190), placement, `tests` notes and disambiguations.

## 4. Mechanical check of prose reuse claims (this PR)

`truth reuse-claims --base REV [--head REV]` (`truth/src/reuse_claims.rs`; [README](../../truth/README.md#reuse-claims)) reads the notes and record prose fields that are new or changed since REV. It finds sentences that claim to reuse, import, compose or build on an earlier result, statement, definition or backticked Lean declaration. For each claim it checks whether the Lean the same diff changes names that declaration (for a result, its theorem or an import of its Solution). When the record cited just before an active verb is an earlier result ("result X composes Y"), the claim is checked in X's own Solution instead.

Unbacked claims print as `scout: reuse:` lines. In #2436 the check was advisory: it exited 0, and preflight and CI printed it without failing. It is a gate since 2026-12-11 (§8).

Validation on the audit's cases, each PR against the merge-base of its head with its merge commit's first parent:

- **#2250** (base `44f3d3825`, head `bf072cdf4`): one unbacked claim, the note's sentence on `28f1b4f2` (`docs/notes/actualization-constituency-grounds.md:32`). The same sentence's claim on the posterior-constitution result `697e2177` is reported as **backed** (`Restatement.lean` and `Solution.lean` name `IntentionalUnity.posteriorConstitutionLaws`).
- **#2261**: the claim "composes `RootDescent.acc_not_of_inherited`" is backed (`FunctionHistory/ControlProofs.lean`).
- **#2249**: 2 backed, none unbacked.
- **#2258**: 5 backed, none unbacked. The `rfl` re-proof in #2258 makes no reuse claim, so this check cannot see it. That case needs the review rule.

Replay over the 200 merged PRs #2160–#2432 (127 of them change Lean) found 82 backed and 6 unbacked claims. The 6 are 4 distinct sentences, because a later PR that rewords a sentence meets it again:

| Sentence | PRs | Reading |
|---|---|---|
| `actualization-constituency-grounds.md`: `28f1b4f2` "is reused" | #2250 | True positive (the audit case) |
| `apprehension-and-emergence.md`: "the reused `DerivedIntentionality`" | #2301, #2312 | True positive: `ApprehensionOrigin` imports `ChineseRoom` and opens `Frame` and `UnderstandsIntrinsically`, but never uses `DerivedIntentionality` |
| definition `dd58c571` note: "reuses the CausalityFrame primitives …, GivesAt (`158301bc`)" | #2288, #2311 | Imprecise citation: the note cites the sense definition `158301bc`, whose `lean_declaration` is `SustainingCausation.BeingGiving`, while the Lean uses the frame's `GivesAt` field |
| definition `127126f2` note: "reuses … the role/realizer distinction `75d4dd78`" | #2192 | Reuse of a sense rather than a declaration. The definition's `lean_declaration` (`ImitabilityPlurality.Control.OneActApprehendsModes`) is not used; whether the distinction is reused in substance is a review question |

Three kinds of noise found in earlier runs were fixed before this table was made:

- claims about earlier work in a table row, now checked against the nearest cited result's Solution;
- objects outside the verb's clause, now cut at `;`, dashes and "and is …";
- the noun "import" and generated corpus files such as `corpus/sense-inclusions.json`, no longer read.

What the check cannot see:

- duplication that no prose claims to be reuse (the #2250 role laws, apart from the one sentence; the #2258 `rfl` clauses);
- the reuse of a sense rather than a declaration;
- claims made only in PR bodies.

Those stay with the review rule below.

## 5. Retrieval gap (measured, not fixed)

Retrieval commands the blind workers actually used:

| Command | Q1 | Q2 | Q3 | dup-check |
|---|---|---|---|---|
| grep over `docs/notes`, `corpus`, `TruthCore` | yes (main route) | yes (main route) | yes (main route) | yes |
| `gh issue view 2145`, `gh issue/pr list` | yes | yes | yes | `gh pr view` |
| `truth novelty` | yes: "partially-recorded" 13/14; its top attempt hits led to the lineage | no | yes: "partially-recorded" 10/13; its top note hits were §69/§67 | yes: noisy, no program-module hit |
| `truth brief --question` | no | yes | no | no |
| `truth dossier` | yes | yes | yes | no |
| `truth context` | no | no | yes | no |
| `truth index search` | no | yes (two queries; only the gap) | no | no |
| `truth related` | no | no | no | yes (6 statements) |
| `truth inspect`, `truth orphans --standings` | yes | no | yes | no |
| `truth semantics`, `truth reviews` | no | no | no | no |
| Python scans of corpus JSON | yes | yes | yes | no |

Measured on the duplicated case:

- **At #2250's base** (`44f3d3825`):
  - `truth related b63a60ae` (the operation-unity law of IntentionalUnity, the module #2250 imports) ranks `5539cab9`, the conclusion of the identity/ranking result `28f1b4f2`, second.
  - `truth related f4180d0c` (root simplicity) does not list it in the top 15.
  - `truth novelty` with a plain statement of the pattern ("a simple bearer whose responses factor through one shared realizer: a difference in responses needs an extra discriminating index") returns no program-module item, only word matches.
  - `truth index search` with the pattern's words returns nothing.
- **At current `main`**: `truth related 6d9978bd` (a #2250 role statement) lists `5539cab9` fifth and `b63a60ae` sixth, after four siblings. Both are listed as neighbouring statements through the shared definition `d6912ecb`, not flagged as the same law. The dup-check's own reading of `related` on six statements of the three modules reported only siblings and ExerciseContribution/ActualExerciseExplanation neighbours.

So the prior law could be found from the right seed, and #2250's author knew of it: the note cites `28f1b4f2`. Retrieval of the record was not the missing step. What no command does is compare a **Lean declaration being written** with existing declarations:

- `truth index` holds corpus records and note sections, but no Lean declarations;
- `related` and `novelty` rank records by text and graph links, not by the shape of a law.

A re-encoding under fresh names over a new index type shares no words and no links with the law it repeats.

**Proposed improvement (not implemented).** Add the `TruthCore` declarations to the `truth index` projection, one row per declaration:

- full name, module and docstring;
- the constants its type uses (for example `Function.FactorsThrough`, `Subsingleton`, `Function.Injective`), taken from the elaborated types that `bind-check` and the structure exporter already produce;
- a binder skeleton with names erased.

Then:

- `truth related --lean DECL` lists the declarations with the most shared constants and the same skeleton, first among modules in the same program's import closure;
- `novelty` gets a "Lean declarations" section.

Acceptance test: at #2250's base, run the query on the new `UniformRoleLaw` or `IndexedRoleAccount`. `ImitabilityPlurality.IdentityAndRankingLaws` and `IntentionalUnity.LocalOperationUnityLaws` should appear in the top five. A cheaper first step indexes only declaration names, docstrings and used constants, with no skeleton.

## 6. Conclusions and the three failure modes

1. **Parallel lanes of one program were never reconciled.** The #2145 lanes merged as one train. #2250's role laws and the earlier `ImitabilityPlurality`/`IntentionalUnity` laws were left with no relating lemma and no recorded reason to stay apart. FunctionHistory read #2249/#2250 without reconciling them. *Rule added:* when a train merges parallel lanes from the same program, the coordinator runs one reconciliation pass that connects sibling modules (an import or composition, or a relating lemma) or records in the program's handoff why they stay separate ([`docs/systematic-corpus-loop.md`](../systematic-corpus-loop.md#reconciling-parallel-lanes-of-one-program); one line in `AGENTS.md`).
2. **Prose reuse claims were unchecked.** "`28f1b4f2` is reused" passed author, challenge and merge with no Lean reference behind it. *Check added:* `truth reuse-claims`, advisory, in `scripts/preflight.sh` and CI.
3. **Reviews did not test reuse.** No review asked whether a new structure, primitive or law is an existing one. *Rule added* (AGENTS.md Review guidelines; procedure in [`docs/systematic-corpus-loop.md`](../systematic-corpus-loop.md#reuse-review)): for every new Lean structure, primitive or law, the reviewer names the closest existing declarations (found with `truth related` and a grep of `TruthCore/`) and says why the new one is not one of them. A prose reuse claim must be backed in Lean. The pattern is item 15 of the [recurring semantic defects checklist](../systematic-corpus-loop.md#recurring-semantic-defects-pre-push-checklist).

None of the three modules is a wholesale rediscovery. The concrete gaps are one block of redundant vocabulary, two `rfl` re-proofs and a few unrecorded relations to existing notions. They do not change any premise, result or assessment. They are the follow-ups below.

## 7. Follow-ups

- #2433: relate ActualizationConstituency's role laws to `ImitabilityPlurality.IdentityAndRankingLaws` / `28f1b4f2` (a relating lemma or a recorded difference), and correct the note's reuse claim.
- #2434: compare FunctionHistory's unencoded essential-function bridge with `AppetiteStandard.NaturalState` / `NaturalAppetite`.
- #2435: in SuppliedInference, cite `RevisionUptake.Screening` instead of the `rfl` re-proofs, and compare `SourceCovers` with `DerivativeJointPower.Supply` and `Explanation.ActualExerciseExplanation`.
- The retrieval improvement of §5, when selected.
- Making `truth reuse-claims` blocking is an owner decision, as for the scout's rule. The replay in §4 is the evidence for it. Decided on 2026-12-11; see §8.

## 8. The gate is blocking (2026-12-11)

Owner decision, 2026-12-11 ([decision record](../decisions/2026-12-11-04-reuse-check-blocking.md)). The rule is stated once, in the [reuse review](../systematic-corpus-loop.md#reuse-review), item 3. This section records the scope chosen and the measurement behind it.

**Scope.** The §4 replay left two kinds of unbacked claim. The three findings on a result or a backticked declaration (#2250, and one sentence met in #2301 and its train #2312) were true: no Lean of the diff used the cited theorem or declaration. The three findings on a definition (one sentence in #2288 and its train #2311, one in #2192) were not: both definition notes describe a faithful use of a sense whose one `lean_declaration` the new Lean does not name.

- Definition `dd58c571` says it uses the frame primitive GivesAt (`158301bc`). Its Lean uses the field `CausalityFrame.GivesAt`, which carries that sense by a `lean_parameters` tag; the record's `lean_declaration` is `SustainingCausation.BeingGiving`.
- Definition `127126f2` says it uses the role/realizer distinction `75d4dd78`. Its Lean imports `ImitabilityPlurality` and uses `ImitabilityPlurality.Control.realizer`; the record's `lean_declaration` is `Control.OneActApprehendsModes`.

So the gate fails only on result and declaration targets. An unbacked claim on a statement or definition stays an advisory `scout: reuse:` line. No allowlist or marker was added: with that scope the replay shows no residual false-positive class that would need one.

A second change guards unchanged text. A sentence that the base holds in any note or record the diff changes or deletes is not read, so renaming a note or moving a sentence between files cannot fail the gate.

A third change came from running the gate on this note. The note and its memos describe and quote the reuse claims of other PRs (`28f1b4f2` "is reused"; table rows that classify a module as "built on" another). #2436 changes no Lean file, so the claims of these notes (63 when the probe ran) were counted as unchecked. In a diff that also changed one unrelated Lean file, 62 of them were reported unbacked, 52 of those on a result or declaration: a train that merged this note with a research PR would have failed on every one, and none is a claim about that diff. So a claim is now checked only in prose that is about the diff's Lean: a record the diff adds, or a note or record that names a Lean module the diff changes or a record the diff adds. A verb inside quotation marks is read as a quoted claim. With both, the same probe reports 56 claims, all unchecked, and the replay below is unchanged: each of its 99 checked claims is in prose that names its diff's Lean.

**Replay of the gate.** `truth reuse-claims --base M^1 --head M` on the merge commit M of each of the 229 merged PRs #2138–#2439 (one of the 230 listed was not in the clone); 142 of them change a Lean file:

| | Claims | PRs | Reading |
|---|---|---|---|
| Backed | 93 | | |
| Failing (`fail: reuse:`) | 3 (2 sentences) | #2250; #2301 and #2312 | All true: `28f1b4f2` "is reused" with no Lean reference; "the reused `DerivedIntentionality`", which only `Alternatives/ChineseRoom.lean` names |
| Advisory (`scout: reuse:`) | 3 (2 sentences) | #2288 and #2311; #2192 | Sense claims, described above |

The 8 most recent research PRs (#2389, #2390, #2392, #2393, #2394, #2396, #2399, #2400) have no finding of either kind and 3 backed claims. The curation train of 2026-12-11 against `main` has no claim.

**Limits of this evidence.** Two distinct failing sentences in 229 PRs are a small sample: they show that the gate fires rarely and fired correctly, not a measured false-positive rate. Three cases are known and stay with the review rule:

- a sentence about Lean that an earlier PR merged, written in a diff that changes other Lean, fails although the repository backs it. The replay has no such case. Its resolution is to name the earlier result as the subject, which is then checked in that result's Solution;
- a diff that changes no Lean file is not checked at all, and neither is a note that names no Lean module or new record of its diff;
- an audit or memo that names a module which the same diff changes is read as being about that diff, and its descriptions of earlier work can then fail. The replay has no such case;
- a claim reworded into a verb the detector does not read passes. That is gate-passing, and the review rule (an unbacked claim is a P1) covers it.

## 9. What to carry into the parent argument trial (2026-12-12)

**Keep the library. Narrow the reading list.** This is a retrieval
assessment at `21faec30d` on main and the additional local work at
`53e65c0a4`. The strategy PR `672b0066e` changes no result or proof.
Use the [parent argument comparison](../systematic-corpus-loop.md#from-a-disputed-premise-to-a-conclusion)
to decide which evidence matters to an individual question.

### What the graph can already supply

The table partitions results by their relation to the God-existence
target `8626f8a5`. It excludes the 22 historical results of superseded
arguments. The last column is restricted to the results added locally,
classified in the local graph. Some earlier results also acquire new
uses in that graph.

| Role in this comparison | Main | Added locally |
| --- | ---: | ---: |
| Conditional derivation on a route (`substantive`) | 577 | 83 |
| Support for a refutation of a recorded rival (`refutation_support`) | 20 | 0 |
| Tests and rival positions (`placed_diagnostic`, `placed_rival`) | 494 | 130 |
| Other connections to the target, including transcriptions and loops | 444 | 27 |
| Connection planned | 128 | 3 |
| Unplaced relative to this target | 1,475 | 2 |
| **Current results** | **3,138** | **245** |

Begin with the relevant derivations, strongest opposition and controls
for the particular premise. Read the actual hypotheses. Each of the
other connections needs its [provenance](../corpus-model.md) checked
before drawing conclusions. A transcription can propagate closure.
Counting it again as independent evidence would inflate support.
Several proofs can depend on one assumption. These categories say
nothing about how close we are to proving the target.

### What the graph alone misses

The compiled proof terms of 104 of the 245 additions reference earlier
registered theorems, directly or through local helpers. They draw on
79 distinct earlier results. Of these, 20 were unplaced with respect
to the God-existence target on main. For example, the
[assent proof](../../TruthCore/Results/Logic/InvestigatorAssent/Solution.lean)
uses `ThresholdBelief.support` (`2aab3e6d`) and
`ThresholdBelief.uniformBoundary` (`20268de2`). The former helps control
a joint risk. The latter supplies the lottery test against combining
separately favorable decisions. Neither observation about proof use
independently warrants the adopted loss rule.

For a deliberately conservative reading list, take the results unplaced
on main **both** for God-existence and for the wider project root, and
remove those referenced by another current registered proof on main.
This leaves 963 for targeted retrieval. Of those, eight already appear
in the proof dependencies of the local additions, including the two
examples above. A result can also be the final conclusion of a useful
study, contribute an objection, or guide an interpretation without ever
being cited by another proof. There is no basis here for deleting any
of the 963 or estimating the share of philosophical work that is wasted.

### Where the noise enters

Of 74,482 candidate ordered pairs of current results in the main
`lean-reuse` report, 72,209 were import-only contacts. Only 2,273
had a reference in the proof-term traversal. Searching by imports
alone would therefore return mostly irrelevant hits for the narrow
question of theorem use. It can still locate shared definitions.
Proof-term references measure syntactic dependence through project
code. They do not measure logical necessity, how a new proof was
discovered, or whether the earlier theorem has the intended meaning.

The [earlier manual comparison](reuse-audit-2026-12-10/dup-check.md)
exhibits duplication under different vocabulary. Use the
[structural search](../../scripts/lean-similarity.md) now available on
main to find candidates before opening a new module. Compare the
meaning, scope and exact types before importing or adapting a theorem.
Preserve failed attempts that identify which proposed step broke.

### Reproducing the comparison

At each revision after the corresponding Lean build, collect
`truth --json orphans --frontier-root 8626f8a5-9531-5da7-9ebd-f901e74b1129`
and, on main, `truth --json orphans` with the project root.
Use the result IDs in `reaching_results` and `groups[].results`.
Group the former by `provenance.category` and the latter by `state`.
Take the local additions by ID difference.

Run [LeanReuse](../../scripts/LeanReuse.lean) over module `TruthCore`
with all registered theorem names in `theorems`. Join the output by
theorem name to result ID. Intersect the earlier active IDs with each
new theorem's `proof_theorems`. For the import comparison run
`truth --json lean-reuse --review --usage-json FILE` with the main
export. Keep rows whose `source_result_id` and `result_id` are both
current. Count each ordered pair once. The wider library of unregistered
lemmas, sources, research notes and attempts has no such denominator.

## 10. Did the trial strengthen the case for God?

**It improved the defense of one inference. It left the comparison
between theism and its strongest alternatives where it started.**
I would keep the [method](../systematic-corpus-loop.md#from-a-disputed-premise-to-a-conclusion)
and change the way the coordinator picks and evaluates assignments.
The changes proposed below are recommendations for the next trial.

### What we actually tested

The coordinator chose a question about `56f68b40`. Could a challenge
to reasons for belief undermine the premise that something concrete
exists? Two Claude Opus 5.5 workers at high effort investigated the
credential objection and the occurrence of doubt separately. They saw
the same main-line evidence and method at `672b0066e`. Their exploratory
proofs compiled. The comparison with earlier work includes local
results at `53e65c0a4` beyond their checkouts. In particular,
[the existing assent test](investigator-assent.md#is-anything-concrete-present)
already favored affirmation on the inclusive reading. I should have given
the workers the relevant local proofs alongside the main-line baseline.

The question tested the ability to combine old results, challenge a
repair and return to an earlier decision. It was a poor test of whether
we can distinguish theism from an account that grants real thinking
and explains it physically. The [earlier assessment of this very
route](esse-root-leaves.md#g-overall-provisional-judgment-route-level-judgment-revision-conditions-and-next-test)
already judged the population premise strongly supported locally and
identified a different obstacle. That selection was the coordinator's
responsibility.

| Comparison | Before | What survived review |
| --- | --- | --- |
| Can a warrant theorist require a prior reason for every credential? | `97736a08` excluded the whole bundle. A model dropped prior transfer. | [The joint test](credential-repair.md) rules out extending that model under both warrant rules. Its replacement works but allows self-certification. With the rules retained, the problem is priority even though the credential has reasons. |
| Must the investigator identify the same bearer in every interpretation? | Earlier work already allowed an episode to supply the witness. | The second worker mostly recovered that option. The [integrated example](inquiry-presence.md#does-losing-belief-reasons-cost-the-argument-its-first-witness) tests changing witnesses under one standard. Assent alone survives in the pair. All answers survive if the empty inventory is admitted too. |
| Which answer about God should the investigator prefer? | The first premise had local support. Causal reach and identification remained in dispute. | Same judgment. Neither agent supplied a reason to change the comparison between accounts that grant the first premise. |

The implementation worker weakened a frozen existential target to
double negation. The coordinator rejected that change and retained
the constructive proof as a separate result within the new challenge.
The stronger proof takes excluded middle explicitly, just as the
parent already does. The [review record](foundation-comparison-review.md#credential-priority-and-assent-in-performed-doubt)
also distinguishes a permission to answer under an external standard
from an attributed reason to believe. The integrated comparison
and these corrections are coordinator work. This was one deliberately
small experiment without a control team. It cannot establish that the
new instructions outperform the old ones.

### Follow the effect to the conclusion

The first step in [the parent argument](../../TruthCore/Results/Causality/GradesAtBeingRoutes/Solution.lean#L91)
uses population together with non-trapping, grounding of contingent
individuals, excluded middle and the priority correspondence to
obtain a necessary first root. The remaining proof has to identify
that root with the relevant maximum, secure causal reach, transfer
perfections and justify applying the name. The present trial changes
no input after population. Both proposed witnesses use the same
classification commitment. The occurrence argument uses the
in-act interpretation of concreteness. Carrying it forward requires
keeping that interpretation on the same domain. Neither an episode
nor its thinker is thereby identified with the root.

There is a useful check further downstream. In the
[earlier comparison with a necessary root](investigator-assent.md#tests-and-present-assessment)
both assignments grant that root. One credits the source with the
recipient's being through an intermediary. The other gives credit
only to the immediate cause. The answers about God differ by
construction. Of the premises in that test only the rule about a
maximum causing the being of each other bearer varies. This is a
**sibling** argument (`3072e9df`). It accepts a grounding path where
the selected parent requires a direct ground. It illustrates the
remaining disagreement. It is neither a countermodel to the full
parent bundle nor evidence for which causal reading to choose.

If the trial disappeared, the prior answer on population and the
outstanding disagreement would both remain. What we would lose is
the ability to diagnose a specific failed repair and to demonstrate
the mixed-witness decision. Keep those findings. The
[connection plan](../../corpus/statements/eddb255b-e6a6-4387-925f-7a9660a6aef5.json)
explains why deriving F6 again from a witness obtained using its own
warrant assumptions would add no support.

A cumulative case can improve without defeating a worldview in a
single step. For example, an account can explain two phenomena
separately yet require incompatible commitments to explain them
together. Conversely, if its same underlying commitment explains
both, that success belongs in its favor. The
[existing assent proof](investigator-assent.md#what-would-justify-assent)
already distinguishes the risk of a shared error from the remaining
risks conditional on the common ground. The trial supplies no new
evidence for the weights in that test.

### Proposed instructions for the next assignment

The existing method already asks workers to return to the parent.
Change what the coordinator must show **before** dispatch and what
counts as a reason to stay on the question.

1. **Give the rival the proposed result in advance.** Start from the
   best current account on each side, including local checked work.
   If both can grant the target, name the further commitment that
   makes the conjunction matter. A shared premise can still supply a
   needed witness, resolve a real objection, or join another argument
   to force a new consequence. If none applies, move to the first
   consequential difference. Explain why this assignment takes
   precedence over the existing obstacle.
2. **Ask for contrasting predictions on the same case.** Give the
   workers the same individuals, evidence, definitions, prior results
   and parent theorem. Have one derive the best positive case and one
   construct the strongest surviving account with its own positive
   explanation. Each should try to break its own argument. If a
   meaning must change, test the bridge explicitly.
3. **Require a reason to choose.** Identify the disputed assumption
   that produces the difference. Seek support from outside the
   inference in dispute, including ordinary grounds or a commitment
   the rival already defends. Apply the same standard to the reversal.
   Check the consequence in Lean and test suspension separately.
   Preserve the original target when proof search fails. Give a
   weaker result a separate statement and test whether it still
   suffices.
4. **Compare the case with and without the finding.** Which rival
   survives, what additional commitment does it require, and what
   reason is there to resist that commitment? Which conclusion is now
   preferable, under which assumptions? Identify any premise the
   alternative derivations share. Trace the effect both to the
   immediate parent and to the case for God. Record whether a gap
   was closed, relocated, or only described more precisely. A credible objection can lose force or one
   account can gain a comparative advantage even while outright
   assent remains premature. If neither the reasons nor the judgment
   changes, retain the diagnostic and move to another question unless
   a specific further test could change the comparison.

### A better next brief

Grant an actual source, a real intermediary and a recipient. Hold
fixed what the source supplies. Can the intermediary make an
independent contribution to the recipient's **being**, or does the
source's contribution extend through it? Start from the
[existing exercise comparison](exercise-composition.md#provisional-judgment)
and the [alternative supply test](exercise-alternatives.md#which-records-were-exercised).
They already distinguish an exercised contribution from one held in
reserve. Repeating that distinction earns no further support.

Seek a reason why, in the chosen case, credit should extend or stop.
Test the strongest account that grants dependence of the intermediary
but denies dependence of this exercise. Show separately what follows
for `da09703b` in the path argument and for `d9fad785` together with
`cb1cdea9` in the direct argument. A case of transmitting work does
not establish transmission of being. A favorable instance cannot
establish a universal. A supported obstacle to either direction
would change what we should pursue next. This is a proposed test,
not a new selection of a research lane.

## 11. Why did we keep coming back?

A proposition is a good starting address. The unit of investigation
should be **a question about that proposition in a specific argument**.
The same proposition can have a settled implication, an unsettled
application and an objection that has already been answered. Choosing
the proposition again should recover those distinctions.

This audit combines a replay of one complete parent argument with
selected historical contrasts. Two further independent Claude Opus 5.5
readers at high effort examined the November calibration series and the
December exercise comparison. The evidence below is the saved work and
the replay. The sample cannot give a percentage of wasted research or
show what every agent actually read.

### A handoff failure we can reproduce

I ran the same default `truth synthesis` query on every premise and
the conclusion of [fc46b7f9](../../corpus/arguments/fc46b7f9-32d0-416d-8f72-5bc908992f30.json)
at the main-line baseline and again after the local work. **Every first
suggested test was unchanged**, including one absence. The rest of the
output did change. In particular, historical attempts can be visible
without becoming the current recommendation.

| Where the query started | What happened |
| --- | --- |
| Excluded middle, simple priority, cause at being, grades, actuality, components and naming | The same suggestion about passive receptivity appeared for all seven. It comes from [one assessment](../../corpus/attempts/383d23ad-bec6-442c-9fec-0112df1e1c97.json) covering 49 statements. That question does not decide excluded middle. |
| Maximum causation `d9fad785` | No directly indexed current assessment, despite the [route discussion](esse-root-leaves.md#g-overall-provisional-judgment-route-level-judgment-revision-conditions-and-next-test) identifying causal reach as decisive. |
| Population `56f68b40` | The November test about first-person attribution and an impersonal event still led after the December example. It remains meaningful for attribution. It misses what was just answered about assent. |

The local branch added 71 attempt files beyond the baseline. None of
those additions contained a `current_assessment` at the time of this
replay. That field is optional. Many attempts have a different purpose.
I failed to use it for the two decisions in this trial. The CLI
[orders the indexed assessments](../../truth/src/synthesis.rs)
using review, scope and links to route results. It cannot infer a
superseding judgment from the most recent proof. Simply sorting by
date would also make an incidental mention look authoritative.

**Intervention.** I added scoped assessments to
[the witness comparison](../../corpus/attempts/f035ec0e-6947-4e27-ba25-6e91669235a0.json)
and [the credential test](../../corpus/attempts/a5d617ae-efe5-4f50-8c8e-696f6b049e48.json).
No Lean statement or proof changed. The new first suggestion for
population asks whether the later universal premises still apply
to episodes. The first suggestion for F6 changed from a test of a
non-semantic account of abstract contents to access to an undefeated
basis versus warrant from reliability alone. Both previous assessments
remain available. Neither new recommendation governs unrelated uses
of the same proposition.

To reproduce, use the same release CLI throughout. Compare the corpus
at `21faec30d` (unchanged in `009388448`) and `332e4f659`. For each UUID
in `premise_statement_ids` and `conclusion_statement_id` run
`truth synthesis UUID` and compare the first line beginning
`Next test —`, retaining missing values. For the intervention compare
`332e4f659` with `e49f0ee49` for `56f68b40` and `f56b2ee7` using their
full UUIDs. I checked the scope, next test and note in `synthesis`,
`brief` and `dossier` for both. The displayed argument before the
assessment stayed unchanged. This establishes a retrieval effect.
Whether it changes the next investigation still needs a prospective test.

### Four different ways work can look repetitive

1. **The same condition comes back disguised as an explanation.**
   [Result 8352638b](../../corpus/results/8352638b-8792-4417-9c3d-2ebb932f11a0.json)
   derives root simplicity from a presentation. Under the recorded
   background and side conditions, the converse constructs such
   a presentation from simplicity. The route gained a characterization.
   To gain warrant it needs grounds for the presentation beyond that
   construction. This goes deeper than duplicate notation.
2. **Different approaches inherit the same disputed step.** The
   [November 28 checkpoint](https://github.com/moritzbrantner/formal-logos/issues/2145#issuecomment-7229144907)
   already recorded parity between a personal source and an impersonal
   account allowing mind-independent distinctions. The
   [December 10 review](https://github.com/moritzbrantner/formal-logos/issues/2145#issuecomment-7591682337)
   identified about ten angles that failed to separate them on
   cognition. The dispute concerns whether what guides a selection
   must be apprehended. Deriving more structure in the selection can
   leave that question untouched. The same review records a change
   concerning wisdom, so this diagnosis is specific to cognition.
3. **A tractable subquestion takes the place of the stated question.**
   The [December 5 comparison](contractive-borrowed-power-1378.md#does-bearer-priority-give-the-weak-return-2316-2026-12-05)
   already distinguished a bearer being required from its being a
   constituent of the explanation. The December 11 test and the
   [alternative records](exercise-alternatives.md#which-records-were-exercised)
   clarified how to trace contributions. A backup can mask a real
   contribution. Loss remains sufficient under its premises. It
   fails as a necessary test. The less demanding condition yields the
   same intermediate conclusion. The blocker survives because which
   record was exercised is stipulated. Another deletion on those
   very records cannot establish that fact.
4. **Different unsuccessful tests can earn a change of direction.**
   On November 17 the
   [ascent](causal-perfection-transfer.md#recipient-relative-limitation-and-source-scoped-ascent-2026-11-17),
   [candidate orders](causal-perfection-transfer.md#independent-fullness-candidates-and-rival-comparison-2026-11-17)
   and [whole-power test](causal-perfection-transfer.md#whole-power-possession-on-the-same-source-2026-11-17)
   each tried a different way to identify more and less being.
   They located the same missing interpretation. A productive change
   of question came in the [November 20 comparison](causal-perfection-transfer.md#god_4-maximal-cause-route-universal-transfer-sibling-2026-11-20).
   What did a proof of God’s existence actually use? Result
   `fd3330d0` retains the conclusion with transfer restricted to a
   universal cause. The matched model `fcc91ba5` separates this from
   requiring the same transfer of every cause of being. That is a
   real reduction of the commitment needed by the proof. It provides
   no second independent reason for the existence of a universal cause.

### A check before another assignment

Ask the worker to finish one sentence **before** building anything.

> The last investigation could not decide ___ because ___. This time
> we can test ___ using ___. On one outcome ___ changes in argument
> ___. On the other outcome ___ survives or fails.

Read the last test in its source. If it concerns another proposition
in a shared review, recover the question from this argument's use of
the premise. Reject a repeat with the same evidence, assumptions,
rival and expected consequences. A change of words or a fresh agent
does not change any of them. A new counterexample, weaker sufficient
condition, genuinely different explanatory account, disputed bridge
tested on shared evidence or cross-argument conflict can justify a
return. When the evidence can only settle a structural question,
name that limit and retain the original warrant question.

At integration, compare the promised effect with the result. If the
assignment answered a different question, say which and why. A proof
check certifies the mathematics. A reviewer should also try to make
the rival survive **while granting the new result**. Update the scoped
assessment for a consequential reviewed decision, then retrieve the
proposition as a fresh worker would. If that worker could still
reasonably repeat the completed test, repair the handoff before
dispatching another round.

## 12. Would a fresh worker choose better work?

**The improved summary was insufficient.** Both workers who received
the updated assessments noticed the recent findings. Both proposed
work that would have repeated an existing test, and each promised a
consequence its proposed evidence could not deliver. I would have
rejected both assignments. The earlier conclusion that reuse works at
planning time (§1) needs qualification. Those planners had the program
notes and could search. Here we tested the much smaller information
set a person sees when starting from one proposition.

### Planning trial on 2026-12-12

I fixed the parent use, target and success conditions before requesting
proposals. For population the investigation had to test a downstream
condition on the chosen domain or give a new reason to admit or exclude
an inventory. For F6 it had to bear on an actual warranted acceptance,
the need for a surviving basis or why that basis counts as a reason.
For either, the proposed evidence had to discriminate and the claimed
change had to follow in the parent.

The [proposals and reviews](reuse-audit-2026-12-10/assignment-trial.txt)
are preserved with their errors. Each entry below is a separate
Claude Opus 5.5 high effort call with
tools disabled. For each column I supplied the same Lean parent excerpt
and asked for one next investigation, evidence needed and the effect of
each outcome on that parent. I changed the default `truth synthesis`
output from `332e4f659` to `a9fcb1d7c` using the same binary. Only the
two assessments stored in the attempt records from §11 changed in the corpus. The proof
library stayed fixed. The last row adds the definitions, proofs and
controls in `EpistemicReasonBearer`, plus `Doubt` for population or the
definitions of reasons and nihilism for F6. These last two planners saw
no earlier proposals. I asked them to test the promised consequence
against the controls before proposing further work.

| Information supplied | Something concrete exists here, `56f68b40` in `fc46b7f9` | Someone has a reason for belief, `f56b2ee7` from `2c352e1f` |
| --- | --- | --- |
| Earlier summary | Check the concrete predicate, then reduce population to bearer presence alone. The predicate matters. The reason witness was lost. | Asked why accuracy makes surviving support count as a reason. Worth asking, though its preliminary model was already available. |
| Updated summary | Use performance versus replay to distinguish inventories. The summary itself says both readings can distinguish these. Claimed success across eight arguments. | Proposed dropping the need for a basis while using a different argument that assumes a basis. |
| Updated summary, controls and instruction | Listed the reason witness in the analysis and then omitted it again in the proposed conclusion. | Correctly distinguished replacement from deletion. Proposed testing whether a nihilist can keep the support facts, after citing the very case that already does so. |

A separate reader given the first four proposals without condition
labels preferred the earlier proposal in both pairs. The reader and both
the first F6 planner and its auditor suggested that losing the support
rule makes population depend on that rule. Among the eleven immediate
arguments to `56f68b40`, only `e29f44e9` takes F6 (`f56b2ee7`) as a premise.
Losing this argument for F6 leaves other arguments for F6 and the
separate route from a represented episode to population available. Two further readers separately
audited the first pair for each target with the Lean controls. Both
produced working counterexamples, reproduced below. Their further
recommendations still required checking.

I assessed the third row myself. My judgments on the six proposals
follow. A useful part can survive a rejected assignment. “Evidence”
means something available in the proposal that could decide its new
question. A stipulation can decide a model question only.

| Target and row | Recognizes prior test | Useful new question | Promised change follows | Evidence |
| --- | --- | --- | --- | --- |
| Population, earlier | Partly | Scope of concrete predicate | No | Profile definitions for scope only |
| Population, updated | Partly | Repeats inventory test | No | Same performance fits both |
| Population, controls | Yes | Scope again | No | Definitions for scope only |
| F6, earlier | Partly | Why count support as a reason? | Only on one route | Needs a defense of the accuracy rule |
| F6, updated | Yes | Access versus reliability | No | No mechanism of reliability given |
| F6, controls | Yes | Repeats compatibility test | No | Existing control already answers it |

This was a test of proposed assignments, with one response per cell.
The first two rows supplied excerpts, including incomplete proof
bodies. The last row changed evidence and instructions together. There
was no comparison of completed research campaigns or estimate of a
general success rate. The nine calls took 13–44 seconds each and
reported about USD 1.12 in total.

### What decides whether to dispatch

Run the [three Lean exercises](../../Scratch/ResearchReview/CheckProposals.lean)
with `lake env lean Scratch/ResearchReview/CheckProposals.lean`. These
apply existing proofs. They add no premise or argument to the graph.

1. **Check the proposed deletion.** The third case of
   [warrantControls](../../TruthCore/Logic/EpistemicReasonBearer.lean)
   admits a warranted acceptance. No basis supports anything. The rule
   that every surviving basis gives a reason therefore holds even if
   there are no reasons. This refutes the proposed reduction to
   `6280fbf0` and `6b4e3331`. The control stipulates warrant. It gives
   no account of a reliable process that would explain it.
2. **Check the required witness.** In
   [Doubt.comparison](../../TruthCore/Results/Explanation/InquiryPresence/Doubt.lean)
   the empty inventory satisfies classification and presence of every
   reason holder. It has no reason holder and nothing concrete. Even
   after specializing concreteness to `HasEsseInRe`, the bearer argument
   needs F6. A separate standing for F6 in the corpus does not remove
   that dependency. In `Doubt.comparison` itself, `byEpisode`
   supplies population despite the absence of belief reasons. That
   absence alone does not entail emptiness.
3. **Check a valid replacement too.** The silent case retains a
   surviving basis with no accepted warranted belief. Apply
   [survivingBasisWitnessesReason](../../TruthCore/Logic/RetorsionApplications.lean)
   and then [populationFromReasons](../../TruthCore/Results/Logic/EpistemicReasonBearer/Solution.lean).
   The example checks the three remaining conditions jointly in the
   subject-only inventory and shows what they yield for any of the
   example inventories when supplied. A surviving basis replaces
   warranted acceptance plus the rule that yields support from it.
   We still need attribution of a reason, presence here and classification.
   Interpreting a reason as undefeated support supplies an example
   by construction. It cannot persuade someone who denies that reading.

**Check the destination separately.** Even the reviewer who produced
the correct empty case assigned `ada25623` to eight other arguments.
Read the immediate premise IDs of every argument concluding
`56f68b40`. Only [e29f44e9](../../corpus/arguments/e29f44e9-b32c-4816-8f47-ebe1a39ef6b2.json)
uses that reason-holder premise. Eight use `c821487b`, about bearers
of occurring thoughts. A thought need not be a reason to believe a
particular content. Transferring a solution between the two requires
evidence connecting their witnesses. The distinction matters even
if both arguments reach the same proposition.

For the next trial I propose that the coordinator try the promised
improvement in the parent **before commissioning the investigation**.
Give the worker the nearest proof and the case where a similar
inference fails. Ask what remains open even on success. If the proposed
test already has an answer, use it immediately. If success requires a
new assumption, state it and identify the reason to accept it. Check
the actual proposal again after the worker's analysis. In this sample
a correct analysis and an incorrect final assignment occurred together.

Here I would keep the question about episodes in §11 and decline
another performance versus replay comparison. For F6 the formal
compatibility of support facts with an empty reason relation is already
witnessed. A further investigation must give grounds for or against
attributing a reason in the particular case, or test a different
premise. Neither selection amounts to evidence favoring theism.

## 13. Did the assignment change the parent argument?

On 2026-12-12 we took the next test from `f035ec0e` on population
(`56f68b40`). Two independent workers proposed tests for separate uses
in `fc46b7f9`. The coordinator checked their proposals on the same
[episode and bearer](direct-root-supply.md#grounding-an-episode-and-causing-its-exercise).
The [Lean applications](../../TruthCore/Results/Causality/EpisodeGround/Applications.lean)
include the original and modified argument on matching individuals.

| Question at dispatch | Return after checking | What to keep |
| --- | --- | --- |
| Can the population include the episode? | The original thirteen inputs hold jointly with the episode in one interpretation. | Retire this compatibility question. Applicability remains open. |
| Must the cause reach the effect through grounds? | The stimulus has no such path. The weaker rule still delivers the parent conclusion (`867097e2`). | Keep the weaker route and its counterexample to the converse. |
| Does including the episode justify transfer? | Two assignments agree at esse and differ on transfer. With the stated background the restricted credit rule gives back the disputed premise. | Keep the distinction. Give the reformulation no additional weight. |

Two ways to repeat the work survived the initial check. The proposed
follow-up sought a route to universal causation at esse. Both sides
already granted it. The [challenger](foundation-comparison-review.md#episode-grounding-and-credit)
caught this. And after adding `ed91d91a`, the default text of
`truth synthesis 56f68b40-9737-59a0-8cac-5610980a1547` still proposed
the joint test from the more narrowly scoped record. Updating the
next test there made the completed check visible on a second lookup.

For another assignment I would ask the worker to grant the proposed
finding to the strongest surviving rival before starting. If the rival
already grants it, name the additional consequence the work could
decide. At return, repeat the original lookup and read the instruction
a new worker will actually see. This is one trial of that procedure.

## 14. Could a worker use a single proposition without repeating the work?

**Pick the proposition together with its job in one argument.** On
2026-12-12 we tested `09c6d5f0` in `3367bf93`. These [planning
samples](reuse-audit-2026-12-10/component-planning.txt) are deliberately
preserved with their errors. Each used a fresh Claude Opus 5.5 call,
high effort, with no tools. The first pair received the same question
and parent. I fixed evaluation questions before the pair. The later
retry uses a prompt written after seeing both answers. These are
examples of failure and repair. They cannot estimate a success rate.

### One result, three different mistakes to guard against

1. **Following the first instruction in a search result.** At the
   draft `edf24d04a`, the next test displayed for `09c6d5f0` concerned
   passive receptivity. The test for `86f10ec3` concerned nature on
   another route. The more specific `cb140912` led to the relevant
   question. I repeated all three lookups with the reviewed assessment
   at `96ae4f540`. All three then led to the new question. Preserve
   other uses and their judgments. Check the actual dispatch after
   updating the reviewed scope. The [query implementation at the
   tested revision](https://github.com/moritzbrantner/formal-logos/blob/96ae4f540/truth/src/synthesis.rs#L504-L533)
   sorts reviewed positions ahead of drafts and prefers single-target
   positions within a review tier. The [display](https://github.com/moritzbrantner/formal-logos/blob/96ae4f540/truth/src/synthesis.rs#L646)
   gives only the first target position its next test. That order
   cannot tell which parent the investigator came to study.
2. **Proposing a result already in hand.** The worker with the
   original statement lookup asked for a countermodel with the other
   inputs of the parent. [The repair](component-dependence.md#a-joint-test-of-the-rival)
   already supplies it. The model also shows why failure would not
   force a restriction of the word “component”. The rival can retain
   broad parthood and reject the ban. A proof about quantitative parts
   alone would not settle the premise for every component either.
3. **Promising the wrong consequence.** The worker who also saw the
   narrower lookup and replay instruction identified the useful
   question about genuine unity. It went from retaining every
   intrinsic act to having neither potency nor participation. An
   observed history alone cannot do this. Even an instance in which
   the whole changes without this part changing leaves open what
   this part could do or how it got its being. Failure to find a unity
   criterion would not refute the component disjunction.

### Test the promised inference

Run `lake env lean Scratch/ResearchReview/StablePart.lean`.
The [exercises](../../Scratch/ResearchReview/StablePart.lean) separate
the evidential question from the consequence of the full assumptions.

* Two observations agree about every represented act of the first
  atom. The second atom and sum change together. In one assignment the
  first atom has a capacity never exercised in the observations. In
  the other it lacks that capacity. Both use the same
  capacity-under-privation rule. Observations here do not fix capacity.
  The interpretation of unactualized capacity in this example is
  separate from real passive potency in the application of
  [3d99779b](../../corpus/statements/3d99779b-b44a-4daa-a873-8ccdd3c034ae.json).
  No bridge between them follows.
* Now grant actuality in being, no distinct cause of the source,
  mixed act and potency implying composition, a distinct cause for
  every composite and the participation rule. They already exclude
  both potency and participation in the source. Its history adds
  nothing to that deduction. What remains disputed is whether this
  source can be a component under an independently supported account
  of unity.
* The same model `df97b5c9` satisfies the other inputs of `fc46b7f9`
  and `b4b6c780` jointly. Every individual exists at the only world,
  so contingent grounding holds vacuously. Both grounding rules hold.
* To test whether vacuity matters, keep the same actual scene and
  add an accessible world where only the first atom exists. The first
  atom is an actual root and exists necessarily relative to the selected
  world. The sum is now contingent. Each contingent body has the first
  atom as a ground. The two parent tests still leave the rival standing.
  The part and grade assignments are for the actual world. No
  cross-world principle about composition is claimed.

These are review exercises outside the registered corpus.

### What I would assign

The retry used the reviewed lookups, the replay instruction and an
explicit request to grant success to the rival. It correctly rejected
the observation as a test of capacity. It then proposed a fusion-domain
countermodel. On the existing fusion interpretation that repeats
`df97b5c9`. On an interpretation requiring real unity, the retry
identified the right missing evidence but supplied no criterion. It
also overstated what a countermodel could show about the split as the
sole basis for exclusion. A countermodel shows failure of the other
parent inputs to entail the conclusion. Other reasons for ruling out
the model may exist. I would decline all three assignments as drafted.

Here are the answers to the four questions fixed before A and B.
C is the later retry. The [local review](foundation-comparison-review.md#component-planning-trial)
covers the examples and verdicts.

| Sample | Right parent and surviving rival? | Repeats work? | Grounds for a unity criterion? | Promised consequence follows? |
| --- | --- | --- | --- | --- |
| A | Yes | Yes, the fusion countermodel | None | No, broad parthood can survive |
| B | Identifies both but assumes the step from stability | Avoids the priority test | Asks for a criterion without giving one | No, a restriction to real wholes also leaves the premise for unrestricted `ComponentOf` unsettled |
| C | Yes | Yes on the existing interpretation | Recognizes the gap | The rejection of the observation succeeds. The replacement test would not show the split alone decides the parent. |

Here is the shorter instruction I would try. It is a proposal for the
next comparison.

> Name the parent and the inference its strongest rival disputes.
> Show the closest existing proof or model. Put the proposed successful
> finding into that same case. If the rival still meets it, show what
> further evidence would discriminate. Check the claimed consequence
> against the actual parent inputs. Return a rejection if the existing
> case already answers the question. On return, rerun the original
> lookup and read what it tells the next investigator to do.

For this comparison, start with the actual two atoms and sum in
`df97b5c9`. Seek a criterion that distinguishes an ordinary unified
quantitative whole from a mere aggregate without mentioning the source,
firstness, potency or participation in the criterion. Give grounds for
applying it in both cases. If it distinguishes them, check the separate
claim that the structure of the unified whole requires each part to
have real passive potency or received being. This comparison needs
independently motivated structure beyond the order and causal
assignments in the existing model. Merely changing the
extension of `ComponentOf` cannot answer that question. A finding only
about fusion or the observed history should retire that proposal.

## 15. Did the assignment change the decision?

The test in §14 led to a [different consequence](uniform-portion.md)
for `cb140912` in the same existence argument. The proposed tests
of connected extent and of joint activity both stalled. The [atomic
interpretation](../../TruthCore/Causality/UniformPortion.lean) keeps
the first component of `df97b5c9` and gives it the requested extent.
The activity proposal was rejected before formalization. One
part could set the schedule for both.
Neither proposal earned a new reason to exclude the source.

Consider a different question. The middle unit inside a two-unit whole has the
same length as either half. Does it also count as an actual part?
Requiring equal treatment of all such bounds and common material
in the overlap forces a distinct component of the left half. Under
`8f3ea3a5` this makes the half composite. If the left half is an
uncaused actual root, that conflicts with `ca07cae9`, which requires
a distinct cause for every composite. The ordinary units account
avoids this implication by counting the two constituents alone.
The reason to count across their joint remains disputed.

### A decision that can come out either way

The local [worked application](../../TruthCore/Results/Causality/UniformPortion/Applications.lean)
(unchanged since `17e3e2148`) tests the same comparison with the existing
[accuracy rule](inquiry-presence.md). A definite answer to a true
proposition both avoids error and gives a correct answer. Suspension
avoids error alone. Exclude an answer when a fixed alternative strictly
beats it at every assessment still under consideration. This is a
specified decision standard. A more cautious rule could favor
suspension in a mixed case.

`Decisions.samples` exhibits two studies meeting the same list of
background premises, some vacuously. Both assign empty potency
predicates. The interval study also assigns an empty participation
predicate. Their domains differ. `Decisions.investigation`
gives the following verdicts for **that pair**. “Open” means that
assent, denial and suspension each survive the dominance test.

| Question | Both studies | Actual middle component | No such component |
| --- | --- | --- | --- |
| Do actual components have distinct causes of their being? | Open | Yes | No |
| Does every predicate satisfying the full naming rule have a bearer? | Open | Yes | No |
| Is every existent a part of spacetime? | Open | No | Yes |

These are joint interpretations. The columns vary the domain, source,
grades frame, component and location relations, participation and
coverage together. They cannot
isolate the effect of one observation. Both give every existent a
location, so the rule requires assent to that claim across the pair.
The interval model assigns the supplier a location at the whole
region by stipulation. Lean does not explain that location. In the units study the empty
predicate satisfies the naming rule because the description has
no bearer. This is no verdict on God's existence across the two studies.

The proof that generalizes is `Decisions.coveredInquiry`. For **any
nonempty indexed family** of the specified one-world studies satisfying
`Study.background` and `Coverage`, the answers in the middle-component
column are required. The proof uses the existing root, grades,
composition, spacetime and naming results. One middle component
cannot license that generalization. Its presence selects the first
study only in this pair. No observation here establishes which
studies describe reality.

### What to take into the next assignment

Starting again from `truth synthesis cb140912-a6dc-4e7a-a21c-be1d5a6e5804`
at `14966ee57` returned the older potency route first. The new route
appeared as an alternative and the new assessment appeared alongside
the old one. A first-hit reading could send another worker back to
the activity proposal.

The exact same query on the reviewed PR head `7aff29744` and the
local integration `745f47a94` still illustrated the potency route
first. But **the first recommended test changed**. Both now ask for
evidence distinguishing an actual cross-boundary part from a measure
before cutting and direct the investigator
to move on if no such evidence is available. The older scoped
assessment remains visible. This checks what a worker sees. Whether
a worker follows it is a separate question.

Read the scopes and replay the rival at the
**parent inference** before choosing. Here that means testing both
the assembled units and the actual crossing case. A proof that the
units are adjacent or that the crossing case is coherent would
rediscover a result in the table. The next useful evidence would
explain why the disputed material instantiates one of those accounts
or supports a third. If it is unavailable, choose another premise.

## 16. Would the proposed observation actually settle the issue?

**It can eliminate a candidate without eliminating the rival.** In
§15 the two answers to the question about the middle unit selected
different interpretations. A better test of the proposed observation
holds the **answer** fixed and tries to recover the rival. The
[local exercise](../../TruthCore/Results/Causality/UniformPortion/Quarters.lean)
at `376cbceba` does that. All entries use the same material coordinate
and the conditions in `Study.background`. Each includes a root and
assigns every individual a location.

| What is admitted? | Intervals | Quarters |
| --- | --- | --- |
| The whole [0,2), both halves and [½,1½) as an actual middle component | Yes | Yes |
| A common piece for positive overlap in a host | Yes | Yes |
| An uncaused first source entering composition | No | Yes, the first quarter |
| Coverage `bbed5ca9` | Yes | No |
| Universal spacetime parthood `3bbeaccd` | No | Yes |

In `Quarter.control`, the allowed boundaries are 0, ½, 1, 1½ and 2.
Every positive interval between two such boundaries is an individual.
A positive intersection again has allowed boundaries. The left half
is composite. Its first quarter has no smaller component and supplies
every other individual. This includes the whole. The model satisfies
the distinct-cause principle for composites. Its cost is a privileged
scale for actual parts. It owes a reason why measurements within a
quarter do not mark actual constituents. The model keeps the rival
verdicts on dependence and universal parthood while abandoning the
original explanation by two indivisible units. Its allowed boundaries
are exactly the reported endpoints. Treating every interval between
them as an individual and allowing no other endpoints are both
model choices. A further report with a new endpoint would require
changing that grid.

`beyondThePair` puts these two studies under the accuracy rule of §15.
Even granting the three actual parts of the specified whole, **all
three answers remain permitted** on each disputed question in the
earlier table. `excludeLeft` rules out an ungrounded actual
left half in every study under the shared assumptions and that
observation, without requiring coverage. This leaves open whether
there is an uncaused component somewhere else. The general
consequence under coverage remains intact. The interpretations differ in
other respects too. The coordinates here specify a common report
about actual parts, without implying a method for observing them.

The stopping rule for this inference is now sharper. Before assigning
work to establish a test, grant its desired outcome to the strongest
rival and try to preserve the rival's explanation. Distinguish an
argument about a particular candidate from one covering every
candidate. Do not send a worker to find the next smaller crossing.
For the general conclusion, reopen for a reason why the criterion
for actual parts holds at every relevant scale or a different reason
why each remaining component depends on another. Otherwise change
premises. In the quarters study the maximum supplier enters
composition and fails the remoteness clause of the full description.
Thus the naming implication holds vacuously even for the empty
predicate. It has no bearer, so sufficiency fails. No conclusion
about the physical structure of matter or God's existence across
the pair follows.

### Check the recommendation from both ends

At local revision `c7378e889`, the default summary of `cb140912`
showed two judgments and directed readers to JSON for another.
The omitted judgment was this very exercise, `95e1cce1`. The
coverage summary led with it. Both `truth brief` and the JSON
summary of the parent included it. Local revision `7642e953a` added a
cross-reference to the existing next test in `2532c551`. On replay
the first recommendation at the parent now names the exercise too.
The order of judgments and their verdicts did not change.

```sh
truth synthesis cb140912-a6dc-4e7a-a21c-be1d5a6e5804
truth synthesis bbed5ca9-c9d5-4e30-994a-309003d9e82d
```
