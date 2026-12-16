# Method of investigation

**Binding (owner decision, 2026-12-14).** This is the research method. Where the systematic corpus loop, the configuration elimination loop or a research section of `AGENTS.md` differs on how a question is selected, decided or reported, this document governs. Proof, binding, source and review gates are unchanged. The [roadmap](roadmap.md) gives the phases.

## Purpose

Decide questions one at a time, so that verdicts accumulate and later questions build on earlier ones. A verdict is a comparison between the recorded answers to one question. It is never a claim that an answer is proved true.

## Questions and answers

- **Question.** One point of disagreement with a recorded set of answers. The simplest is a proposition and its negation. A negation that covers several positions is split into one answer per position.
- **Meaning first.** Every load-bearing term of every answer links one sense with a definition record. A question whose terms are not fixed is not ready for the checks.
- **A sense is the term.** The Lean declaration of a sense is the term itself, a declared primitive or a definition, never a statement that uses the term. A primitive is given by a meaning sentence, examples, exclusions and what is not assumed.
- **Senses are added, not changed.** The content of a sense is its record: the meaning sentence, the examples and the exclusions. A sense whose definition proves wrong keeps its content; the corrected meaning is a new sense with its own Lean declaration beside it, and statements move to it one at a time.
- **Rivals in the common vocabulary.** A rival is stated in the corpus's own terms and senses, as a translation of what its strongest defender holds; where no sense fits, a sense is added first. A translation is admissible when it does not refute the rival by itself, which Lean shows by a model in which the translated position holds, and when what it loses is named as a condition of every verdict that uses it. The rival's whole logic need not be reproduced. A bare denial that no known defender holds may be recorded so that the answers cover the question, and is marked as such. A rival that denies a different sense from the answer it opposes is not yet a rival.
- **Coverage.** The answers jointly exhaust the question under stated assumptions, shown in Lean, or the missing case is named.
- **Splitting.** If a check gives different results for parts of an answer, the answer is split and coverage rechecked.

## Checks

Every answer goes through the same checks, in this order.

1. **Contradiction.** It contradicts itself or an accepted proposition.
2. **Cannot be held.** Nobody can coherently assert or believe it. This does not show it false.
3. **Self-undermining.** It removes the support for holding it: every reason for it, or the reliability of the process that produced it.
4. **Arbitrary exception.** It applies a principle in general and exempts one case without naming a relevant difference.
5. **Explains less.** At the same scope it leaves unexplained something another answer explains. What does the explaining must have support independent of the answer under test.
6. **Costs more.** It needs commitments without independent support that another answer does not need.

Checks 5 and 6 use the profile in `TruthCore/Logic/ParetoDominance.lean`. Each check returns **fail**, **pass** or **untested**.

- A fail names the mechanism, the reason to think it real, and every **bridge**: each further premise needed to reach the failure. A derivation is a Lean theorem.
- A pass means "no failure found" and records what was tried.
- A check is **tested** once the strongest recorded argument for failure has been evaluated.
- A model in which an answer holds is not a check result.

## Verdict

Compare the answers check by check. **Stop at the first check where they differ and prefer the answer that does better there.** If neither does better there (at checks 5 and 6 each may explain something the other does not), the pair is tied at that check and later checks are not consulted.

| Verdict | Meaning |
| --- | --- |
| **Accepted** | Preferred over every other recorded answer. |
| **Rejected** | Some other answer is preferred over it. |
| **Tied** | No check separates it from another answer, or the first check where they differ favours neither. Names that check. |
| **Blocked** | A check is untested and its result could reverse the comparison. Names what would test it and gives the verdict for each possible result. |

An untested check blocks only if it could reverse the comparison. It cannot when the answer it is untested on already loses at a later check and the other answer passes the untested one.

Every accepted or rejected verdict records:

- **Where it was decided:** by failure (checks 1 to 4: the loser fails on its own terms) or by comparison (checks 5 and 6).
- **Its price:** every later check that favours the loser. A verdict with no price holds under any order of the checks.
- **Its conditions:** every proposition it relied on that is not yet accepted, with that proposition's level. A conditional verdict is a result: it says what follows for anyone who grants the conditions. A verdict never relies on itself, directly or through others.

At checks 1 to 4 a failure that needs bridges separates the answers only for a reader who grants all of them; a reader who does not grant them reads that check as passed. So the bridges of the deciding failure are conditions of the verdict, with one exception. If the rejected answer also fails a later one of these checks with no bridge, and the preferred answer passes that check and every check before it, the verdict holds without those conditions. The row then names both checks: where the verdict is decided for a reader who grants the bridges, and where for one who grants none. A later check belongs to the price for some reader when the preferred answer fails it and the rejected answer passes it or fails it only given bridges; the row names each such check and the reader for whom it counts. With three or more answers this is applied to each rejected answer, and a bridge still needed against one of them stays a condition. The bridges of a deciding failure at check 5 or 6 always stay conditions: there a bridge can be a premise under the preferred answer's own explanation, so a reader who rejects it changes the preferred answer's results as well.

## Floor and working assumptions

Nothing is accepted by declaration. The queue starts with questions that need nothing accepted beforehand:

- **Denial fails check 1, 2 or 3** using nothing accepted. Bridges are conditions as Verdict says. Where they are, the question is on the floor only for a reader who grants them, unless a failure without bridges at check 1, 2 or 3, using nothing accepted, decides as well.
- **Observation.** A reported observation is accepted when each sceptical answer fails check 2, 3 or 4.

Because the floor is small, work proceeds on **working assumptions**: a proposition may be assumed when it is at least as good as each recorded rival on every check run so far and its question is queued. Each is listed with its rivals and the checks owed. It is never counted as accepted in an edition. When its question is decided, every verdict that named it drops the condition or is requeued.

The method presupposes the logic Lean checks, with each classical principle listed as a premise where it is used. That logic is a presupposition and not one of the method's verdicts.

## Many fronts

A blocked or tied question is a temporary dead end. It does not stop the work.

- **Park it.** Its row says what would unblock it. Work moves to any question where a verdict is reachable now.
- **Carry on conditionally.** Downstream work takes the result of the untested check that is at least as good on every check run so far, as a working assumption, and names it as a condition.
- **Store and reuse.** A verdict is recorded once and used by every later question that needs it. A new verdict reopens the parked questions that named it.
- **No general objection halts other questions.** A position that would undercut many verdicts at once (dialetheism, global scepticism) is one queued question and one listed condition. It counts against a particular answer only by making that answer fail a check.

## Queue

One ordered list of questions, kept in `docs/investigation.json` with the current edition and shown on the site. Priority goes to questions on the path to a current target where a verdict is reachable now, and among those to the one the most other verdicts wait on. The targets are named in the roadmap, not here.

- A question leaves the queue only with a verdict from the table.
- It re-enters only for a stated reason: a new failure that meets the standard above, a new answer, a new check, or a reopened proposition its verdict relied on. A tied question re-enters only with a proposed new check or new evidence.

## The bar

| Level | Name | What it takes |
| --- | --- | --- |
| 0 | Assumed | A working assumption. No comparison yet. |
| 1 | Checked | One worker ran every check against the arguments recorded in the repository. |
| 2 | Challenged | An independent reviewer who read the primary source of the strongest opposing argument tried to break the verdict, and it stood or was corrected. |
| 3 | Formal | In addition, every derivation relied on and the coverage of the answers are checked in Lean. |

The level describes the comparison itself and is not lowered by its inputs; those are the conditions. Each edition states its **bar**, the lowest level that counts as accepted; rows below it are shown as provisional. The first editions set the bar at level 1. A verdict on a target question is provisional until level 2.

Tightening has three forms:

1. **Raise the bar of the next edition.** Rows below it become provisional and are queued. Nothing reverses.
2. **Add a check at the end.** It can only break ties.
3. **Reorder the checks or make one stricter.** This can reverse verdicts. It is an owner decision, takes effect in a new edition, and requeues every verdict that has a price or that the stricter check touches.

An edition first shows the state at the old bar; then the bar moves.

## Varieties

A worldview variety is one answer to each of a set of questions. Varieties are not listed in advance; they are the combinations that survive. A variety containing a rejected answer is rejected for that answer's reason. A failure that arises only from combining two answers is a Lean theorem of incompatibility and counts against every variety containing both.

## Lean and editions

Lean checks derivations: failures that are derivations, coverage, incompatibilities, dominance on the profile, and arguments from accepted propositions. Lean does not issue verdicts; a verdict is a record that cites check results.

An edition is a dated table with one row per question and answer: verdict, where decided, price, conditions, level, date last changed. Suspending judgment is not an answer; it appears only as a tied or blocked row. Progress is the set of rows that changed. A session that changes no row says so.

## Coherence

The verdict and tightening rules are checked in `TruthCore/Logic/MethodCoherence.lean`:

- Preference is a strict order, so verdicts never form a cycle. With pass or fail checks, two answers are separated or agree on every check.
- Every finite set of answers has one that no other is preferred to, using nothing accepted beforehand. Under the earlier rule (accepted only by argument from accepted premises) nothing could be accepted.
- A verdict decided at a check, with all earlier checks tested, survives any result of the later ones.
- Added checks only break ties. A verdict with no price holds under every order; one with a price can reverse.
- With pass or fail checks (checks 1 to 4), a failure without bridges decides under every assignment of results to the other checks of the rejected answer, when the preferred answer passes every check up to it. Without that proviso the verdict can reverse for a reader who rejects the bridges. A verdict with no recorded price can have a price for that reader.

The two provisos in the verdict rule (stop at a check that favours neither; the other answer must pass the untested check) are there because Lean found counterexamples without them.
