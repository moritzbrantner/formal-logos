# Method of investigation

Status: **draft for owner review, 2026-12-13.** Not yet binding. When adopted it replaces the systematic corpus loop, the configuration elimination loop and the research sections of `AGENTS.md`; until then those govern.

## Purpose

Decide questions one at a time, so that the argument graph grows and its verdicts accumulate. A verdict is always a comparison between the recorded answers to one question. It is never a claim that an answer is proved true.

## Units

- **Question.** One point of disagreement, with a fixed meaning (definitions and senses linked) and a recorded set of **answers**. The simplest question is a proposition and its negation. A negation that covers several distinct positions is split into one answer per position.
- **Meaning first.** Every load-bearing term of every answer links one sense with a definition record. Where the Lean predicate is an open parameter, the record is the only thing that fixes the meaning. A question whose terms are not fixed is not ready for the checks.
- **Rivals in their own words.** A rival answer is stated as its strongest defender states it, in the corpus's senses. If it needs a sense the corpus lacks, that sense is added first. A rival that denies a different sense from the proposition is not yet its rival.
- **Coverage.** The answers must jointly exhaust the question under stated assumptions. Coverage is shown in Lean, or the missing case is named.
- **Splitting.** If a check gives different results for parts of an answer, the answer is split into new answers and coverage is rechecked.
- **Variety.** A worldview variety is one answer to each of a set of questions. Varieties are never listed in advance; they are whatever combinations survive.

## Checks

Every answer to a question goes through the same checks, in this order, in the same pass.

1. **Contradiction.** It contradicts itself or an accepted proposition.
2. **Cannot be held.** Nobody can coherently assert or believe it. This shows the answer cannot be held. It does not show that it is false.
3. **Self-undermining.** It removes the support for holding it. The result says which is removed: every reason for it, or the reliability of the process that produced it.
4. **Arbitrary exception.** It applies a principle in general and exempts one case without naming a relevant difference.
5. **Explains less.** At the same scope it leaves unexplained something another answer explains. An explanation counts only if what does the explaining has support independent of the answer under test. Otherwise "it explains more" only restates the answer.
6. **Costs more.** It needs commitments without independent support that another answer does not need.

Checks 5 and 6 use the existing profile (coverage, unresolved questions, unsupported posits) in `TruthCore/Logic/ParetoDominance.lean`.

Each check returns **fail**, **pass** or **untested**.

- A fail names the mechanism of failure and the reason to think the mechanism is real. Where the failure is a derivation, it is a Lean theorem.
- A fail lists every **bridge** it uses: each further premise needed to get from the answer to the failure. The verdict is conditional on those bridges.
- A pass records what was tried. It means "no failure found", and it is revisable.
- A check is **tested** on an answer once the strongest recorded argument for failure has been evaluated. A named argument for failure that nobody has evaluated makes the check untested.
- A model in which an answer holds is not a check result. It shows only that the answer is not refuted by the other premises of that model.

## Verdict

Compare the answers check by check, in order. **Stop at the first check where they differ and prefer the answer that does better there.** If neither does better there (at checks 5 and 6 each answer may explain something the other does not), the comparison stops at that check and the pair is tied; later checks are not consulted. An untested earlier check blocks the comparison only if its result could reverse it. If the untested answer already loses at a later check and the other answer passes the earlier one, a fail at the earlier one changes nothing and the verdict stands.

| Verdict | Meaning |
| --- | --- |
| **Accepted** | Preferred over every other recorded answer. |
| **Rejected** | Some other answer is preferred over it. |
| **Tied** | No check separates it from another answer, or the first check where they differ favours neither. Names the checks exhausted, or the check where the comparison stopped. |
| **Blocked** | A check is untested. Names what would test it. |

Each accepted or rejected verdict records where it was decided:

- **By failure (checks 1–4):** the losing answer fails on its own terms.
- **By comparison (checks 5–6):** neither answer fails on its own terms; one explains more or costs less.

It also records the **price**: every later check that favours the losing answer. A verdict with no price holds under any order of the checks.

A verdict lists the accepted propositions it relied on. These must have been accepted earlier; a verdict never relies on itself, directly or through others.

## Coherence

The rules of this section and of "Tightening the bar" are checked in `TruthCore/Logic/MethodCoherence.lean`:

- Preference is a strict order, so verdicts never form a cycle. If every check is pass or fail, any two answers are separated or agree on every check.
- Every finite set of answers has one that no other is preferred to. A verdict is therefore always reachable, and it needs nothing accepted beforehand. Under the earlier rule (accepted only by argument from accepted premises) nothing could be accepted at all.
- A verdict decided at a check, with all earlier checks tested, survives any result of the later ones.
- A verdict with no price holds under every order of the checks; reordering can reverse one that has a price.

The two qualifications in the verdict rule (stop at an incomparable check; the other answer must pass the untested check) were added because Lean found counterexamples to the rule without them.

## The floor

No proposition is accepted by declaration. A floor item is something to hold; it is not a premise proved true, and Lean lists it as a premise like any other. The queue starts with the questions that need nothing accepted beforehand:

- **Denial fails check 1, 2 or 3 using nothing accepted beforehand.** Any bridge the failure uses is listed as a condition.
- **Observation.** A proposition reported as observed is accepted when each sceptical answer (it only seems so, the report is unreliable) fails check 2, 3 or 4.

Everything else is accepted by comparison, using what was accepted before it. Check 1 has nothing to work with until the floor exists, so no crux is decided before it.

## Working assumptions

The floor is small, so work proceeds on a second list: propositions **assumed for now**. A proposition may be assumed when it is at least as good as each recorded rival on every check run so far, and its question is queued for a full comparison later.

- Each assumption is listed with its rivals and the checks still owed.
- A verdict that relies on an assumption is **conditional** and names it. A conditional verdict is a result: it says what follows for anyone who grants the assumption.
- When an assumption's question is decided, every verdict that named it is updated: the condition is dropped, or the verdict is requeued.
- An assumption is never counted as accepted in an edition.

The method itself presupposes the logic used to run check 1: the rules Lean checks, with each classical principle listed as a premise where it is used. That logic is a presupposition of the method and not one of its verdicts.

## Queue

One ordered list of questions, kept in the handoff. Priority goes to questions on the path to a crux, and among those to the question the most other verdicts wait on.

- A question leaves the queue only with a verdict from the table.
- It re-enters only for a stated reason: a new failure that meets the standard above, a new answer, a new check, or a reopened proposition its verdict relied on.
- A tied question re-enters only together with a proposed new check or new evidence for an existing one.

## The bar

Every verdict carries a **level**, which says how hard it has been tested.

| Level | Name | What it takes |
| --- | --- | --- |
| 0 | Assumed | A working assumption. No comparison yet. |
| 1 | Checked | One worker ran every check against the arguments recorded in the repository. |
| 2 | Challenged | An independent reviewer, who read the primary source of the strongest opposing argument, tried to break the verdict and it stood, or was corrected. |
| 3 | Formal | In addition, every derivation the verdict relies on, and the coverage of its answers, is checked in Lean. |

- The level describes the comparison itself: how hard this verdict was tested, granting what it relied on. It is not lowered by its inputs.
- What it relied on is listed separately as **conditions**: every proposition used that is below the edition's bar, with that proposition's own level. A verdict reads, for example, "accepted, level 2, on the condition of X (assumed)".
- If a proposition is reached by several routes, each route's conditions are listed. It is free of a condition when one route does not need it.
- Each edition states its **bar**: the lowest level that counts as accepted in that edition. Rows below the bar are shown as provisional.
- The first editions set the bar at level 1, so that work can start. A verdict on a crux is reported as provisional until it reaches level 2.

## Tightening the bar

There are three ways to tighten, with different effects.

1. **Raise the bar of the next edition.** Rows below the new bar become provisional. Nothing is reversed; the rows are queued to be brought up a level.
2. **Add a check at the end of the list.** It can only break ties. No existing verdict reverses. A pair that stopped at an incomparable check stays as it is.
3. **Reorder the checks or make an existing check stricter.** This can reverse verdicts. It is an owner decision, takes effect in a new edition, and requeues every verdict that has a price or that the stricter check touches.

The bar is never raised and the work never deepened in the same step: an edition first shows the state at the old bar, then the bar moves.

## Varieties and prices

- A variety containing a rejected answer is rejected, for the reason recorded on that answer.
- A failure that arises only from combining two answers is recorded as a Lean theorem of incompatibility between them, and counts against every variety containing both.
- The price of a variety is the list of checks its answers fail.

## What Lean does

Lean checks derivations: failures under checks 1 to 4 that are derivations, coverage of answers, incompatibilities, dominance on the profile, and the argument from accepted propositions to further conclusions. Lean does not issue verdicts. A verdict is a record that cites the check results.

## Editions

An edition is a dated table with one row per question and rival answer, giving the verdict, where it was decided, its price, its conditions and the date it last changed. Suspending judgment is not an answer; it appears only as a tied or blocked row. Progress between editions is the set of rows that changed. A session that changes no row says so.

## Cruxes

Work starts from four questions and the questions upstream of them:

1. Does every contingent fact have an explanation, or are there brute facts?
2. Is the foundation necessary or contingent?
3. Does the foundation have intellect and will?
4. Is the foundation, so described, God?
