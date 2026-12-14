# Pilot floor: what the draft method accepts before any crux

**Superseded by [edition 1](edition-1-floor.md).** Kept as the record of the first attempt and of what the independent review corrected.

Draft, 2026-12-13. A trial of [the draft method](../method.md), with the six fixes from the [first pilot](pilot-crux-1.md), on the eight existing floor markings and three propositions the cruxes need. It uses existing results only. No new Lean, no registered result and no computed status changes. Analyst formulations; attribution deferred.

A floor question can use checks 2 and 3, and for an observation also check 4, because those need nothing accepted beforehand.

## Edition

| Proposition | Rival answer | Verdict | Decided at | Evidence | Price |
| --- | --- | --- | --- | --- | --- |
| There are epistemic reasons (`f56b2ee7`) | Nobody has a reason to believe anything (`38f44eff`) | **Accepted** | check 3, by failure | `EPISTEMIC-NIHILISM-SELF-UNDERMINING`: under the rival nobody has a reason to believe the rival | none |
| Some proposition is true | No proposition is true | **Accepted** | check 2, by failure | If the rival is true, it is a true proposition. The repository's schema is `Norm.selfApplication` ([retorsion dilemmas](../retorsion-dilemmas.md)) | none |
| Something exists | Nothing exists (`82441670`) | **Accepted** | check 2, by failure | If the rival is true, nobody holds it and nothing states it | none |
| Something changes (`bef22027`) | No characteristic of anything changes (`cc003313`) | **Accepted** | check 2, by failure | Coming to hold the rival is a change in the holder. Seeming to change is a change in what seems | none |
| Something changes (`bef22027`) | McTaggart's two theses (`d908f7a8`) | **Blocked** | check 2 | The rival denies change in a different sense. Whether the reply above reaches that sense is not evaluated | — |
| Non-contradiction for the case predicates (`c425f0c5`) | Every contradiction is true | **Accepted** | check 2, by failure | The rival asserts its own negation | none |
| Non-contradiction for the case predicates (`c425f0c5`) | Some contradiction is true (`e5097538`) | **Presupposed, not decided** | — | `LOGIC-CASE-NON-CONTRADICTION-NOT-DENIABLE` refutes the rival inside Lean's negation. The existing marking already notes that a dialetheist rejects that negation | — |
| Excluded middle (`ee4ab504`) | It fails for some propositions | **Not floor** | — | The rival is neither self-refuting nor self-undermining. PR #2460 already reaches the existence conclusion without the general rule | — |
| Some existence fact is contingent (`ef6ba28b`) | Everything that exists does so necessarily | **Not floor** | — | No argument is recorded that the rival refutes or undermines itself | — |
| Something concrete exists (`56f68b40`) | Something exists and nothing is concrete (`041d5260`) | **Not evaluated** | — | Needs the selected sense of "concrete" | — |
| Framework commitment on causal power (`e27489c3`) | five recorded rivals | **Not floor** | — | Marked as common ground with an owner approval. The checks 2 and 3 were never run on its rivals | — |
| Something is being moved (`fbc516c1`) | two sceptical rivals | **Not evaluated** | — | Follows "something changes" once motion is related to change in that sense | — |
| Meaningfulness of negation (`3f979107`, `afa7a288`) | — | **Not evaluated** | — | No rival answer is recorded on the marking | — |

## What the floor gives the cruxes

Four propositions are accepted with no price: there are epistemic reasons, some proposition is true, something exists, something changes (against the plain denial).

Two things the first crux needs are **not** floor:

- **Contingency.** The first pilot rejected the unrestricted principle only on the assumption that some truth is contingent. That rejection stays conditional until contingency is accepted by comparison.
- **Excluded middle.** It is an input to list, not a floor item.

One consequence worth a Lean check later. On crux 2 the conclusion "something exists necessarily" needs contingency on one side only:

- If some existence fact is contingent, the route through the explanation principle applies.
- If none is, then whatever exists does so necessarily, and something exists.

So contingency can stay undecided for that conclusion. The explanation principle is still needed on the first side, and this says nothing about whether the necessary thing is concrete or one.

## What this trial showed about the method

1. **Three existing floor markings do not survive as floor.** Excluded middle, the causal-power commitment and non-contradiction against the dialetheist were closed by approval or by a legacy rule, not by a check.
2. **Non-contradiction is a presupposition.** Check 1 uses it. The method cannot issue a verdict on it without circularity, and the draft now says so.
3. **A proposition can have several rivals with different verdicts.** "Something changes" is accepted against one rival and blocked against another. The edition needs one row per rival answer, as above.
4. **Suspension is not an answer.** A sceptic who asserts nothing is not in the table. The method decides among held answers; suspending shows up only as a tied or blocked row.
5. **The floor is small.** Four propositions. Everything the cruxes need beyond them must be won by comparison.

## Working assumptions (owner direction, 2026-12-13)

Assumed for now under the [method](../method.md#working-assumptions). None is accepted; each has a queued question.

| Assumption | Rival deferred | Why it may be assumed | Checks owed |
| --- | --- | --- | --- |
| Non-contradiction (`c425f0c5`) | Some contradiction is true (`e5097538`) | Refuted inside Lean's negation (`LOGIC-CASE-NON-CONTRADICTION-NOT-DENIABLE`); the rival needs a different negation, which is not yet stated in the corpus | State the rival's negation as its own sense, then checks 2 to 6 |
| Some existence fact is contingent (`ef6ba28b`) | Everything that exists does so necessarily | No failure of either answer is recorded on checks 1 to 4 | Checks 3 to 6 |
| Excluded middle (`ee4ab504`), only where an argument lists it | It fails for some propositions | No failure of either answer is recorded; the existence route has a version without it (PR #2460) | Checks 3 to 6 |
| Something changes (`bef22027`), against McTaggart (`d908f7a8`) | McTaggart's two theses | Accepted against the plain denial | Check 2 in McTaggart's sense of change |

Effect on the first crux: the rejection of the unrestricted explanation principle is now a conditional verdict, on contingency and non-contradiction.
