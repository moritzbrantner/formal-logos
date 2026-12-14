# Crux 2, first pass: is there an underived existent, and is it necessary?

Draft, 2026-12-13. Level 1 under the [draft method](../method.md): one pass over existing evidence, no independent challenge, no new Lean. Nothing here is a registered result or changes a computed status. Analyst formulations; attribution deferred. Models are not counted as evidence.

## Questions and answers

**Q2a.** Is there something that exists and does not derive its existence from anything else?

| Answer | Content |
| --- | --- |
| F | There is an underived existent. |
| R | Every existent derives from another, without end. |
| C | Derivation runs in a circle. |

**Q2b.** Given an underived existent, could it have been absent?

| Answer | Content |
| --- | --- |
| N | No. It exists necessarily. |
| K | Yes. It exists contingently, and its existence has no explanation. |

**Coverage** is a Lean theorem with excluded middle: `necessaryRootTrilemma` (`TruthCore/Causality/NecessaryRootFork.lean`). Either some concrete thing is necessary, or grounding is well-founded with a root that is not necessary, or grounding is not well-founded. The first two cases overlap, and the third does not separate R from C.

**Meaning is not fixed.** "Necessary", "could have been absent", "underived" and "root" have definition records. "Derives", "depends" and "grounds" are open parameters in Lean (`Profile.grounds`, `supportsEsse`, `Dependent`) and no record relates them across modules. By the method this question is not fully ready for the checks; the pass below is provisional for that reason as well.

## Check results

| Check | F with N | F with K | R | C |
| --- | --- | --- | --- | --- |
| 1 Contradiction | pass | pass | pass | pass |
| 2 Cannot be held | pass | pass | pass | pass |
| 3 Self-undermining | pass | **untested** | **untested** | pass |
| 4 Arbitrary exception | pass | pass, under the dependence rule | pass | pass |
| 5 Explains less | open | open | open | open |
| 6 Costs more | open | open | open | open |

Evidence:

- **1.** No derivation of a contradiction exists for any answer.
  - Against R, the Grim Reaper result (`GRIM-REAPER-NO-FIRST-SCHEDULE-IMPOSSIBLE`) concerns a schedule with an action rule, "not … an infinite ordered set alone" ([regress and Grim Reapers](../causal-regress-and-grim-reapers.md)).
  - Against N, modal collapse follows only for a necessary source whose exercise is fixed ([Pruss power premises](pruss-power-premises.md), lines 320 to 330). It does not reach a source whose explanation does not necessitate.
- **2.** Nothing recorded for any answer.
- **3.** K is the brute-foundation answer of crux 1, and inherits its open check 3. For R the only material is the law-chaos argument, whose key step is recorded as open.
- **4.** The refusal to give a cause "cannot consistently serve as a categorical objection on just one side" ([contingency and receptivity](contingency-receptivity-c2.md), line 1980). `ExcludesUnreasonedAcceptance` binds a defender of N and a defender of K alike.
- **5 and 6.** See the two sections below.

## Q2a: the foundation against regress and circle

Six arguments against R and C are on file. Each needs a premise that the repository itself judges not independently supported:

| Argument | Premise it needs | The repository's own assessment |
| --- | --- | --- |
| Borrowed reality (`closedRootedOfBorrowed`) | No collection is wholly borrowed | "Circular until borrowed reality … gains support not routed through" the conclusion ([direct grounding warrant](direct-grounding-warrant.md), 272 to 275) |
| Attenuation | Every step loses something | "No independent justification on file" |
| Inductive grounding | Grounding is inductive | "Is a philosophical premise" |
| Grim Reaper transfer | A patchwork principle | Assuming it "would restate the desired conclusion" |
| Compact ancestry | Compactness of the actual population | "I see no such general support" |
| Well-foundedness | Assumed outright | — |

On check 5, R gives every individual an earlier reason, and leaves open why there is any such chain at all. F with K leaves the foundation open. F with N leaves neither open, but counts only if N has support independent of the comparison. Recorded prose judgments lean against R ("high" confidence against pure referral, a "modest preference for a nonborrowed source") and stop short: "none of the rivals is refuted".

**Verdict, level 1: tied** between F and R, and between F and C, on checks 1, 2 and 4, with check 3 untested for R and checks 5 and 6 turning on Q2b.

## Q2b: necessary or contingent

- **Check 5.** N is preferred "under a contrastive standard with comparable support", and the note's own judgment is "a reason to withhold an overall preference" ([foundation preference](foundation-preference.md); `docs/reviews/pr-2453.md` calls withholding "defensible").
- **Check 6.** "Neither the claim that n could be absent nor [the] verdict that n is necessary has discriminating warrant" ([foundational absence](foundational-absence-warrant.md), section 6.1).
- **No argument for N avoids both an explanation principle and a disputed theory of possibility.** The routes that do not use an explanation principle (possible absence is a potency; a contingent thing's existence is distinct from its essence; the Pruss route) each assume a theory of what makes something possible, and that theory is "not shown superior".
- **The case for K is conceivability**, recorded as a substantive objection that is unresolved, plus the dependence rule from crux 1.

**Verdict, level 1: blocked at check 3** (inherited from crux 1), and tied on checks 4 to 6 as the evidence stands.

## What this pass shows

1. **Cruxes 1 and 2 are one disagreement.** Given a foundation, "every contingent existence fact has an explanation" and "the foundation is necessary" stand or fall together. The roadmap should treat them as one question with three packages: a necessary underived existent, a brute contingent one, and no underived existent.
2. **Two upstream questions carry the whole comparison.**
   - *What does knowing require?* Safety or objective chance, or a reasonable credence. This decides check 3 for the brute foundation and for the regress.
   - *What makes something possible?* Powers of actual things, free recombination, essence, or nothing further. This decides whether "the foundation could have been absent" or "it could not" has support, and so checks 5 and 6.
3. **No further argument against regress is worth building until one of its premises has independent support.** All six on file restate the exclusion.
4. **The relations "derives", "depends" and "grounds" need one definition record each and a record relating them** before this question can go above level 1.
