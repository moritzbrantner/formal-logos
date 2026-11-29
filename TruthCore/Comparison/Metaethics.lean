module

public import TruthCore.English.OConnor.Metaethics
public import TruthCore.English.VanRoojen.MoralCognitivism
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question5.Article1
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question48.Articles2and3
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaSecundae.Question94.Article2
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaSecundae.Question94.Article4

/-!
Emotivism, expressivism and Catholic natural law as complete rival theories
(#185, part of #181; owner principles on #143 and #149: a theory is a set of
propositions and arguments with an answer map, results are counts plus prose,
no score).

Only theories and consistency claims live in this namespace: `bind-check`
treats every `TruthCore.Comparison.*` definition as a theory bundle.

## Theories

* **O'Connor's emotivism** (`OConnorEmotivism`): his four recorded metaethical
  readings (#157/#160). One of them, "there are no objective moral truths", is
  recorded from his 2016 subjectivism, not his 2023 emotivism
  (`DISAMB-MORAL-ANTIREALISM`), so the bundle is his recorded metaethics, not
  emotivism alone. The prescriptive element he adds is not formalized yet,
  because his spans cannot be re-read without the youtube-corpus export (#184).
* **Stevenson's emotivism** (`StevensonEmotivism`): emotive meaning
  (free-standing moral assertions express attitudes), descriptive meaning, and
  disagreement in attitude (SEP §2.1, §3.5).
* **Quasi-realism** (Blackburn, Gibbard): its bundles are in
  `TruthCore.Comparison.MoralError` and `TruthCore.Comparison.MoralLanguage`,
  and its deviation map is in `TruthCore.Refutations.QuasiRealism`.
* **Ayer's emotivism** (*Language, Truth and Logic*, 1936): not modeled. No
  pinnable witness exists, since the book is in copyright, so it is the
  candidate `AYER-LTL-EMOTIVISM`.
* **Catholic natural law** (`CatholicNaturalLaw`): goodness is actuality and
  evil privation (ST I q.5 a.1, q.48), moral judgments have truth (I-II q.94
  a.4), the Germans' error (a.4), and the first precept (a.2). The first
  precept's self-evidence is the candidate
  `AQUINAS-FIRST-PRECEPT-SELF-EVIDENT`.

Each modeled theory is shown consistent together with the existence of a moral
sentence: `OCONNOR-EMOTIVISM-CONSISTENT`, `STEVENSON-EMOTIVISM-CONSISTENT`,
`CATHOLIC-NATURAL-LAW-CONSISTENT`, and, for quasi-realism,
`QUASI-REALISM-ADMITS-MORAL-ERROR` and
`EXPRESSIVISM-CONSISTENT-WITH-GEACH-VALIDITY`.

## Answer map over the shared questions

Each cell takes one of four values:

* **V**: answered, and the answer is a verified result ("possibility" when the
  result is a consistency model, not a derivation);
* **S**: answered by a sourced claim, without a result: a recorded claim's own
  statement gives the theory's answer to that question;
* **U**: unexplained (no answer in the theory as recorded). An answer the analyst
  infers from a claim about something else is U until a sourced claim or a verified
  result supplies it (owner decision of 2026-10-26 on #390, item 3; #1558), and each
  such cell names what would re-upgrade it;
* **C**: the theory contradicts the shared datum.

V and C cells count only what follows from the theory's own bundle as recorded
here; a result that needs a further commitment of the same author is cited, not
counted (owner decision on #390, item 2: one stricter rule for every column). A V cell
may rest on an open analyst bridge premise only when the cell names it, as O'Connor's
3R and 4R cells name the bridge aa8fb5ca (a robustly truth-apt sentence can be true or
false).

The questions:

1. **Q-MORAL-GROUNDING**: what makes something objectively good or evil? (#150)
2. **Q-MORAL-LANGUAGE-VALIDITY**: why is Geach's moral modus ponens valid? (#182)
3. **Q-MORAL-ERROR** (#183), split by the sense of truth-aptness (#1558; owner
   decision on #390, item 1), one question per row:
   3R. can one accept a *robustly* truth-apt moral sentence that is not true
   (`NoRobustMoralError` and its negation)?
   3M. can one accept a *minimally* truth-apt moral sentence that is not true
   (`SomeMinimalMoralError`)?
4. **Q-MORAL-DISAGREEMENT** (#183), split the same way: is a moral disagreement a
   contradiction over 4R. robust or 4M. minimal truth-aptness?
5. **Q-MORAL-PROGRESS**: is a change of moral view sometimes a correction? (#183)
6. **Q-ROBUST-TRUTH**: is moral truth more than minimal? (#185)
7. **Q-NORMATIVE-REASONS**: why is the good to be pursued?
8. **Q-EVIL-PREMISE**: is "there is evil" true, as the problem of evil asserts? (#160)

| Question | O'Connor | Stevenson | Quasi-realism | Catholic natural law |
|---|---|---|---|---|
| 1. Grounding | S: no objective moral truths | U | U: explanatory order (§5.2) and supervenience (§3.4) are recorded, but neither answers what makes a moral judgment true | S: actuality and privation (q.5, q.48); ontological good, which no derivation links to the moral question (`DISAMB-GOOD-PRACTICAL-AND-ONTOLOGICAL`) |
| 2. Validity | U | U | S: Gibbard's compositional content (the content of a normative judgment is the set of world-norm pairs it rules out, and complex sentences combine these: claim SEP-MORAL-COGNITIVISM-2-5-GIBBARD-CONTENT-INVARIANT), with constant meaning across embedding (`STMT-EXPRESSIVIST-MORAL-MEANING-INVARIANT`, §2.4); `EXPRESSIVISM-CONSISTENT-WITH-GEACH-VALIDITY` shows consistency with validity but derives no explanation of it | U: the only claim is truth-aptness, which supplies no compositional semantics |
| 3R. Robust error | V: none (result 32c8cef3, from his denial of truth value and the open bridge aa8fb5ca that a robustly truth-apt sentence can be true or false) | U | V: none (result 59b36e65 ("No robust moral error, from quasi-realism"), #1558) | U: the q.94 a.4 claim affirms aptitude (DEF-TRUTH-VALUE), which entails neither robust nor minimal aptness; re-upgrade with a sourced robust reading of q.94 a.4 (row 6), and `AQUINAS-ST-I-II-Q94-A4-GERMANS-ERRED` then applies unchanged |
| 3M. Minimal error | U: answered ("none") only on the any-sense reading of his denial (statement a9e69bda, derived in result aac4ada3 with the open minimal bridge 67aca4f7); on the robust-only reading (d57dc81e) unanswered; no claim chooses the reading | U | V, possibility: robust and minimal error come apart in a quasi-realist model (control result e460d7de; the legacy `QUASI-REALISM-ADMITS-MORAL-ERROR` records its error commitment in the neutral aptitude sense) | U: needs the bridge that Aquinas's truth-aptness is at least minimal |
| 4R. Robust disagreement | V: no contradiction (result 830d2140, with the same bridge) | S: the disagreement is one of opposed interests and mutual redirection (Stevenson 1937, pp. 27–29) | V: no contradiction (result 8cd8ef5c (no robust genuine contradiction, from quasi-realism), #1558) | U: as in 3R |
| 4M. Minimal disagreement | U: as in 3M | U | U (was S, an analyst inference from minimal truth-aptness; re-upgrade with the one-step derivation from `STMT-QUASI-REALIST-MINIMAL-TRUTH-APT`) | U (was S, inferred from truth-aptness; re-upgrade as in 3M) |
| 5. Progress | U (on the cognitive reading of correction) | U | S: minimal correction (§4.3) | S: correction of corruption (q.94 a.5 ad 1) |
| 6. Robust truth | V: no moral sentence is robustly truth-apt (d57dc81e, result 8e7467e4, from his denial of truth value and the open bridge aa8fb5ca); it holds on both readings of his denial, since the any-sense reading a9e69bda strengthens it | U | V: not robust, a deviation (`QUASI-REALISM-DEVIATES-ON-ROBUST-TRUTH`); sustained on the anti-realist order of explanation (`ANTIREALIST-ORDER-SUSTAINS-ROBUST-TRUTH-DEVIATION`), collapsed by the collapse premise (`MINIMALISM-COLLAPSES-ROBUST-TRUTH-DEVIATION`), open | U (was S, #1558): q.94 a.4 states practical truth or rectitude, "the same for all" as to the common principles: truth-aptness and universality, not truth beyond the minimal. Re-upgrade with a sourced claim reading it as robust |
| 7. Normative reasons | U | U | U | S: the first precept (a.2) |
| 8. Evil premise | U: not derived from `OConnorEmotivism` (C under his further 2016 commitment, below) | U | U | U: not derived from `CatholicNaturalLaw`; the separate problem-of-evil theory entails it (see below) |

**Counts**, in the order V / S / U / C:

| Theory | V | S | U | C |
|---|---|---|---|---|
| O'Connor | 3 | 1 | 6 | 0 |
| Stevenson | 0 | 1 | 9 | 0 |
| Quasi-realism | 4 | 2 | 4 | 0 |
| Catholic natural law | 0 | 3 | 7 | 0 |

The earlier eight-row counts (O'Connor 2/2/3/1, Stevenson 0/1/7/0, quasi-realism
2/2/4/0, Catholic 1/5/2/0) compared O'Connor's robust error with quasi-realism's
minimal error in one row, counted the two evil-premise cells by different rules,
and counted analyst inferences as S (audit #390, section 1). The changes are recorded
in `docs/notes/comparison-audit-390-dispositions.md`.

Prose:

* **Emotivism, in O'Connor's form,** answers the robust error and disagreement
  questions only by denial, through the open bridge that a robustly truth-apt sentence
  can be true or false: his "no truth value at all" denies aptitude (DEF-TRUTH-VALUE,
  neutral between robust and minimal truth). The legacy results
  `EMOTIVISM-EXCLUDES-MORAL-ERROR` and `EMOTIVISM-EXCLUDES-GENUINE-MORAL-CONTRADICTION`
  remain his answers over aptitude itself. **Interpretation fork for 3M/4M**, recorded as strong and weak sibling statements
  (open analyst readings, attribution deferred): the any-sense reading a9e69bda (no moral
  sentence is robustly or minimally truth-apt) strengthens the robust-only reading
  d57dc81e (no moral sentence is robustly truth-apt). The robust-only reading follows
  from his sourced denial with the bridge aa8fb5ca (result 8e7467e4) and answers rows 3R,
  4R and 6. The any-sense reading needs the further open bridge 67aca4f7 (a minimally
  truth-apt sentence can be true or false; result aac4ada3) and would also answer 3M and
  4M ("none"). No claim chooses between the readings, so 3M and 4M stay U. Its conflict
  with the evil premise is real but needs a commitment outside this bundle (below).
  It leaves validity, progress (on the cognitive reading) and normative reasons
  unexplained.
* **Stevenson's form** now has a primary-source refinement: opposed interests
  and mutual attempts to redirect them can persist under factual agreement.
  `STEVENSON-FACTUAL-AGREEMENT` verifies an enriched model with an actual
  clash and a nonempty factual domain. It is a consistency result, so this
  does not promote the sourced answer to an entailed-coverage result. See
  `docs/stevenson-disagreement.md` for reasons, embedding and remaining gaps.
* **Quasi-realism** gives the emotivist answer on the robust questions (no robust
  error, no robust contradiction: its minimal truth-aptness is not robust) and the
  realist answer, as a possibility, on minimal error. It deviates on robust truth
  and on explanatory order (#190, #191); its answer to the grounding question is
  not in the pinned witness. Its validity answer is sourced (Gibbard's compositional content, §2.5, with constant meaning, §2.4), but
  `EXPRESSIVISM-CONSISTENT-WITH-GEACH-VALIDITY` supplies validity as shared data in a
  joint model rather than deriving it from constant meaning.
* **The Catholic natural-law theory**, as recorded, answers grounding (with the
  ontological-good caveat), progress and normative reasons from sources. Its error
  and disagreement answers are over aptitude (`STMT-MORAL-JUDGMENTS-ARE-TRUTH-APT`,
  DEF-TRUTH-VALUE): affirming aptitude entails neither robust nor minimal aptness,
  which is the same rule that makes O'Connor's denial reach the robust rows only
  through the bridge. So the verified Germans result
  (`AQUINAS-ST-I-II-Q94-A4-GERMANS-ERRED`) is its answer over aptitude, and enters 3R or
  3M as soon as a source reads q.94 a.4's practical truth as robust or minimal.

**The evil premise, one rule for both columns.** O'Connor's conflict is
`POE-EXTERNAL-PREMISE-VS-EMOTIVISM`: from three of his bundle's readings and his
2016 treatment of man-made evil as moral wrongness
(`STMT-MAN-MADE-EVIL-PREMISE-SAYS-SOMETHING-BAD`, not a conjunct of
`OConnorEmotivism`), the moral-evil premise is not true. The Catholic answer is
`POE-CATHOLIC-ENTAILS-EVIL-PREMISE`, from `TruthCore.Comparison.ProblemOfEvil.Background`
and `TruthCore.Comparison.ProblemOfEvil.Catholic`: its proof uses that something
lacks a due good (`SomethingFallsShortOfDueGoodReading`) and that the existence of
evil makes the evil-premise sentence true (`EvilIsAsPropositionalTruthReading`),
neither of which is in `CatholicNaturalLaw`. Both results stay verified for their
own, wider theories; under the one rule neither is counted as an answer of the
bundle here, so both cells are U. The two results also concern different
sentences: O'Connor's the moral-evil premise (man-made evil), the Catholic one the
general premise "there is evil" (privation of a due good); a shared question would
have to fix one of them first.

A count is not a score (#149).

Issue #249 adds objective naturalistic realism (Railton and Boyd), the shared
mind-independence/epistemology questions, and an equally scoped compositional
validity test for all three realist accounts. See
`docs/naturalistic-moral-realism.md`; the older counts above retain their
original eight-question scope.
-/

@[expose] public section

namespace TruthCore.Comparison.Metaethics

open TruthCore.English.OConnor
open TruthCore.English.VanRoojen
open TruthCore.Latin.Aquinas.SummaTheologiae

/-- The shared signature of the metaethics comparison. -/
structure Sig where
  Agent : Type
  Sentence : Type
  Ctx : Type
  Attitude : Type
  Being : Type
  Perfection : Type
  Act : Type
  Moral : Sentence → Prop
  TruthApt : Sentence → Prop
  Holds : Sentence → Prop
  ObjectiveTruth : Sentence → Prop
  SaysSomethingBad : Sentence → Prop
  HasDescriptiveMeaning : Sentence → Prop
  Accepts : Agent → Sentence → Prop
  Rejects : Agent → Sentence → Prop
  ClashInAttitude : Agent → Agent → Sentence → Prop
  Expresses : Sentence → Ctx → Attitude → Prop
  /-- A free-standing assertoric occurrence. -/
  free : Ctx
  Has : Being → Perfection → Prop
  Due : Being → Perfection → Prop
  GoodIn : Being → Perfection → Prop
  Evil : Being → Prop
  GoodAct : Act → Prop
  EvilAct : Act → Prop
  ToBePursued : Act → Prop
  ToBeAvoided : Act → Prop
  /-- "Tormenting the cat is bad" (#182). -/
  p : Sentence
  germans : Agent
  /-- "Robbery is not unjust" (ST I-II q.94 a.4). -/
  robberyNotUnjust : Sentence

/-- There is a moral sentence: Geach's "tormenting the cat is bad" (#182). It
keeps the consistency claims from holding only vacuously. -/
def ThereIsAMoralSentence (s : Sig) : Prop :=
  GeachMinorPremiseIsMoralReading s.Moral s.p

/-- O'Connor's emotivism: his four recorded metaethical readings. The third,
no objective moral truths, is recorded from his 2016 subjectivism. -/
def OConnorEmotivism (s : Sig) : Prop :=
  MoralStatementsLackTruthValueReading s.Moral s.TruthApt ∧
    LackingTruthValueExcludesTruthReading s.TruthApt s.Holds ∧
    NoObjectiveMoralTruthsReading s.Moral s.ObjectiveTruth ∧
    BadnessAscriptionsAreMoralReading s.SaysSomethingBad s.Moral

/-- Stevenson's emotivism: emotive meaning, descriptive meaning, and
disagreement in attitude. -/
def StevensonEmotivism (s : Sig) : Prop :=
  FreeMoralAssertionExpressesAttitudeReading s.Moral s.Expresses s.free ∧
    MoralSentencesHaveDescriptiveMeaningReading s.Moral s.HasDescriptiveMeaning ∧
    MoralDisagreementInvolvesAttitudeClashReading s.Moral s.Accepts s.Rejects s.ClashInAttitude

/-- Catholic natural law in this question set. -/
def CatholicNaturalLaw (s : Sig) : Prop :=
  GoodnessIsActualityReading s.GoodIn s.Has ∧
    EvilIsPrivationReading s.Evil s.Due s.Has ∧
    MoralJudgmentsAreTruthAptReading s.Moral s.TruthApt ∧
    GermansHeldRobberyNotUnjustReading s.Accepts s.Moral s.Holds s.germans s.robberyNotUnjust ∧
    FirstPreceptOfNaturalLawReading s.GoodAct s.EvilAct s.ToBePursued s.ToBeAvoided

/-- O'Connor's emotivism and the existence of a moral sentence are jointly
satisfiable. -/
def OConnorEmotivismConsistent : Prop :=
  ∃ s : Sig, OConnorEmotivism s ∧ ThereIsAMoralSentence s

/-- Stevenson's emotivism and the existence of a moral sentence are jointly
satisfiable. -/
def StevensonEmotivismConsistent : Prop :=
  ∃ s : Sig, StevensonEmotivism s ∧ ThereIsAMoralSentence s

/-- Catholic natural law, as formalized here, is satisfiable. -/
def CatholicNaturalLawConsistent : Prop :=
  ∃ s : Sig, CatholicNaturalLaw s

end TruthCore.Comparison.Metaethics
