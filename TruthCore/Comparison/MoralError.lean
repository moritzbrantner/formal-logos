module

public import TruthCore.English.OConnor.Metaethics
public import TruthCore.English.VanRoojen.MoralCognitivism
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaSecundae.Question94.Article4
public import TruthCore.Metaethics.Questions

/-!
The moral-error comparison (#183, part of the emotivism refutation #181): three
shared questions and how emotivism, quasi-realism and Catholic natural law
answer them (owner principle on #143: complete theories, "unexplained" is
counted, no win by subtraction).

Only theories and consistency claims live in this namespace: `bind-check`
treats every `TruthCore.Comparison.*` definition as a theory bundle.

## Answer map

The full map, with the robust and minimal readings of the error and disagreement
questions in separate rows (#1558; owner decision on #390, item 1), is in
`TruthCore.Comparison.Metaethics`. In brief:

* **Q-MORAL-ERROR, robust** (can someone accept a robustly truth-apt moral sentence
  that is not true?). Emotivism (O'Connor: moral statements have no truth value at
  all, a denial of aptitude, DEF-TRUTH-VALUE): **no**, through the open bridge that a
  robustly truth-apt sentence can be true or false (result 32c8cef3); his legacy result
  `EMOTIVISM-EXCLUDES-MORAL-ERROR` answers the question over aptitude itself. Carnap
  drew the same consequence ("there could be no moral knowledge or error", SEP §2.2).
  Quasi-realism: **no** as well, result 59b36e65 ("No robust moral error, from
  quasi-realism"), since its moral sentences are not robustly truth-apt. Catholic: the
  Germans erred about robbery (`AQUINAS-ST-I-II-Q94-A4-GERMANS-ERRED`, ST I-II q.94
  a.4), and errors about the secondary precepts arise "as errors arise in speculative
  matters" (a.6); that answer is over aptitude, which entails neither robust nor minimal
  aptness, and enters the robust row once q.94 a.4's practical truth is read as robust
  from a source.
* **Q-MORAL-ERROR, minimal.** Quasi-realism: **yes, as a possibility**
  (SEP §1.1, §4.3). `QUASI-REALISM-ADMITS-MORAL-ERROR` shows its minimal truth is
  consistent with moral error, so the emotivism result does not reach it; the control
  result e460d7de states the same model's error over the minimal predicate and shows
  that robust and minimal error come apart. Where it deviates from realism is in what
  makes the error an error (the grounding question); that is #185's deviation map.
  Emotivism: unanswered on the robust-only reading of "no truth value at all"
  (statement d57dc81e), "no" on the any-sense reading (statement a9e69bda), which needs
  the further open bridge that a minimally truth-apt sentence can be true or false.
* **Q-MORAL-DISAGREEMENT** (is a moral disagreement a contradiction?), split the
  same way. Robust: emotivism **no**
  (result 830d2140, through the same bridge), quasi-realism **no**
  (result 8cd8ef5c, from quasi-realism). Emotivism's replacement
  account is Stevenson's "disagreement in attitude", a conative clash (SEP §3.5),
  recorded as a claim. Minimal: the earlier "yes, minimally" for quasi-realism and
  "yes" for Catholic natural law were inferred from truth-aptness, not stated, and
  are now counted unexplained until derived or sourced.
* **Q-MORAL-PROGRESS** (is a change of moral view sometimes a correction?).
  Catholic: **yes**. The natural law was so corrupted in some hearts "that they
  thought good what is naturally evil, and such corruption needed correction"
  (q.94 a.5 ad 1), a claim without Lean. Emotivism: **unexplained, on the
  cognitive reading only**. If a genuine correction must replace acceptance of an
  untrue, truth-apt sentence, emotivism cannot have one, since it admits no moral
  error. That bridge is not a premise of any result here; it is the open
  statement `STMT-GENUINE-MORAL-CORRECTION-REPLACES-AN-UNTRUE-BELIEF`, without
  Lean (Codex P1 on #188). An emotivist account of improvement as change of
  attitude by better standards is not recorded, so it is not refuted either.
  Quasi-realism, minimally, can call it correction.
-/

@[expose] public section

namespace TruthCore.Comparison.MoralError

open TruthCore.English.OConnor
open TruthCore.English.VanRoojen
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Metaethics

/-- The shared signature of the moral-error questions. -/
structure Sig where
  Agent : Type
  Sentence : Type
  Moral : Sentence → Prop
  /-- Has a truth value in the thin, minimal sense (DEF-MINIMAL-TRUTH-APTNESS), the
  truth-aptness quasi-realism grants. Not O'Connor's neutral aptitude (DEF-TRUTH-VALUE),
  and not robust aptness, the field `RobustlyTruthApt` (#1558; audit #390). -/
  TruthApt : Sentence → Prop
  /-- Has a robust (substantial) truth value. -/
  RobustlyTruthApt : Sentence → Prop
  Holds : Sentence → Prop
  Accepts : Agent → Sentence → Prop
  Rejects : Agent → Sentence → Prop

/-- Quasi-realism: moral sentences are minimally, not robustly, truth-apt
(SEP §1.1). -/
def QuasiRealist (s : Sig) : Prop :=
  QuasiRealistMinimalTruthAptReading s.Moral s.TruthApt s.RobustlyTruthApt

/-- Someone errs about some moral sentence. -/
def MoralErrorOccurs (s : Sig) : Prop :=
  SomeMoralError s.Accepts s.Moral s.TruthApt s.Holds

/-- Quasi-realism admits moral error: its minimal truth and an actual moral
error are jointly satisfiable. -/
def QuasiRealismAdmitsMoralError : Prop :=
  ∃ s : Sig, QuasiRealist s ∧ MoralErrorOccurs s

end TruthCore.Comparison.MoralError
