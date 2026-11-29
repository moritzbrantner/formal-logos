module

public import TruthCore.Metaethics.Questions
public import TruthCore.English.VanRoojen.MoralCognitivism

/-!
# The moral-error questions per sense of truth-aptness (#1558)

`TruthCore.Metaethics.Questions` states the shared questions with the truth-aptness
predicate as a parameter, so the sense of a question was fixed only by what a result
passed in. The moral-error answer map then compared O'Connor's denial (his
truth-aptness, read robustly) with quasi-realism's minimal error: two questions in one
row (audit #390; owner decision of 2026-10-26, item 1: split robust and minimal
truth-aptness, one question per row).

The declarations below give each sense-specific question its own constant, so that
each answer-map row has one statement record. Each is the shared notion with the
predicate's role named: `RobustlyTruthApt` is aptness for truth as a substantive
property (DEF-TRUTH-ROBUST, the van Roojen readings' robust predicate) and `MinimalTruthApt`
is the thin, deflationary truth-aptness (DEF-MINIMAL-TRUTH-APTNESS). The definitions do
not relate the two predicates: whether anything is robustly truth-apt beyond minimal
aptness is the open collapse premise STMT-NO-ROBUST-TRUTH-APTNESS-BEYOND-MINIMAL, and
neither direction is assumed here.

Neither predicate is O'Connor's `TruthApt` (DEF-TRUTH-VALUE, TRUTH_APT_1): being the kind
of sentence that can be true or false, neutral between robust and minimal truth. How
robust aptness relates to it is the separate, explicit and open bridge
`RobustAptnessIsAptitude` below; it is no part of any definition here.
-/

@[expose] public section

namespace TruthCore.Metaethics

universe u v

/-- Q-MORAL-ERROR, robust reading: no one accepts a moral sentence that is robustly
truth-apt and not true. -/
def NoRobustMoralError {Agent : Sort u} {Sentence : Sort v}
    (Accepts : Agent → Sentence → Prop) (Moral RobustlyTruthApt Holds : Sentence → Prop) :
    Prop :=
  ∀ x φ, Moral φ → ¬ Errs Accepts RobustlyTruthApt Holds x φ

/-- Q-MORAL-DISAGREEMENT, robust reading: no one accepts, and another rejects, a moral
sentence that is robustly truth-apt. -/
def NoRobustGenuineMoralContradiction {Agent : Sort u} {Sentence : Sort v}
    (Accepts Rejects : Agent → Sentence → Prop) (Moral RobustlyTruthApt : Sentence → Prop) :
    Prop :=
  ∀ x y φ, Moral φ → ¬ GenuinelyContradict Accepts Rejects RobustlyTruthApt x y φ

/-- Q-MORAL-ERROR, minimal reading: someone accepts a moral sentence that is minimally
truth-apt and not true. -/
def SomeMinimalMoralError {Agent : Sort u} {Sentence : Sort v}
    (Accepts : Agent → Sentence → Prop) (Moral MinimalTruthApt Holds : Sentence → Prop) :
    Prop :=
  ∃ x φ, Moral φ ∧ Errs Accepts MinimalTruthApt Holds x φ

/-- Bridge, open and unattributed (#1558): a robustly truth-apt sentence can be true or
false. Robust aptness (`RobustlyTruthApt`, DEF-TRUTH-ROBUST) is a kind of aptitude for
truth (`TruthApt`, DEF-TRUTH-VALUE, the neutral aptitude of O'Connor's gloss). Only this
direction is stated; an apt sentence need not be robustly apt. -/
def RobustAptnessIsAptitude {Sentence : Sort v} (RobustlyTruthApt TruthApt : Sentence → Prop) :
    Prop :=
  ∀ φ, RobustlyTruthApt φ → TruthApt φ

/-- O'Connor's denial of truth value, robust-only reading (#1558; open analyst reading,
attribution deferred): no moral sentence is robustly truth-apt (`RobustlyTruthApt`,
DEF-TRUTH-ROBUST). Nothing is said about minimal truth-aptness. The weak version of the
fork whose strong version is `NoMoralSentenceTruthAptInAnySense`. -/
def NoMoralSentenceRobustlyTruthApt {Sentence : Sort v} (Moral RobustlyTruthApt : Sentence → Prop) :
    Prop :=
  ∀ φ, Moral φ → ¬ RobustlyTruthApt φ

/-- O'Connor's denial of truth value, any-sense reading (#1558; open analyst reading,
attribution deferred): no moral sentence is truth-apt in either sense, robustly
(`RobustlyTruthApt`, DEF-TRUTH-ROBUST) or minimally (`MinimalTruthApt`,
DEF-MINIMAL-TRUTH-APTNESS). The strong version of the fork. -/
def NoMoralSentenceTruthAptInAnySense {Sentence : Sort v}
    (Moral RobustlyTruthApt MinimalTruthApt : Sentence → Prop) : Prop :=
  ∀ φ, Moral φ → ¬ RobustlyTruthApt φ ∧ ¬ MinimalTruthApt φ

/-- Bridge, open and unattributed (#1558): a minimally truth-apt sentence can be true or
false. Minimal aptness (`MinimalTruthApt`, DEF-MINIMAL-TRUTH-APTNESS) is a kind of aptitude
for truth (`TruthApt`, DEF-TRUTH-VALUE, neutral aptitude). Only this direction. It is what
the any-sense reading of O'Connor's denial needs beyond his sourced statement. -/
def MinimalAptnessIsAptitude {Sentence : Sort v} (MinimalTruthApt TruthApt : Sentence → Prop) :
    Prop :=
  ∀ φ, MinimalTruthApt φ → TruthApt φ

/-- The robust and minimal error questions come apart (#1558): there is an
interpretation in which quasi-realism's reading holds (every moral sentence minimally
but not robustly truth-apt), no one errs over robust aptness, and someone errs over
minimal aptness. A control that mixing the two senses fails, not a theory bundle. -/
def RobustExclusionMissesMinimalError : Prop :=
  ∃ (Accepts : Unit → Unit → Prop) (Moral MinimalTruthApt RobustlyTruthApt Holds : Unit → Prop),
    TruthCore.English.VanRoojen.QuasiRealistMinimalTruthAptReading Moral MinimalTruthApt
        RobustlyTruthApt ∧
      NoRobustMoralError Accepts Moral RobustlyTruthApt Holds ∧
      SomeMinimalMoralError Accepts Moral MinimalTruthApt Holds

end TruthCore.Metaethics
