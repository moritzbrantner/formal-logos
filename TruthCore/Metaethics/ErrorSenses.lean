module

public import TruthCore.Metaethics.Questions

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

end TruthCore.Metaethics
