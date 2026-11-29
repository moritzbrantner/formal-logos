import TruthCore.English.VanRoojen.MoralCognitivism
import TruthCore.English.OConnor.Metaethics
import TruthCore.Metaethics.ErrorSenses

namespace TruthCore.Results.Comparison.MoralError.MoralErrorSenses
open TruthCore.English.VanRoojen
open TruthCore.English.OConnor
open TruthCore.Metaethics

/-- Q-MORAL-ERROR, robust reading (#1558): error taken over robust truth-aptness. Since
quasi-realism makes no moral sentence robustly truth-apt, no one errs robustly about a
moral matter. The minimal aptness the reading also grants is not used. -/
theorem quasiRealismExcludesRobustMoralError {Agent Sentence : Type}
    (Accepts : Agent → Sentence → Prop) (Moral TruthApt RobustlyTruthApt Holds : Sentence → Prop)
    (hQuasiRealism : QuasiRealistMinimalTruthAptReading Moral TruthApt RobustlyTruthApt) :
    NoRobustMoralError Accepts Moral RobustlyTruthApt Holds := by
  sorry

/-- Q-MORAL-DISAGREEMENT, robust reading (#1558): no two people genuinely contradict each
other about a moral sentence when contradiction is taken over robust truth-aptness. -/
theorem quasiRealismExcludesRobustGenuineContradiction {Agent Sentence : Type}
    (Accepts Rejects : Agent → Sentence → Prop) (Moral TruthApt RobustlyTruthApt : Sentence → Prop)
    (hQuasiRealism : QuasiRealistMinimalTruthAptReading Moral TruthApt RobustlyTruthApt) :
    NoRobustGenuineMoralContradiction Accepts Rejects Moral RobustlyTruthApt := by
  sorry

/-- Re-presentation probe for the error result (#2190): with the minimal predicate
existentially closed, the premise holds exactly when the conclusion holds for every
acceptance and truth assignment. Acceptance and truth are not free selectors (the world
fixes them), and at fixed acceptance and truth the conclusion is strictly weaker than the
premise: a robustly apt moral sentence that no one wrongly accepts satisfies the
conclusion and falsifies the premise. So the result does not restate its conclusion; its
content is the definition of error applied to the robust predicate, as in
EMOTIVISM-EXCLUDES-MORAL-ERROR. -/
theorem errorProbe {Sentence : Type} (Moral RobustlyTruthApt : Sentence → Prop) :
    (∃ TruthApt : Sentence → Prop,
        QuasiRealistMinimalTruthAptReading Moral TruthApt RobustlyTruthApt) ↔
      ∀ (Agent : Type) (Accepts : Agent → Sentence → Prop) (Holds : Sentence → Prop),
        NoRobustMoralError Accepts Moral RobustlyTruthApt Holds := by
  sorry

/-- The robust and minimal error questions come apart (premise-free control, #1558):
one quasi-realist interpretation (one person and one moral sentence, minimally but not
robustly truth-apt, not true, accepted; the model of QUASI-REALISM-ADMITS-MORAL-ERROR)
has no robust error and has a minimal one. -/
theorem robustExclusionMissesMinimalError : RobustExclusionMissesMinimalError := by
  sorry

/-- Q-MORAL-ERROR, robust reading, O'Connor's column (#1558): his emotivism denies every
moral sentence aptitude for truth (TRUTH_APT_1); with the open bridge that robust aptness
is a kind of aptitude, no moral sentence is robustly truth-apt, so no one errs robustly
about a moral matter. -/
theorem emotivismExcludesRobustMoralError {Agent Sentence : Type}
    (Accepts : Agent → Sentence → Prop) (Moral TruthApt RobustlyTruthApt Holds : Sentence → Prop)
    (hEmotivism : MoralStatementsLackTruthValueReading Moral TruthApt)
    (hBridge : RobustAptnessIsAptitude RobustlyTruthApt TruthApt) :
    NoRobustMoralError Accepts Moral RobustlyTruthApt Holds := by
  sorry

/-- Q-MORAL-DISAGREEMENT, robust reading, O'Connor's column (#1558). -/
theorem emotivismExcludesRobustGenuineContradiction {Agent Sentence : Type}
    (Accepts Rejects : Agent → Sentence → Prop) (Moral TruthApt RobustlyTruthApt : Sentence → Prop)
    (hEmotivism : MoralStatementsLackTruthValueReading Moral TruthApt)
    (hBridge : RobustAptnessIsAptitude RobustlyTruthApt TruthApt) :
    NoRobustGenuineMoralContradiction Accepts Rejects Moral RobustlyTruthApt := by
  sorry

/-- Omission control for the bridge (non-triviality, #1376): without it, a moral sentence
can lack O'Connor's aptitude and still be robustly truth-apt, and then an accepted, untrue
one is a robust error. So the robust exclusion does not follow from emotivism alone. -/
theorem bridgeOmissionControl :
    ∃ (Accepts : Unit → Unit → Prop) (Moral TruthApt RobustlyTruthApt Holds : Unit → Prop),
      MoralStatementsLackTruthValueReading Moral TruthApt ∧
        ¬ RobustAptnessIsAptitude RobustlyTruthApt TruthApt ∧
        ¬ NoRobustMoralError Accepts Moral RobustlyTruthApt Holds := by
  sorry

/-- Q-ROBUST-TRUTH, O'Connor's column, and the robust-only reading of his denial (#1558):
from his denial of truth value (aptitude, TRUTH_APT_1) and the open bridge that a
robustly truth-apt sentence can be true or false, no moral sentence is robustly
truth-apt. -/
theorem emotivismDeniesRobustAptness {Sentence : Type}
    (Moral TruthApt RobustlyTruthApt : Sentence → Prop)
    (hEmotivism : MoralStatementsLackTruthValueReading Moral TruthApt)
    (hBridge : RobustAptnessIsAptitude RobustlyTruthApt TruthApt) :
    NoMoralSentenceRobustlyTruthApt Moral RobustlyTruthApt := by
  sorry

/-- The any-sense reading of O'Connor's denial (#1558) follows from his denial of truth
value with both open bridges: robust and minimal aptness are each a kind of aptitude. -/
theorem emotivismDeniesAptnessInAnySense {Sentence : Type}
    (Moral TruthApt RobustlyTruthApt MinimalTruthApt : Sentence → Prop)
    (hEmotivism : MoralStatementsLackTruthValueReading Moral TruthApt)
    (hRobust : RobustAptnessIsAptitude RobustlyTruthApt TruthApt)
    (hMinimal : MinimalAptnessIsAptitude MinimalTruthApt TruthApt) :
    NoMoralSentenceTruthAptInAnySense Moral RobustlyTruthApt MinimalTruthApt := by
  sorry

/-- Omission control for the minimal bridge (non-triviality, #1376): without it, a moral
sentence can lack aptitude and still be minimally truth-apt, so the any-sense reading
fails while O'Connor's statement and the robust bridge hold. -/
theorem minimalBridgeOmissionControl :
    ∃ (Moral TruthApt RobustlyTruthApt MinimalTruthApt : Unit → Prop),
      MoralStatementsLackTruthValueReading Moral TruthApt ∧
        RobustAptnessIsAptitude RobustlyTruthApt TruthApt ∧
        ¬ MinimalAptnessIsAptitude MinimalTruthApt TruthApt ∧
        ¬ NoMoralSentenceTruthAptInAnySense Moral RobustlyTruthApt MinimalTruthApt := by
  sorry

/-- Strength order of the fork (#1017): the any-sense reading entails the robust-only
reading. -/
theorem anySenseStrengthensRobustOnly {Sentence : Type}
    (Moral RobustlyTruthApt MinimalTruthApt : Sentence → Prop)
    (hAnySense : NoMoralSentenceTruthAptInAnySense Moral RobustlyTruthApt MinimalTruthApt) :
    NoMoralSentenceRobustlyTruthApt Moral RobustlyTruthApt := by
  sorry

end TruthCore.Results.Comparison.MoralError.MoralErrorSenses
