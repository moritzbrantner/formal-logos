import TruthCore.English.VanRoojen.MoralCognitivism
import TruthCore.Metaethics.ErrorSenses

namespace TruthCore.Results.Comparison.MoralError.MoralErrorSenses
open TruthCore.English.VanRoojen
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

/-- Re-presentation probe for the error result (#2190): with the minimal predicate, the
agents and acceptance left free, the premise holds exactly when the conclusion holds for
every acceptance and truth assignment; both say that no moral sentence is robustly
truth-apt. The derivation's content is the definition of error applied to the robust
predicate, as in EMOTIVISM-EXCLUDES-MORAL-ERROR. -/
theorem errorProbe {Sentence : Type} (Moral RobustlyTruthApt : Sentence → Prop) :
    (∃ TruthApt : Sentence → Prop,
        QuasiRealistMinimalTruthAptReading Moral TruthApt RobustlyTruthApt) ↔
      ∀ (Agent : Type) (Accepts : Agent → Sentence → Prop) (Holds : Sentence → Prop),
        NoRobustMoralError Accepts Moral RobustlyTruthApt Holds := by
  sorry

/-- Control: the robust exclusion does not reach error over the minimal predicate. A
quasi-realist interpretation in which an accepted moral sentence is minimally but not
robustly truth-apt and not true is an error in the minimal sense. -/
theorem minimalErrorControl :
    ∃ (Accepts : Unit → Unit → Prop) (Moral TruthApt RobustlyTruthApt Holds : Unit → Prop),
      QuasiRealistMinimalTruthAptReading Moral TruthApt RobustlyTruthApt ∧
        NoRobustMoralError Accepts Moral RobustlyTruthApt Holds ∧
        SomeMinimalMoralError Accepts Moral TruthApt Holds := by
  sorry

end TruthCore.Results.Comparison.MoralError.MoralErrorSenses
