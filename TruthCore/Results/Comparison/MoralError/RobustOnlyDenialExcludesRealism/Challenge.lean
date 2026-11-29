import TruthCore.Metaethics.RobustTruthAptnessAdapter
import TruthCore.Logic.MetaethicsTruthAptRivalBoundary

namespace TruthCore.Results.Comparison.MoralError.RobustOnlyDenialExcludesRealism
open TruthCore.Metaethics
open TruthCore.English.VanRoojen
open TruthCore.Logic.MetaethicsTruthAptRivalBoundary

/-- TRUTH_APT_4 throughout (#2246): robust aptness is the field of a frame
`R : RobustTruthAptness Sentence`. The robust-only reading of O'Connor's denial (no
moral sentence is robustly truth-apt) and one moral sentence exclude realism's robust
answer (every moral sentence is robustly truth-apt). An incompatibility diagnostic:
it shows that the two readings cannot both hold once a moral sentence exists. -/
theorem robustOnlyDenialExcludesRealism {Sentence : Type} (Moral : Sentence → Prop)
    (R : RobustTruthAptness Sentence) (p : Sentence)
    (hDenial : NoMoralSentenceRobustlyTruthApt Moral R.RobustlyTruthApt)
    (hMoral : GeachMinorPremiseIsMoralReading Moral p) :
    NotRealistRobustTruthApt Moral R.RobustlyTruthApt := by
  sorry

/-- Re-presentation probe (#2190): the premises are strictly stronger than the
conclusion at fixed `Moral` and `R`. Two moral sentences, one robustly apt and one
not: realism's robust answer fails, so the conclusion holds with the moral witness,
while the robust-only denial is false. So the result does not restate its conclusion. -/
theorem conclusionWithoutDenial :
    ∃ (Moral : Bool → Prop) (R : RobustTruthAptness Bool) (p : Bool),
      GeachMinorPremiseIsMoralReading Moral p ∧
        NotRealistRobustTruthApt Moral R.RobustlyTruthApt ∧
        ¬ NoMoralSentenceRobustlyTruthApt Moral R.RobustlyTruthApt := by
  sorry

/-- Omission control for the moral witness: on an empty moral scope the robust-only
denial and realism's robust answer both hold, so the exclusion needs the witness. -/
theorem witnessOmissionControl :
    ∃ (Moral : Unit → Prop) (R : RobustTruthAptness Unit),
      NoMoralSentenceRobustlyTruthApt Moral R.RobustlyTruthApt ∧
        ¬ NotRealistRobustTruthApt Moral R.RobustlyTruthApt := by
  sorry

end TruthCore.Results.Comparison.MoralError.RobustOnlyDenialExcludesRealism
