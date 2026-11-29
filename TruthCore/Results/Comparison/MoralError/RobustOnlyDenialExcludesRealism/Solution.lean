module

public import TruthCore.Metaethics.RobustTruthAptnessAdapter
public import TruthCore.Logic.MetaethicsTruthAptRivalBoundary

@[expose] public section
namespace TruthCore.Results.Comparison.MoralError.RobustOnlyDenialExcludesRealism
open TruthCore.Metaethics
open TruthCore.English.VanRoojen
open TruthCore.Logic.MetaethicsTruthAptRivalBoundary

theorem robustOnlyDenialExcludesRealism {Sentence : Type} (Moral : Sentence → Prop)
    (R : RobustTruthAptness Sentence) (p : Sentence)
    (hDenial : NoMoralSentenceRobustlyTruthApt Moral R.RobustlyTruthApt)
    (hMoral : GeachMinorPremiseIsMoralReading Moral p) :
    NotRealistRobustTruthApt Moral R.RobustlyTruthApt := by
  intro hRealist
  exact hDenial p hMoral (hRealist p hMoral)

theorem conclusionWithoutDenial :
    ∃ (Moral : Bool → Prop) (R : RobustTruthAptness Bool) (p : Bool),
      GeachMinorPremiseIsMoralReading Moral p ∧
        NotRealistRobustTruthApt Moral R.RobustlyTruthApt ∧
        ¬ NoMoralSentenceRobustlyTruthApt Moral R.RobustlyTruthApt := by
  refine ⟨fun _ => True, ⟨fun b => b = true⟩, false, trivial, ?_, ?_⟩
  · intro hRealist
    exact Bool.false_ne_true (hRealist false trivial)
  · intro hDenial
    exact hDenial true trivial rfl

theorem witnessOmissionControl :
    ∃ (Moral : Unit → Prop) (R : RobustTruthAptness Unit),
      NoMoralSentenceRobustlyTruthApt Moral R.RobustlyTruthApt ∧
        ¬ NotRealistRobustTruthApt Moral R.RobustlyTruthApt := by
  refine ⟨fun _ => False, ⟨fun _ => False⟩, fun _ h => h.elim, ?_⟩
  intro hNot
  exact hNot fun _ h => h.elim

end TruthCore.Results.Comparison.MoralError.RobustOnlyDenialExcludesRealism
