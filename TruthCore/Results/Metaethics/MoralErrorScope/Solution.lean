module

public import TruthCore.Metaethics.MoralErrorScope
public import TruthCore.Results.Comparison.MoralError.EmotivismExcludesMoralError.Solution

@[expose] public section
namespace TruthCore.Results.Metaethics.MoralErrorScope
open TruthCore.Metaethics.MoralErrorScope
open TruthCore.Comparison.MoralError

theorem controls : Controls := by
  have robust : ∀ s, RobustDenial s → NoRobustError s := by
    intro s h
    exact TruthCore.Results.Comparison.MoralError.EmotivismExcludesMoralError.emotivismExcludesMoralError
      s.Accepts s.Moral s.RobustlyTruthApt s.Holds h
  have minimal : ∀ s, MinimalDenial s → NoMinimalError s := by
    intro s h
    exact TruthCore.Results.Comparison.MoralError.EmotivismExcludesMoralError.emotivismExcludesMoralError
      s.Accepts s.Moral s.MinimallyTruthApt s.Holds h
  have hrd : RobustDenial (profile true false) := by
    intro _ _ h
    cases h
  have herr : MoralErrorOccurs (profile true false) :=
    ⟨(), (), trivial, trivial, rfl, id⟩
  have hmd : MinimalDenial (profile false false) := by
    intro _ _ h
    cases h
  exact ⟨robust, minimal,
    ⟨(by intro _ _; exact ⟨rfl, by intro h; cases h⟩), hrd,
      robust _ hrd, herr, (by intro h; exact h () () trivial ⟨trivial, rfl, id⟩)⟩,
    ⟨hmd, hrd, minimal _ hmd⟩⟩
end TruthCore.Results.Metaethics.MoralErrorScope
