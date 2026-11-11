module
public import TruthCore.Greek.Aristotle.Physics.BookVII.ExternalModesAudit
@[expose] public section
namespace TruthCore.Results.Aristotle.Physics.ExternalModesAudit
open TruthCore.Greek.Aristotle.Physics.ExternalModesAudit

theorem controls : Controls := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact Or.inl True.intro
  · intro h
    exact (h True.intro).2.1
  · intro h
    exact h.2.1
  · intro h
    exact h.1 True.intro
  · refine ⟨?_, ?_⟩
    · intro _
      exact Or.inl True.intro
    · exact ⟨fun _ => True.intro, fun h => False.elim h,
        fun h => False.elim h, fun h => False.elim h⟩
end TruthCore.Results.Aristotle.Physics.ExternalModesAudit
