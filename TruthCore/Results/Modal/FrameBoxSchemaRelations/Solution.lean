module

public import TruthCore.Modal.FrameBox

/-! The relations between the frame box (NECESSARY_17) and Kant's de re
necessity (NECESSARY_2) under the T, 4, B and 5 schema premises of the
necessary-being sense fork (#2343, from #2277). Each theorem is the
conditional the corresponding `TruthCore.Modal.FrameBox` lemma proves: if the
schema premise holds of the frame box on `o`'s frame, NECESSARY_2 obeys that
schema's law. The lemmas instantiate the one-atom valuation with the
existence (T, 4) or the absence (B, 5) of one fixed individual. The control
shows that each NECESSARY_2 law (the consequent of each relation) fails on a
named finite frame, so none is derivable without its schema antecedent; the
relations themselves are premise-free. Analyst formulation, attribution deferred. -/

@[expose] public section

namespace TruthCore.Results.Modal.FrameBoxSchemaRelations
open TruthCore.Modal.FrameBox
open TruthCore.German.Kant.CosmologicalInference (Ontic NecessaryAt)

/-- T: the T schema of the frame box makes NECESSARY_2 factive. -/
theorem tSchemaGivesNecessaryAtT {W B : Type} (o : Ontic W B) :
    TSchemaGivesNecessaryAtT o :=
  fun hT w x => necessaryAt_T_of_onticTSchemaValid o hT w x

/-- 4: the 4 schema of the frame box makes NECESSARY_2 at `w` NECESSARY_17
at `w`. -/
theorem fourSchemaGivesNecessaryAt4 {W B : Type} (o : Ontic W B) :
    FourSchemaGivesNecessaryAt4 o :=
  fun h4 w x => necessaryAt_4_of_ontic4SchemaValid o h4 w x

/-- B: under the B schema of the frame box, an individual absent at `w` is
NECESSARY_2 at no world accessible from `w`. -/
theorem bSchemaGivesNecessaryAtB {W B : Type} (o : Ontic W B) :
    BSchemaGivesNecessaryAtB o :=
  fun hB w x => necessaryAt_B_of_onticBSchemaValid o hB w x

/-- 5: under the 5 schema of the frame box, an individual NECESSARY_2 at some
world accessible from `w` has its absence excluded at every world accessible
from `w`. -/
theorem fiveSchemaGivesNecessaryAt5 {W B : Type} (o : Ontic W B) :
    FiveSchemaGivesNecessaryAt5 o :=
  fun h5 w x => necessaryAt_5_of_ontic5SchemaValid o h5 w x

/-- Each NECESSARY_2 law fails on an explicit finite frame. -/
theorem schemaRelationsStrict : Control.SchemaRelationsStrict := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro v h
    exact h.2
  · intro h
    cases h
  · intro v h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · cases h
  · intro h
    have h2 := h .two (Or.inr ⟨rfl, rfl⟩)
    cases h2
  · exact Or.inl ⟨rfl, rfl⟩
  · intro h
    cases h
  · exact ⟨rfl, rfl⟩
  · intro v h
    cases h.1
  · exact Or.inl ⟨rfl, Or.inr rfl⟩
  · intro v h
    rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · cases h
    · exact h
  · exact Or.inl ⟨rfl, Or.inl rfl⟩
  · intro h
    cases h

end TruthCore.Results.Modal.FrameBoxSchemaRelations
