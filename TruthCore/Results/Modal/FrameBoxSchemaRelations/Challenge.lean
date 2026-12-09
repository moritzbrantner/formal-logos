import TruthCore.Modal.FrameBox

/-! The relations between the frame box (NECESSARY_17) and Kant's de re
necessity (NECESSARY_2) that the T, 4, B and 5 schema premises of the
necessary-being sense fork carry (#2343, from #2277). Each theorem is the
conditional the corresponding `TruthCore.Modal.FrameBox` lemma proves: if the
schema premise holds of the frame box on `o`'s frame, NECESSARY_2 obeys that
schema's law. The lemmas instantiate the one-atom valuation with the
existence (T, 4) or the absence (B, 5) of one fixed individual. The control
shows that each NECESSARY_2 law fails on some frame, so none holds without
its schema premise. Analyst formulation, attribution deferred. -/

namespace TruthCore.Results.Modal.FrameBoxSchemaRelations
open TruthCore.Modal.FrameBox
open TruthCore.German.Kant.CosmologicalInference (Ontic NecessaryAt)

/-- T: the T schema of the frame box makes NECESSARY_2 factive. -/
theorem tSchemaGivesNecessaryAtT {W B : Type} (o : Ontic W B) :
    TSchemaGivesNecessaryAtT o := by
  sorry

/-- 4: the 4 schema of the frame box makes NECESSARY_2 at `w` NECESSARY_17
at `w`. -/
theorem fourSchemaGivesNecessaryAt4 {W B : Type} (o : Ontic W B) :
    FourSchemaGivesNecessaryAt4 o := by
  sorry

/-- B: under the B schema of the frame box, an individual absent at `w` is
NECESSARY_2 at no world accessible from `w`. -/
theorem bSchemaGivesNecessaryAtB {W B : Type} (o : Ontic W B) :
    BSchemaGivesNecessaryAtB o := by
  sorry

/-- 5: under the 5 schema of the frame box, an individual NECESSARY_2 at some
world accessible from `w` has its absence excluded at every world accessible
from `w`. -/
theorem fiveSchemaGivesNecessaryAt5 {W B : Type} (o : Ontic W B) :
    FiveSchemaGivesNecessaryAt5 o := by
  sorry

/-- Each NECESSARY_2 law fails on an explicit finite frame. -/
theorem schemaRelationsStrict : Control.SchemaRelationsStrict := by
  sorry

end TruthCore.Results.Modal.FrameBoxSchemaRelations
