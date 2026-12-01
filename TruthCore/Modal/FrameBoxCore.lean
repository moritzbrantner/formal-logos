module

/-!
# The Kripke frame and its box (NECESSARY_17), without dependencies

This module has no imports. It holds the two declarations the Kripke truth
definition (`TruthCore.Modal.Kripke`) and the raw box of the Scott and Goedel
embeddings (`TruthCore.Isabelle.AFP.GoedelGod.Box`) are stated with, so that
both can be written through the frame box itself (#2277):

* `TruthCore.Modal.Frame`, the carrier of the Kripke vocabulary: a type of
  worlds with an accessibility relation and nothing else. It is not a meaning
  of "necessary" (NECESSARY_11 was retired as `not_a_meaning`, #2242). It
  moved here unchanged from `TruthCore.Modal.Kripke`, which imports this
  module, so its fully qualified name and every importer are unchanged.
* `TruthCore.Modal.FrameBox.FrameNecessaryAt`, the frame box (NECESSARY_17):
  a world-proposition is necessary at a world when it holds at every world
  accessible from there. It moved here unchanged from
  `TruthCore.Modal.FrameBox`, under the same fully qualified name; the `Iff.rfl`
  relations to the existing vocabulary stay in that module.

No frame condition, inhabitedness or metaphysical reading of worlds is built
in. Analyst formulation, attribution deferred.
-/

@[expose] public section

universe u

namespace TruthCore.Modal

/-- A Kripke frame consists only of worlds and an accessibility relation. -/
structure Frame (World : Type u) where
  access : World → World → Prop

end TruthCore.Modal

namespace TruthCore.Modal.FrameBox

open TruthCore.Modal

variable {World : Type u}

/-- NECESSARY_17, the frame box: the world-proposition `P` is necessary at `w`
over `frame` when `P` holds at every world `frame`-accessible from `w`. A
world without successors makes every `P` necessary there (logic K); no frame
condition is assumed.

It is reducible and a simp lemma so that proofs about the Kripke truth
definition and the raw Scott box, both stated through it (#2277), see the
same universally quantified clause as before. State new declarations with
`FrameNecessaryAt` (or `Box`/`Holds`), not with the unfolded clause that simp
normal forms display: the sense checks see the constant, not the clause. -/
@[reducible, simp]
def FrameNecessaryAt (frame : Frame World) (P : World → Prop) (w : World) : Prop :=
  ∀ v, frame.access w v → P v

end TruthCore.Modal.FrameBox
