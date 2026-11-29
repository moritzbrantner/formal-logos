module

public import TruthCore.Causality.ModalSenseSupport
public import TruthCore.Isabelle.AFP.GoedelGod

/-!
# The frame box (NECESSARY_17)

`TruthCore.Modal.Frame` is the carrier of the Kripke vocabulary: a type of
worlds with an accessibility relation and nothing else. It is not a meaning of
"necessary". The meaning that the route's frame-to-schema premises use (the T,
4, B and 5 schemas of `ModalSenseSupport`) is the box of a frame: a
world-proposition is necessary at a world when it holds at every world
accessible from there. This module names that operator as its own sense
declaration, `FrameNecessaryAt`, and records by `Iff.rfl` how the existing
vocabulary unfolds to it:

* the `box` clause of `Modal.Holds` is `FrameNecessaryAt` of the operand's
  truth set (`holds_box_iff`);
* Kant's de re `NecessaryAt` (NECESSARY_2) is `FrameNecessaryAt` of the
  existence of one fixed individual over the ontic frame
  (`necessaryAt_iff`), so NECESSARY_2 is the frame box restricted to
  existence atoms; the converse passage, from arbitrary propositions to
  existence, is not definitional and is never claimed here;
* the T schema premise of the route frame says exactly that the frame box is
  factive for every one-atom valuation (`onticTSchemaValid_iff`), and it
  yields the T schema for `NecessaryAt` (`necessaryAt_T_of_onticTSchemaValid`);
* Scott's raw `GoedelGod.Box` has the same value (`goedelBox_iff`). The
  NECESSARY_8 and NECESSARY_10 senses name that declaration as the box of the
  Scott KB and Goedel 1970 embeddings; this declaration is the box of the
  deep-embedded Kripke semantics of `Modal.Kripke` over the route's frame.

No frame condition, inhabitedness or metaphysical reading of worlds is built
in. Analyst formulation, attribution deferred.
-/

@[expose] public section

namespace TruthCore.Modal.FrameBox

open TruthCore.Modal

universe u v

variable {World : Type u}

/-- NECESSARY_17, the frame box: the world-proposition `P` is necessary at `w`
over `frame` when `P` holds at every world `frame`-accessible from `w`. A
world without successors makes every `P` necessary there (logic K); no frame
condition is assumed. -/
def FrameNecessaryAt (frame : Frame World) (P : World → Prop) (w : World) : Prop :=
  ∀ v, frame.access w v → P v

/-- The `box` clause of the Kripke truth definition is the frame box of the
operand's truth set. -/
theorem holds_box_iff {Atom : Type v} (frame : Frame World)
    (valuation : Valuation World Atom) (w : World) (φ : Formula Atom) :
    Holds frame valuation w (.box φ) ↔
      FrameNecessaryAt frame (fun v => Holds frame valuation v φ) w :=
  Iff.rfl

/-- Kant's de re necessity (NECESSARY_2) is the frame box of one fixed
individual's existence over the ontic frame. -/
theorem necessaryAt_iff {W E : Type}
    (m : TruthCore.German.Kant.CosmologicalInference.Ontic W E) (w : W) (x : E) :
    TruthCore.German.Kant.CosmologicalInference.NecessaryAt m w x ↔
      FrameNecessaryAt m.frame (fun v => m.ExistsAt v x) w :=
  Iff.rfl

/-- The route frame's T schema premise says that the frame box is factive for
every one-atom valuation at every world. -/
theorem onticTSchemaValid_iff {W B : Type}
    (o : TruthCore.German.Kant.CosmologicalInference.Ontic W B) :
    TruthCore.Causality.ModalSenseSupport.OnticTSchemaValid o ↔
      ∀ (valuation : Valuation W Unit) (w : W),
        FrameNecessaryAt o.frame (fun v => valuation v ()) w → valuation w () :=
  Iff.rfl

/-- The T schema premise about the frame box yields the T schema for Kant's
de re necessity: instantiate the one-atom valuation with the existence of the
fixed individual. This is the passage the 17 → 2 schema bridges carry. -/
theorem necessaryAt_T_of_onticTSchemaValid {W B : Type}
    (o : TruthCore.German.Kant.CosmologicalInference.Ontic W B)
    (hT : TruthCore.Causality.ModalSenseSupport.OnticTSchemaValid o) (w : W) (x : B) :
    TruthCore.German.Kant.CosmologicalInference.NecessaryAt o w x → o.ExistsAt w x :=
  fun h => hT (fun v _ => o.ExistsAt v x) w h

/-- Scott's raw box over a frame has the same value; the senses differ by the
embedding they are registered for, not by the operator. -/
theorem goedelBox_iff (frame : Frame World) (P : World → Prop) (w : World) :
    TruthCore.Isabelle.AFP.GoedelGod.Box frame P w ↔ FrameNecessaryAt frame P w :=
  Iff.rfl

end TruthCore.Modal.FrameBox
