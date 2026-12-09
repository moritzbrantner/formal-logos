module

public import TruthCore.Modal.FrameBoxCore
public import TruthCore.Causality.ModalSenseSupport
public import TruthCore.Isabelle.AFP.GoedelGod

/-!
# The frame box (NECESSARY_17)

`TruthCore.Modal.Frame` is the carrier of the Kripke vocabulary: a type of
worlds with an accessibility relation and nothing else. It is not a meaning of
"necessary". The meaning that the route's frame-to-schema premises use (the T,
4, B and 5 schemas of `ModalSenseSupport`) is the box of a frame: a
world-proposition is necessary at a world when it holds at every world
accessible from there. That operator is its own sense
declaration, `FrameNecessaryAt`, declared in the dependency-free module
`TruthCore.Modal.FrameBoxCore` (#2277) so that the Kripke truth definition and
Scott's raw box can be stated through it. This module records by `Iff.rfl` how
the existing vocabulary unfolds to it:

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
  the 4 schema premise likewise yields the 4 schema for `NecessaryAt`
  (`necessaryAt_4_of_ontic4SchemaValid`); these T and 4 instances, which
  instantiate the one-atom valuation with the existence of the fixed
  individual, are the relations between the two senses under the schemas
  (no argument passes through them from one sense to the other, #2408);
* the B and 5 schema premises yield the B and 5 schemas for the frame box of
  possible existence (the frame diamond of the same existence atom):
  `possibleExistence_B_of_onticBSchemaValid`,
  `possibleExistence_5_of_ontic5SchemaValid`. No `NecessaryAt` occurs in
  their conclusions: the outer box is NECESSARY_17 applied to a proposition
  that is not an existence atom, so they relate no two senses;
* the 17 → 2 relations of the B and 5 schema premises instantiate the
  valuation with the individual's absence instead: an individual absent at
  `w` is `NecessaryAt` at no world accessible from `w`
  (`necessaryAt_B_of_onticBSchemaValid`, the dual B form `◇□p → p`
  contraposed), and if it is `NecessaryAt` at some world accessible from `w`,
  its absence is excluded at every world accessible from `w`
  (`necessaryAt_5_of_ontic5SchemaValid`, `◇□p → □p` with the conclusion
  double-negated); neither uses excluded middle (#2277);
* Scott's raw `GoedelGod.Box` has the same value (`goedelBox_iff`); its body is
  stated as this box of the AFP world-proposition. The NECESSARY_8 and
  NECESSARY_10 senses name that declaration as the box of the Scott KB and
  Goedel 1970 embeddings; this declaration is the box of the deep-embedded
  Kripke semantics of `Modal.Kripke` over the route's frame.

No frame condition, inhabitedness or metaphysical reading of worlds is built
in. Analyst formulation, attribution deferred.
-/

@[expose] public section

namespace TruthCore.Modal.FrameBox

open TruthCore.Modal

universe u v

variable {World : Type u}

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
fixed individual. This is the relation between the two senses under the T
schema (result `FrameBoxSchemaRelations.tSchemaGivesNecessaryAtT`). -/
theorem necessaryAt_T_of_onticTSchemaValid {W B : Type}
    (o : TruthCore.German.Kant.CosmologicalInference.Ontic W B)
    (hT : TruthCore.Causality.ModalSenseSupport.OnticTSchemaValid o) (w : W) (x : B) :
    TruthCore.German.Kant.CosmologicalInference.NecessaryAt o w x → o.ExistsAt w x :=
  fun h => hT (fun v _ => o.ExistsAt v x) w h

/-- The route frame's 4 schema premise yields the 4 schema for Kant's de re
necessity: what is necessary at `w` is necessary at every world accessible
from `w`. The proof instantiates the one-atom valuation with the existence of
the fixed individual, as for T. -/
theorem necessaryAt_4_of_ontic4SchemaValid {W B : Type}
    (o : TruthCore.German.Kant.CosmologicalInference.Ontic W B)
    (h4 : TruthCore.Causality.ModalSenseSupport.Ontic4SchemaValid o) (w : W) (x : B) :
    TruthCore.German.Kant.CosmologicalInference.NecessaryAt o w x →
      FrameNecessaryAt o.frame
        (fun v => TruthCore.German.Kant.CosmologicalInference.NecessaryAt o v x) w :=
  fun h => h4 (fun v _ => o.ExistsAt v x) w h

/-- The route frame's B schema premise yields the B schema for the existence of
a fixed individual: if it exists at `w`, then at every world accessible from
`w` it possibly exists (some world accessible from there has it). Possible
existence is the frame diamond of the same existence atom, stated inline. No
`NecessaryAt` occurs: the outer box is the frame box (NECESSARY_17) of
possible existence, so this is no 17 → 2 passage. -/
theorem possibleExistence_B_of_onticBSchemaValid {W B : Type}
    (o : TruthCore.German.Kant.CosmologicalInference.Ontic W B)
    (hB : TruthCore.Causality.ModalSenseSupport.OnticBSchemaValid o) (w : W) (x : B) :
    o.ExistsAt w x →
      FrameNecessaryAt o.frame (fun v => ∃ u, o.frame.access v u ∧ o.ExistsAt u x) w :=
  fun h => hB (fun v _ => o.ExistsAt v x) w h

/-- The route frame's 5 schema premise yields the 5 schema for the existence of
a fixed individual: if it possibly exists at `w`, then at every world
accessible from `w` it possibly exists. No `NecessaryAt` occurs: the outer box
is the frame box (NECESSARY_17) of possible existence, so this is no 17 → 2
passage. -/
theorem possibleExistence_5_of_ontic5SchemaValid {W B : Type}
    (o : TruthCore.German.Kant.CosmologicalInference.Ontic W B)
    (h5 : TruthCore.Causality.ModalSenseSupport.Ontic5SchemaValid o) (w : W) (x : B) :
    (∃ u, o.frame.access w u ∧ o.ExistsAt u x) →
      FrameNecessaryAt o.frame (fun v => ∃ u, o.frame.access v u ∧ o.ExistsAt u x) w :=
  fun h => h5 (fun v _ => o.ExistsAt v x) w h

/-- The route frame's B schema premise yields the B schema for Kant's de re
necessity in its dual form `◇□p → p`, contraposed so that no excluded middle is
used: an individual absent at `w` is NECESSARY_2 (`NecessaryAt`) at no world
accessible from `w`. The proof instantiates the one-atom valuation with the
individual's absence. Unlike `possibleExistence_B_of_onticBSchemaValid`, the
conclusion states `NecessaryAt`: this is a 17 → 2 passage (#2277). -/
theorem necessaryAt_B_of_onticBSchemaValid {W B : Type}
    (o : TruthCore.German.Kant.CosmologicalInference.Ontic W B)
    (hB : TruthCore.Causality.ModalSenseSupport.OnticBSchemaValid o) (w : W) (x : B) :
    ¬ o.ExistsAt w x →
      ¬ ∃ v, o.frame.access w v ∧
        TruthCore.German.Kant.CosmologicalInference.NecessaryAt o v x := by
  rintro hAbs ⟨v, hwv, hNec⟩
  obtain ⟨u, hvu, hAbsU⟩ := hB (fun u _ => ¬ o.ExistsAt u x) w hAbs v hwv
  exact hAbsU (hNec u hvu)

/-- The route frame's 5 schema premise yields the 5 schema for Kant's de re
necessity in its form `◇□p → □p`, with the conclusion double-negated so that no
excluded middle is used: if the individual is NECESSARY_2 (`NecessaryAt`) at
some world accessible from `w`, then at every world accessible from `w` its
absence is excluded. The proof instantiates the one-atom valuation with the
individual's absence. The conclusion is the frame box (NECESSARY_17) of
non-absence and the antecedent states `NecessaryAt`: a 17 → 2 passage (#2277).
With excluded middle for existence the conclusion is `NecessaryAt o w x`. -/
theorem necessaryAt_5_of_ontic5SchemaValid {W B : Type}
    (o : TruthCore.German.Kant.CosmologicalInference.Ontic W B)
    (h5 : TruthCore.Causality.ModalSenseSupport.Ontic5SchemaValid o) (w : W) (x : B) :
    (∃ v, o.frame.access w v ∧
        TruthCore.German.Kant.CosmologicalInference.NecessaryAt o v x) →
      FrameNecessaryAt o.frame (fun u => ¬ ¬ o.ExistsAt u x) w := by
  rintro ⟨v, hwv, hNec⟩ u hwu hAbs
  obtain ⟨t, hvt, hAbsT⟩ := h5 (fun u _ => ¬ o.ExistsAt u x) w ⟨u, hwu, hAbs⟩ v hwv
  exact hAbsT (hNec t hvt)

/-! ## The four schema relations as statements (#2343)

Each statement is the conditional the corresponding lemma above proves: if
the schema premise holds of the frame box (NECESSARY_17) on `o`'s frame, then
NECESSARY_2 (`NecessaryAt`) obeys that schema's law. They are registered as
premise-free verified results: the sense fork declares the schema premises as
17 → 2 sense bridges to satisfy the one-sense rule, with no step passing
between the senses, and the premises' own types fix nothing about the
existence atom (`docs/corpus-model.md`, "What a premise bridge must say";
#2408). Each names both sense declarations: the antecedent states
`FrameNecessaryAt` (through `Valid`/`Holds`), the consequent states
`NecessaryAt`. Each proof instantiates the schema at an existence (or absence)
valuation, and `Control.SchemaRelationsStrict` (below) shows that each
consequent fails on a named finite frame, so it is not derivable without its
schema antecedent. -/

section SchemaRelations

open TruthCore.German.Kant.CosmologicalInference (Ontic NecessaryAt)
open TruthCore.Causality.ModalSenseSupport
  (OnticTSchemaValid Ontic4SchemaValid OnticBSchemaValid Ontic5SchemaValid)

/-- T: if the T schema of the frame box (NECESSARY_17) is valid on `o`'s
frame, every individual NECESSARY_2 at a world exists there. -/
def TSchemaGivesNecessaryAtT {W B : Type} (o : Ontic W B) : Prop :=
  OnticTSchemaValid o → ∀ (w : W) (x : B), NecessaryAt o w x → o.ExistsAt w x

/-- 4: if the 4 schema of the frame box (NECESSARY_17) is valid on `o`'s
frame, whatever is NECESSARY_2 at `w` is so at every world accessible from
`w`: its NECESSARY_2 is NECESSARY_17 at `w`. -/
def FourSchemaGivesNecessaryAt4 {W B : Type} (o : Ontic W B) : Prop :=
  Ontic4SchemaValid o → ∀ (w : W) (x : B),
    NecessaryAt o w x → FrameNecessaryAt o.frame (fun v => NecessaryAt o v x) w

/-- B: if the B schema of the frame box (NECESSARY_17) is valid on `o`'s
frame, an individual absent at `w` is NECESSARY_2 at no world accessible
from `w` (the dual B form, contraposed without excluded middle). -/
def BSchemaGivesNecessaryAtB {W B : Type} (o : Ontic W B) : Prop :=
  OnticBSchemaValid o → ∀ (w : W) (x : B),
    ¬ o.ExistsAt w x → ¬ ∃ v, o.frame.access w v ∧ NecessaryAt o v x

/-- 5: if the 5 schema of the frame box (NECESSARY_17) is valid on `o`'s
frame, an individual NECESSARY_2 at some world accessible from `w` has its
absence excluded at every world accessible from `w`, as a NECESSARY_17 claim
at `w` (the 5 form, double-negated without excluded middle). -/
def FiveSchemaGivesNecessaryAt5 {W B : Type} (o : Ontic W B) : Prop :=
  Ontic5SchemaValid o → ∀ (w : W) (x : B),
    (∃ v, o.frame.access w v ∧ NecessaryAt o v x) →
      FrameNecessaryAt o.frame (fun u => ¬ ¬ o.ExistsAt u x) w

end SchemaRelations

namespace Control

open TruthCore.German.Kant.CosmologicalInference (Ontic NecessaryAt)

/-- Two worlds, `false → true` only; one individual, existing at `true`
only. Neither reflexive nor symmetric. -/
def stepOntic : Ontic Bool Unit where
  frame := ⟨fun a b => a = false ∧ b = true⟩
  ExistsAt := fun v _ => v = true
  Causes := fun _ _ _ => False

/-- Three worlds for the chain and fork controls. A dedicated inductive keeps
the controls free of the `propext` that `Fin` numerals carry. -/
inductive Three : Type
  | zero
  | one
  | two

/-- Three worlds `zero → one → two` (no other edge); the individual exists at
`one` only. Not transitive. -/
def chainOntic : Ontic Three Unit where
  frame := ⟨fun a b => (a = .zero ∧ b = .one) ∨ (a = .one ∧ b = .two)⟩
  ExistsAt := fun v _ => v = .one
  Causes := fun _ _ _ => False

/-- Three worlds: `zero` accesses `one` and `two`, `two` accesses itself; the
individual exists at `two` only. Not Euclidean (`one` does not access `two`). -/
def forkOntic : Ontic Three Unit where
  frame := ⟨fun a b => (a = .zero ∧ (b = .one ∨ b = .two)) ∨ (a = .two ∧ b = .two)⟩
  ExistsAt := fun v _ => v = .two
  Causes := fun _ _ _ => False

/-- Each NECESSARY_2 law in the consequents above fails on a named finite
frame, so none is derivable without its schema antecedent (the relations
themselves are premise-free): T fails on the step frame (box-existent at
`false`, absent there), 4 on the chain (NECESSARY_2 at `zero`, not at `one`),
B on the step frame (absent at `false`, NECESSARY_2 at `true`, which `false`
accesses), and 5 on the three-world fork (NECESSARY_2 at `two`, absent at
`one`, both accessible from `zero`). -/
def SchemaRelationsStrict : Prop :=
  (NecessaryAt stepOntic false () ∧ ¬ stepOntic.ExistsAt false ()) ∧
  (NecessaryAt chainOntic .zero () ∧ ¬ NecessaryAt chainOntic .one () ∧
    chainOntic.frame.access .zero .one) ∧
  (¬ stepOntic.ExistsAt false () ∧ stepOntic.frame.access false true ∧
    NecessaryAt stepOntic true ()) ∧
  (forkOntic.frame.access .zero .two ∧ NecessaryAt forkOntic .two () ∧
    forkOntic.frame.access .zero .one ∧ ¬ forkOntic.ExistsAt .one ())

end Control

/-- Scott's raw box over a frame has the same value; the senses differ by the
embedding they are registered for, not by the operator. -/
theorem goedelBox_iff (frame : Frame World) (P : World → Prop) (w : World) :
    TruthCore.Isabelle.AFP.GoedelGod.Box frame P w ↔ FrameNecessaryAt frame P w :=
  Iff.rfl

end TruthCore.Modal.FrameBox
