module

public import TruthCore.Modal.FrameBoxCore

/-!
# Kripke semantics for propositional modal logic

Part of the TruthLogic library (Mathlib-free tier: this module imports only
`TruthCore.Modal.FrameBoxCore`, and its declarations use no axioms apart from the
constructor `injEq` lemmas Lean generates for `Formula`).

* `Formula Atom`: the language, with `atom`, `falsum`, `imp`, `box` and
  `diamond` primitive; `Formula.neg` and `Formula.conj` are defined from
  `imp` and `falsum` (so `Holds (conj φ ψ)` is the classical encoding, not
  `Holds φ ∧ Holds ψ` constructively).
* `Valuation`, `Holds` (truth at a world of a `Frame`; the `box` clause is
  `FrameBox.FrameNecessaryAt`) and `Valid` (truth at every world under every
  valuation).
* The frame conditions `Serial`, `Reflexive`, `Symmetric`, `Transitive` and
  `Euclidean`, the validity of the axioms K, T, D, B, 4 and 5 on the matching
  frames, and the implications between the conditions.

The frame conditions are stated on `Frame` by hand rather than with Mathlib's
relation classes: this tier must stay free of Mathlib, so that results built on
it stay zero-axiom, and Mathlib has no Euclidean or serial relation class.
Bridges to Mathlib's notions belong in a Mathlib-tier module, as
`TruthCore.Modal.GraphBridge` does for digraphs, quivers and `Relation`.
-/

@[expose] public section

universe u v

namespace TruthCore.Modal

/-- A small propositional modal language for the modal-logic MVP. -/
inductive Formula (Atom : Type v) where
  | atom : Atom → Formula Atom
  | falsum : Formula Atom
  | imp : Formula Atom → Formula Atom → Formula Atom
  | box : Formula Atom → Formula Atom
  | diamond : Formula Atom → Formula Atom
  deriving Repr, DecidableEq

namespace Formula

variable {Atom : Type v}

/-- Classical negation encoded with implication and falsity. -/
def neg (φ : Formula Atom) : Formula Atom := .imp φ .falsum

/-- Conjunction, used only as a convenient derived connective in examples. -/
def conj (φ ψ : Formula Atom) : Formula Atom := neg (.imp φ (neg ψ))

end Formula

-- `Frame`, the carrier of this vocabulary, is declared in
-- `TruthCore.Modal.FrameBoxCore` (imported above) beside the frame box.

/-- Atomic truth assignments are intentionally separate from the frame. -/
abbrev Valuation (World : Type u) (Atom : Type v) := World → Atom → Prop

variable {World : Type u} {Atom : Type v}

/-- Truth of a modal formula at one world in one Kripke model. The `box`
clause is the frame box (NECESSARY_17, `FrameBox.FrameNecessaryAt`) of the
operand's truth set; it unfolds to "the operand holds at every accessible
world" (`FrameBox.holds_box_iff`, `Iff.rfl`). -/
def Holds (frame : Frame World) (valuation : Valuation World Atom) (world : World) : Formula Atom → Prop
  | .atom atom => valuation world atom
  | .falsum => False
  | .imp φ ψ => Holds frame valuation world φ → Holds frame valuation world ψ
  | .box φ => FrameBox.FrameNecessaryAt frame (fun next => Holds frame valuation next φ) world
  | .diamond φ => ∃ next, frame.access world next ∧ Holds frame valuation next φ

/-- Frame validity quantifies over every valuation and every world. -/
def Valid (frame : Frame World) (formula : Formula Atom) : Prop :=
  ∀ valuation world, Holds frame valuation world formula

/-- Every world accesses at least one world. -/
def Serial (frame : Frame World) : Prop :=
  ∀ world, ∃ next, frame.access world next

/-- Every world accesses itself. -/
def Reflexive (frame : Frame World) : Prop :=
  ∀ world, frame.access world world

/-- Accessibility can be traversed in either direction. -/
def Symmetric (frame : Frame World) : Prop :=
  ∀ world next, frame.access world next → frame.access next world

/-- Two accessibility steps can be collapsed to one. -/
def Transitive (frame : Frame World) : Prop :=
  ∀ world middle next,
    frame.access world middle → frame.access middle next → frame.access world next

/-- Worlds accessible from a common origin access one another. -/
def Euclidean (frame : Frame World) : Prop :=
  ∀ world left right,
    frame.access world left → frame.access world right → frame.access left right

/-- K is valid on every Kripke frame. -/
theorem axiomK_valid (frame : Frame World) (φ ψ : Formula Atom) :
    Valid frame (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ))) := by
  intro valuation world hImp hPhi next hAccess
  exact hImp next hAccess (hPhi next hAccess)

/-- T (called M in the SEP modal-logic map) is valid on reflexive frames. -/
theorem axiomT_valid (frame : Frame World) (hReflexive : Reflexive frame) (φ : Formula Atom) :
    Valid frame (.imp (.box φ) φ) := by
  intro valuation world hBox
  exact hBox world (hReflexive world)

/-- D is valid on serial frames. -/
theorem axiomD_valid (frame : Frame World) (hSerial : Serial frame) (φ : Formula Atom) :
    Valid frame (.imp (.box φ) (.diamond φ)) := by
  intro valuation world hBox
  obtain ⟨next, hAccess⟩ := hSerial world
  exact ⟨next, hAccess, hBox next hAccess⟩

/-- B is valid on symmetric frames. -/
theorem axiomB_valid (frame : Frame World) (hSymmetric : Symmetric frame) (φ : Formula Atom) :
    Valid frame (.imp φ (.box (.diamond φ))) := by
  intro valuation world hPhi next hAccess
  exact ⟨world, hSymmetric world next hAccess, hPhi⟩

/-- 4 is valid on transitive frames. -/
theorem axiom4_valid (frame : Frame World) (hTransitive : Transitive frame) (φ : Formula Atom) :
    Valid frame (.imp (.box φ) (.box (.box φ))) := by
  intro valuation world hBox middle hWorldMiddle next hMiddleNext
  exact hBox next (hTransitive world middle next hWorldMiddle hMiddleNext)

/-- 5 is valid on Euclidean frames. -/
theorem axiom5_valid (frame : Frame World) (hEuclidean : Euclidean frame) (φ : Formula Atom) :
    Valid frame (.imp (.diamond φ) (.box (.diamond φ))) := by
  intro valuation world hPossible left hWorldLeft
  obtain ⟨right, hWorldRight, hPhi⟩ := hPossible
  exact ⟨right, hEuclidean world left right hWorldLeft hWorldRight, hPhi⟩

/-- Reflexivity already guarantees seriality, explaining the familiar T ⇒ D collapse. -/
theorem reflexive_implies_serial (frame : Frame World) (hReflexive : Reflexive frame) :
    Serial frame := by
  intro world
  exact ⟨world, hReflexive world⟩

/-- Reflexivity plus Euclideanness forces symmetry. -/
theorem reflexive_euclidean_implies_symmetric
    (frame : Frame World)
    (hReflexive : Reflexive frame)
    (hEuclidean : Euclidean frame) :
    Symmetric frame := by
  intro world next hAccess
  exact hEuclidean world next world hAccess (hReflexive world)

/-- Reflexivity plus Euclideanness also forces transitivity. -/
theorem reflexive_euclidean_implies_transitive
    (frame : Frame World)
    (hReflexive : Reflexive frame)
    (hEuclidean : Euclidean frame) :
    Transitive frame := by
  have hSymmetric := reflexive_euclidean_implies_symmetric frame hReflexive hEuclidean
  intro world middle next hWorldMiddle hMiddleNext
  exact hEuclidean middle world next (hSymmetric world middle hWorldMiddle) hMiddleNext

/-- Seriality, symmetry and transitivity force reflexivity, so D + B + 4 ⇒ T. -/
theorem serial_symmetric_transitive_implies_reflexive
    (frame : Frame World)
    (hSerial : Serial frame)
    (hSymmetric : Symmetric frame)
    (hTransitive : Transitive frame) :
    Reflexive frame := by
  intro world
  obtain ⟨next, hAccess⟩ := hSerial world
  exact hTransitive world next world hAccess (hSymmetric world next hAccess)

/-- Symmetry plus transitivity forces Euclideanness. -/
theorem symmetric_transitive_implies_euclidean
    (frame : Frame World)
    (hSymmetric : Symmetric frame)
    (hTransitive : Transitive frame) :
    Euclidean frame := by
  intro world left right hWorldLeft hWorldRight
  exact hTransitive left world right (hSymmetric world left hWorldLeft) hWorldRight

/-- Symmetry plus Euclideanness forces transitivity. -/
theorem symmetric_euclidean_implies_transitive
    (frame : Frame World)
    (hSymmetric : Symmetric frame)
    (hEuclidean : Euclidean frame) :
    Transitive frame := by
  intro world middle next hWorldMiddle hMiddleNext
  exact hEuclidean middle world next (hSymmetric world middle hWorldMiddle) hMiddleNext

end TruthCore.Modal
