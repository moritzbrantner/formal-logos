module

public import TruthCore.Modal.MirrorPowers
public import TruthCore.Causality.GivingChoice

/-!
# Transport of choices for CPT outcome classes

Analyst formulation for #2145. A fixed world interpretation assigns a world to
each history through a moment, with the actual base history mapping to the
actual world. Available choices are the cells with an available representative.
The transport of a guaranteeing choice concerns every history in one target
cell. Its causal interpretation as an outcome power is a further premise.
-/

@[expose] public section

namespace TruthCore.Modal.MirrorChoiceTransport

open TruthCore.Modal.STIT
open TruthCore.Modal.DeonticFutureBoundary (Can)
open TruthCore.Modal.MirrorCollapse (CPTConjugation)
open TruthCore.Modal.MirrorPowers (ActualDescriptionPoweredAt DescribedLike)

variable {M H A W B D : Type} {F : BranchingFrame M H A} {m : M}

/-- The chosen target cell lies in the image of the source cell. A map can
send every source member into the target cell and still miss a target member. -/
def CellBack (a : A) (σ : F.Through m → F.Through m)
    (source target : F.Through m) : Prop :=
  ∀ j, (F.choice m a).r target j →
    ∃ i, (F.choice m a).r source i ∧ σ i = j

section PowerInterpretation

variable {C : BranchingFrame M H B} {n : M}

/-- An actual-class outcome power has an available guaranteeing choice for the
same being. This interpretation can fail for a power that merely initiates an
operation with the outcome among several possible effects. -/
def ActualPowerHasGuaranteeingChoice (world : C.Through n → W)
    (available : TruthCore.Modal.Frame (C.Through n)) (g : B) (h : C.Through n)
    (PowerFor : W → B → (W → Prop) → Prop) (desc : W → D) : Prop :=
  ActualDescriptionPoweredAt PowerFor desc (world h) g →
    CanEnsure available g h (fun k => DescribedLike desc (world h) (world k))

/-- If the actual description can be guaranteed, some available source cell
guaranteeing it has an available target cell covered by the image of that
source cell. Coverage is local and a target representative need not be the
image of the source representative. -/
def ActualClassHasCoveredTarget (world : C.Through n → W)
    (available : TruthCore.Modal.Frame (C.Through n)) (g : B) (h : C.Through n)
    (desc : W → D) (σ : C.Through n → C.Through n) : Prop :=
  CanEnsure available g h (fun k => DescribedLike desc (world h) (world k)) →
    ∃ source target, available.access h source ∧
      Cstit g source (fun k => DescribedLike desc (world h) (world k)) ∧
      available.access h target ∧ CellBack g σ source target

/-- History-level transport takes any realization of the actual description to
a history with the CPT-image description. This concerns the outcomes of a
specified map. Availability and cell coverage enter separately. -/
def CPTDescriptionTracksTransport (world : C.Through n → W) (h : C.Through n)
    (desc : W → D) (τ : CPTConjugation W) (σ : C.Through n → C.Through n) : Prop :=
  ∀ k, DescribedLike desc (world h) (world k) →
    DescribedLike desc (τ.image (world h)) (world (σ k))

/-- For the fixed CPT class, a feasible guarantee by this being represents a
productive power of that same being. This is stronger than the fact that the
outcome is guaranteed on a cell, which may hold independently of what the
being's act produces. -/
def CPTGuaranteeingChoiceIsPower (world : C.Through n → W)
    (available : TruthCore.Modal.Frame (C.Through n)) (g : B) (h : C.Through n)
    (PowerFor : W → B → (W → Prop) → Prop) (desc : W → D) (τ : CPTConjugation W) : Prop :=
  CanEnsure available g h (fun k => DescribedLike desc (τ.image (world h)) (world k)) →
    PowerFor (world h) g (DescribedLike desc (τ.image (world h)))

end PowerInterpretation

namespace Control

/-- The extra continuation joins the alternative cell exactly in the omission
assignment. The remaining cell assignments and actual/target outcomes agree. -/
inductive Hist
  | source | target | otherSource | otherTarget | extra
  deriving DecidableEq

def mirror : Hist → Hist
  | .source => .target
  | .target => .source
  | .otherSource => .otherTarget
  | .otherTarget => .otherSource
  | .extra => .extra

def classify (omits : Bool) : Hist → Nat
  | .source => 0
  | .target => 1
  | .otherSource => 2
  | .otherTarget => 3
  | .extra => if omits then 1 else 3

def frame (omits : Bool) : BranchingFrame Unit Hist Unit where
  traverses _ _ := True
  choice _ _ := Setoid.ker fun h => classify omits h.val

abbrev Through (omits : Bool) := (frame omits).Through ()

def here (omits : Bool) (k : Hist) : Through omits := ⟨k, trivial⟩

def swap (omits : Bool) (k : Through omits) : Through omits :=
  here omits (mirror k.val)

def p {omits : Bool} (k : Through omits) : Prop := k.val = .source

def q {omits : Bool} (k : Through omits) : Prop := k.val = .target

/-- All assignments except the extra history's cell are shared. Its move
preserves the existential target outcome and breaks every covering target
cell. The positive assignment also shows the local test can succeed while
coverage fails at a different source/target pair. -/
def TransportBoundary : Prop :=
  (∀ omits,
    (∀ k, swap omits (swap omits k) = k) ∧
    CanEnsure (historical (frame omits) ()) () (here omits .source) p ∧
    (∀ k : Through omits, p k ↔ q (swap omits k)) ∧
    (∀ k : Through omits,
      ((frame omits).choice () ()).r (here omits .source) k →
      ((frame omits).choice () ()).r (here omits .target) (swap omits k)) ∧
    Can (historical (frame omits) ()) (here omits .source) q) ∧
  CellBack () (swap false) (here false .source) (here false .target) ∧
  ¬ CellBack () (swap false) (here false .otherSource) (here false .otherTarget) ∧
  CanEnsure (historical (frame false) ()) () (here false .source) q ∧
  ActualClassHasCoveredTarget Subtype.val (historical (frame false) ()) ()
    (here false .source) id (swap false) ∧
  ¬ ActualClassHasCoveredTarget Subtype.val (historical (frame true) ()) ()
    (here true .source) id (swap true) ∧
  ¬ CanEnsure (historical (frame true) ()) () (here true .source) q

end Control

end TruthCore.Modal.MirrorChoiceTransport
