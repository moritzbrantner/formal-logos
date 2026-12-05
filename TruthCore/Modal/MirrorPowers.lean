module

public import TruthCore.Modal.MirrorCollapse

/-!
# Powers for CPT outcome classes (#2145, lane M)

A description class consists of worlds with the same value of a fixed description
function. The target class is read from the given CPT image, so the argument
introduces no second mirror operation. Its premises concern the same holder,
frame and actual world. Neither a power for this outcome nor the accessibility
of one class member fixes which world in the class is realized.
-/

@[expose] public section

namespace TruthCore.Modal.MirrorPowers

open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.ContingentBeingNode (RouteNotCollapsedAt SomeActualContingentAt)
open TruthCore.Modal.MirrorCollapse (CPTConjugation ChiralAtCPTImageAt HandednessReversedByCPTAt)
open TruthCore.Modal.ModalGrounding (InitiatorPresentFor)

variable {W B T R D : Type}

/-- The worlds with the same selected description as `u`. Description is a
parameter giving the chosen observable or structural grain of an outcome.
Agreement at that grain need not preserve world identity or what exists. -/
def DescribedLike (desc : W → D) (u : W) : W → Prop :=
  fun v => desc v = desc u

/-- The chosen holder has a power for the actual description at the actual
world. The premise asserts a power in the existing PowerFor sense. The fact
that the description obtains does not supply the premise. -/
def ActualDescriptionPoweredAt
    (PowerFor : W → B → (W → Prop) → Prop) (desc : W → D) (w : W) (g : B) : Prop :=
  PowerFor w g (DescribedLike desc w)

/-- The selected instance of covariance: if this holder has a power for the
actual class, it has a power for the CPT-image class. This concerns the full
joint outcome at the chosen grain. No closure over all powers is required. -/
def CPTDescriptionCovarianceAt (PowerFor : W → B → (W → Prop) → Prop)
    (desc : W → D) (τ : CPTConjugation W) (w : W) (g : B) : Prop :=
  PowerFor w g (DescribedLike desc w) → PowerFor w g (DescribedLike desc (τ.image w))

/-- The existing initiator-presence condition at the CPT-image class. The
holder must exist at an accessible world realizing that outcome. -/
def CPTDescriptionInitiatorPresentAt (F : CausalityFrame W B T R)
    (PowerFor : W → B → (W → Prop) → Prop) (desc : W → D) (τ : CPTConjugation W)
    (w : W) : Prop :=
  InitiatorPresentFor F PowerFor w (DescribedLike desc (τ.image w))

/-- At the chosen grain, the CPT image's description differs from actuality. -/
def CPTDescriptionMovesAt (desc : W → D) (τ : CPTConjugation W) (w : W) : Prop :=
  desc (τ.image w) ≠ desc w

/-- At least one actual concrete bearer is absent from every accessible
realization of the CPT-image class. The same bearer is held fixed across the
class. The existence of such a realization is a different premise. -/
def CPTDescriptionExcludesActualBearerAt (m : Profile W B) (desc : W → D)
    (τ : CPTConjugation W) (w : W) : Prop :=
  ∃ x, m.concrete x ∧ m.ontic.ExistsAt w x ∧
    ∀ v, m.ontic.frame.access w v → DescribedLike desc (τ.image w) v → ¬ m.ontic.ExistsAt v x

namespace Control

/-- Four tokens. The first coordinate describes the outcome and the second
distinguishes tokens with that description. CPT flips the first coordinate and
preserves the second. -/
abbrev World := Bool × Bool

def actual : World := (true, true)
def alternate : World := (false, false)
def cpt : CPTConjugation World := ⟨fun (d, t) => (!d, t)⟩
def desc (v : World) : Bool := v.1
def handed (v : World) : Prop := desc v = true

/-- Two equivalence classes of worlds. Actuality reaches the two diagonal
tokens. The other diagonal token shares the image's description. -/
def access (u v : World) : Prop := (u.1 == u.2) = (v.1 == v.2)

/-- The holder `true` is everywhere. The other bearer is actual; it is absent
at the exact image of actuality. Its existence at the accessible representative
is the only change between the paired controls. -/
def existsAt (persists : Bool) (v : World) (x : Bool) : Prop :=
  x = true ∨ v = actual ∨ (persists = true ∧ v = alternate)

/-- Only the stipulated holder has powers in the control. Its two outcomes are
fixed independently of the accessibility and existence rows. This assignment
tests the consequences of the power premises as formal constraints. -/
def powerFor (_ : World) (g : Bool) (p : World → Prop) : Prop :=
  g = true ∧ (p actual ∨ p alternate)

def frame (persists : Bool) : CausalityFrame World Bool Unit Bool :=
  TruthCore.Modal.ModalGrounding.Model.frameOn access (existsAt persists)
    (fun _ _ _ => False) (fun _ _ => False)

def profile (persists : Bool) : Profile World Bool :=
  TruthCore.Causality.FirstMoverNecessity.groundProfile (frame persists)
    TruthCore.Modal.ModalGrounding.Model.allConcrete TruthCore.Modal.ModalGrounding.Model.noGrounds

/-- The shared premises hold in both controls, and both rule out actual
collapse. Local chirality holds and the exact CPT token is inaccessible in
both. Only the accessible-class exclusion and de re outcome differ. -/
def CPTDescriptionBoundary : Prop :=
  (∀ persists,
    ActualDescriptionPoweredAt powerFor desc actual true ∧
    CPTDescriptionCovarianceAt powerFor desc cpt actual true ∧
    CPTDescriptionInitiatorPresentAt (frame persists) powerFor desc cpt actual ∧
    CPTDescriptionMovesAt desc cpt actual ∧
    ChiralAtCPTImageAt (profile persists) cpt actual handed ∧
    HandednessReversedByCPTAt cpt handed actual ∧
    ¬ (profile persists).ontic.frame.access actual (cpt.image actual) ∧
    RouteNotCollapsedAt (profile persists).ontic actual) ∧
  ¬ CPTDescriptionExcludesActualBearerAt (profile true) desc cpt actual ∧
  ¬ SomeActualContingentAt (profile true) actual ∧
  CPTDescriptionExcludesActualBearerAt (profile false) desc cpt actual ∧
  SomeActualContingentAt (profile false) actual

end Control

end TruthCore.Modal.MirrorPowers
