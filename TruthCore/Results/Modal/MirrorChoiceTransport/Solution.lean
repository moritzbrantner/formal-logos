module

public import TruthCore.Modal.MirrorChoiceTransport

@[expose] public section

namespace TruthCore.Results.Modal.MirrorChoiceTransport

open TruthCore.Modal.STIT
open TruthCore.Modal.DeonticFutureBoundary (Can)
open TruthCore.Modal.MirrorChoiceTransport

variable {M H A : Type} {F : BranchingFrame M H A} {m : M}

/-- Only target-cell coverage and the target representative's local
availability are needed to export the chosen guarantee. -/
theorem transportAtChosenCell (available : TruthCore.Modal.Frame (F.Through m))
    (a : A) (σ : F.Through m → F.Through m) (h source target : F.Through m)
    (p q : F.Through m → Prop)
    (hAvail : available.access h target) (hBack : CellBack a σ source target)
    (hSource : Cstit a source p)
    (hCov : ∀ i, (F.choice m a).r source i → p i → q (σ i)) :
    available.access h target ∧ Cstit a target q := by
  refine ⟨hAvail, fun j hj => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hBack j hj
  exact hCov i hi (hSource i hi)

/-- For uniform preservation of every suitably related outcome pair at a
specified target representative, local availability and back are exact. -/
theorem uniformChosenCellIff (available : TruthCore.Modal.Frame (F.Through m))
    (a : A) (σ : F.Through m → F.Through m) (h source target : F.Through m) :
    (available.access h target ∧ CellBack a σ source target) ↔
      ∀ p q : F.Through m → Prop, Cstit a source p →
        (∀ i, (F.choice m a).r source i → p i → q (σ i)) →
        available.access h target ∧ Cstit a target q := by
  refine ⟨fun ⟨ha, hb⟩ p q hp hq => transportAtChosenCell available a σ h source target
    p q ha hb hp hq, fun transported => ?_⟩
  exact transported (fun _ => True) (fun j => ∃ i, (F.choice m a).r source i ∧ σ i = j)
    (fun _ _ => trivial) (fun i hi _ => ⟨i, hi, rfl⟩)

/-- When any available target choice can witness the result, its
representative need not be the pointwise image of the source representative. -/
theorem uniformSomeCellIff (available : TruthCore.Modal.Frame (F.Through m))
    (a : A) (σ : F.Through m → F.Through m) (h source : F.Through m) :
    (∃ target, available.access h target ∧ CellBack a σ source target) ↔
      ∀ p q : F.Through m → Prop, Cstit a source p →
        (∀ i, (F.choice m a).r source i → p i → q (σ i)) →
        CanEnsure available a h q := by
  constructor
  · rintro ⟨target, ha, hb⟩ p q hp hq
    exact ⟨target, transportAtChosenCell available a σ h source target p q ha hb hp hq⟩
  · intro transported
    exact transported (fun _ => True) (fun j => ∃ i, (F.choice m a).r source i ∧ σ i = j)
      (fun _ _ => trivial) (fun i hi _ => ⟨i, hi, rfl⟩)

/-- The existential outcome only needs the transported source representative
to be feasible and itself satisfy covariance. -/
theorem transportPossibleAt (available : TruthCore.Modal.Frame (F.Through m))
    (σ : F.Through m → F.Through m) (h source : F.Through m)
    (p q : F.Through m → Prop) (hAvail : available.access h (σ source))
    (hSource : p source) (hCov : p source → q (σ source)) :
    Can available h q :=
  ⟨σ source, hAvail, hCov hSource⟩

namespace ControlProofs

open Control

theorem sameLocalInputs (omits : Bool) :
    (∀ k, swap omits (swap omits k) = k) ∧
    CanEnsure (historical (frame omits) ()) () (here omits .source) p ∧
    (∀ k : Through omits, p k ↔ q (swap omits k)) ∧
    (∀ k : Through omits,
      ((frame omits).choice () ()).r (here omits .source) k →
      ((frame omits).choice () ()).r (here omits .target) (swap omits k)) ∧
    Can (historical (frame omits) ()) (here omits .source) q := by
  have sourceOnly : ∀ k : Through omits,
      ((frame omits).choice () ()).r (here omits .source) k → p k := by
    rintro ⟨k, _⟩ hk
    change 0 = classify omits k at hk
    cases k with
    | source => rfl
    | target => cases hk
    | otherSource => cases hk
    | otherTarget => cases hk
    | extra => cases omits <;> cases hk
  refine ⟨?_, ⟨here omits .source, trivial, sourceOnly⟩, ?_, ?_,
    ⟨here omits .target, trivial, rfl⟩⟩
  · rintro ⟨k, _⟩
    cases k <;> rfl
  · rintro ⟨k, _⟩
    cases k with
    | source => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | target | otherSource | otherTarget | extra =>
      constructor <;> intro impossible <;> cases impossible
  · intro k hk
    have h : k.val = .source := sourceOnly k hk
    change 1 = classify omits (mirror k.val)
    rw [h]
    rfl

theorem goodLocal : CellBack () (swap false) (here false .source) (here false .target) := by
  rintro ⟨j, _⟩ hj
  change 1 = classify false j at hj
  cases j with
  | source => cases hj
  | target => exact ⟨here false .source, rfl, rfl⟩
  | otherSource => cases hj
  | otherTarget => cases hj
  | extra => cases hj

theorem goodLocalStillNotGlobal :
    ¬ CellBack () (swap false) (here false .otherSource) (here false .otherTarget) := by
  intro back
  obtain ⟨⟨k, _⟩, hk, hs⟩ := back (here false .extra) rfl
  change 2 = classify false k at hk
  cases k with
  | source => cases hk
  | target => cases hk
  | otherSource =>
    have impossible := congrArg Subtype.val hs
    change Hist.otherTarget = Hist.extra at impossible
    cases impossible
  | otherTarget => cases hk
  | extra => cases hk

theorem goodGuarantee : CanEnsure (historical (frame false) ()) ()
    (here false .source) q := by
  obtain ⟨_, ⟨k, _, hp⟩, hCov, _⟩ := sameLocalInputs false
  have hk : k = here false .source :=
    Subtype.ext (cstit_actual hp)
  subst k
  exact ⟨here false .target, transportAtChosenCell (historical (frame false) ()) ()
    (swap false) (here false .source) (here false .source) (here false .target)
    p q trivial goodLocal hp (fun i _ hi => (hCov i).mp hi)⟩

theorem noGuaranteeWhenMoved : ¬ CanEnsure (historical (frame true) ()) ()
    (here true .source) q := by
  rintro ⟨k, _, guaranteed⟩
  have hk : k = here true .target := Subtype.ext (cstit_actual guaranteed)
  subst k
  have impossible : Hist.extra = Hist.target := guaranteed (here true .extra) rfl
  cases impossible

private theorem noCoveredTargetWhenMoved :
    ¬ ∃ target, (historical (frame true) ()).access (here true .source) target ∧
      CellBack () (swap true) (here true .source) target := by
  rintro ⟨target, ha, hb⟩
  obtain ⟨_, ⟨k, _, hp⟩, hCov, _⟩ := sameLocalInputs true
  have hk : k = here true .source :=
    Subtype.ext (cstit_actual hp)
  subst k
  exact noGuaranteeWhenMoved ⟨target, transportAtChosenCell (historical (frame true) ()) ()
    (swap true) (here true .source) (here true .source) target
    p q ha hb hp (fun i _ hi => (hCov i).mp hi)⟩

/-- The selected source and target jointly meet the coverage premise. -/
theorem controlHasCoveredTarget :
    ActualClassHasCoveredTarget Subtype.val (historical (frame false) ()) ()
      (here false .source) id (swap false) := by
  intro hEns
  obtain ⟨k, ha, hp⟩ := hEns
  have hk : k = here false .source := Subtype.ext (cstit_actual hp)
  subst k
  exact ⟨here false .source, here false .target, ha, hp, trivial, goodLocal⟩

/-- On the omitted-coverage assignment the source remains available, but no
pair can meet the coverage premise. -/
theorem controlHasNoCoveredTarget :
    ¬ ActualClassHasCoveredTarget Subtype.val (historical (frame true) ()) ()
      (here true .source) id (swap true) := by
  intro coverage
  obtain ⟨source, target, _, hp, ha, hb⟩ := coverage (sameLocalInputs true).2.1
  have hk : source = here true .source := Subtype.ext (cstit_actual hp)
  subst source
  exact noCoveredTargetWhenMoved ⟨target, ha, hb⟩

end ControlProofs

open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Causality.GivingChoice (Admissible)
open TruthCore.Modal.MirrorCollapse (CPTConjugation)
open TruthCore.Modal.MirrorPowers (CPTDescriptionCovarianceAt DescribedLike)
open TruthCore.Modal.ModalGrounding (AristotelianGroundingFor)

variable {W B T R : Type} {C : BranchingFrame M H B}

/-- Admissibility interprets the history witness as a metaphysically accessible
world retaining the holder. A productive power is a further interpretation. -/
theorem accessibleWorldOfEnsure (frame : CausalityFrame W B T R)
    (world : C.Through m → W) (available : TruthCore.Modal.Frame (C.Through m))
    (w : W) (g : B) (h : C.Through m) (p : W → Prop)
    (hAdmit : Admissible frame world w g)
    (hEnsure : CanEnsure available g h (fun k => p (world k))) :
    ∃ v, frame.history.ontic.frame.access w v ∧ p v ∧ frame.history.ontic.ExistsAt v g := by
  obtain ⟨k, _, hp⟩ := canEnsure_can hEnsure
  exact ⟨world k, (hAdmit k).1, hp, (hAdmit k).2⟩

/-- The modal grounding direction supplies some actual power holder.
A separate identification condition gives a power of this same holder. -/
theorem powerOfEnsuredAlternative (frame : CausalityFrame W B T R)
    (world : C.Through m → W) (available : TruthCore.Modal.Frame (C.Through m))
    (w : W) (g : B) (h : C.Through m) (p : W → Prop)
    (PowerFor : W → B → (W → Prop) → Prop)
    (hAdmit : Admissible frame world w g)
    (hEnsure : CanEnsure available g h (fun k => p (world k)))
    (hNonactual : ¬ p w)
    (hGround : AristotelianGroundingFor frame PowerFor w p)
    (hSame : ∀ y, frame.history.ontic.ExistsAt w y → PowerFor w y p → y = g) :
    PowerFor w g p := by
  obtain ⟨v, hAccess, hp, _⟩ := accessibleWorldOfEnsure frame world available w g h p hAdmit hEnsure
  obtain ⟨y, hExists, hPower⟩ := hGround ⟨v, hAccess, hp⟩ hNonactual
  rwa [hSame y hExists hPower] at hPower

/-- Transporting a guaranteeing choice gives CPT covariance for the same
holder and description under the two power interpretations. -/
theorem covarianceOfLocalChoices {M H W B D : Type} {C : BranchingFrame M H B} {n : M}
    (world : C.Through n → W) (available : TruthCore.Modal.Frame (C.Through n))
    (g : B) (h : C.Through n) (PowerFor : W → B → (W → Prop) → Prop)
    (desc : W → D) (τ : CPTConjugation W) (σ : C.Through n → C.Through n)
    (hActual : ActualPowerHasGuaranteeingChoice world available g h PowerFor desc)
    (hCovered : ActualClassHasCoveredTarget world available g h desc σ)
    (hMoves : CPTDescriptionTracksTransport world h desc τ σ)
    (hProductive : CPTGuaranteeingChoiceIsPower world available g h PowerFor desc τ) :
    CPTDescriptionCovarianceAt PowerFor desc τ (world h) g := by
  intro hPower
  obtain ⟨source, target, _, hp, ha, hb⟩ := hCovered (hActual hPower)
  exact hProductive ⟨target, transportAtChosenCell available g σ h source target _ _
    ha hb hp (fun i _ hi => hMoves i hi)⟩

/-- Matched local choice cells test coverage separately from existence of a
target continuation and from forward covariance. -/
theorem transportBoundary : Control.TransportBoundary := by
  exact ⟨ControlProofs.sameLocalInputs, ControlProofs.goodLocal,
    ControlProofs.goodLocalStillNotGlobal, ControlProofs.goodGuarantee,
    ControlProofs.controlHasCoveredTarget, ControlProofs.controlHasNoCoveredTarget,
    ControlProofs.noGuaranteeWhenMoved⟩

end TruthCore.Results.Modal.MirrorChoiceTransport
