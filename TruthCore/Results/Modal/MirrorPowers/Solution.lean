module

public import TruthCore.Modal.MirrorPowers

@[expose] public section

namespace TruthCore.Results.Modal.MirrorPowers

open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Causality.FirstMoverNecessity (groundProfile)
open TruthCore.Causality.ContingentBeingNode (RouteNotCollapsedAt SomeActualContingentAt)
open TruthCore.Modal.MirrorCollapse (CPTConjugation)
open TruthCore.Modal.MirrorPowers

/-- Realizability lands in a class of tokens, with the original holder present. -/
theorem cptDescriptionAccessible {W B T R D : Type} (F : CausalityFrame W B T R)
    (PowerFor : W → B → (W → Prop) → Prop)
    (desc : W → D) (τ : CPTConjugation W) (w : W) (g : B)
    (hPower : ActualDescriptionPoweredAt PowerFor desc w g)
    (hCov : CPTDescriptionCovarianceAt PowerFor desc τ w g)
    (hPresent : CPTDescriptionInitiatorPresentAt F PowerFor desc τ w) :
    ∃ v, F.history.ontic.frame.access w v ∧ DescribedLike desc (τ.image w) v ∧
      F.history.ontic.ExistsAt v g := by
  exact hPresent g (hCov hPower)

/-- A powered, realizable CPT-image class that differs from actuality excludes
full modal collapse on the same ontic frame. -/
theorem notCollapsedOfCPTDescription {W B T R D : Type} (F : CausalityFrame W B T R)
    (PowerFor : W → B → (W → Prop) → Prop)
    (desc : W → D) (τ : CPTConjugation W) (w : W) (g : B)
    (hPower : ActualDescriptionPoweredAt PowerFor desc w g)
    (hCov : CPTDescriptionCovarianceAt PowerFor desc τ w g)
    (hPresent : CPTDescriptionInitiatorPresentAt F PowerFor desc τ w)
    (hMoves : CPTDescriptionMovesAt desc τ w) :
    RouteNotCollapsedAt F.history.ontic w := by
  obtain ⟨v, hAccess, hDesc, _⟩ :=
    cptDescriptionAccessible F PowerFor desc τ w g hPower hCov hPresent
  intro hCollapse
  exact hMoves (hDesc.symm.trans (hCollapse (DescribedLike desc w) trivial rfl v hAccess))

/-- If every accessible member of the powered CPT-image class lacks one
specified actual concrete bearer, that bearer is contingent. -/
theorem contingentOfCPTDescription {W B T R D : Type} (F : CausalityFrame W B T R)
    (concrete : B → Prop) (grounds : W → B → B → Prop)
    (PowerFor : W → B → (W → Prop) → Prop)
    (desc : W → D) (τ : CPTConjugation W) (w : W) (g : B)
    (hPower : ActualDescriptionPoweredAt PowerFor desc w g)
    (hCov : CPTDescriptionCovarianceAt PowerFor desc τ w g)
    (hPresent : CPTDescriptionInitiatorPresentAt F PowerFor desc τ w)
    (hExcludes : CPTDescriptionExcludesActualBearerAt (groundProfile F concrete grounds) desc τ w) :
    SomeActualContingentAt (groundProfile F concrete grounds) w := by
  obtain ⟨v, hAccess, hDesc, _⟩ :=
    cptDescriptionAccessible F PowerFor desc τ w g hPower hCov hPresent
  obtain ⟨x, hConcrete, hActual, hAbsent⟩ := hExcludes
  exact ⟨x, hConcrete, hActual, v, hAccess, hAbsent v hAccess hDesc⟩

open Control
open TruthCore.Modal.MirrorCollapse
  (ChiralAtCPTImageAt HandednessReversedByCPTAt HandednessReversedAt)
open TruthCore.Modal.ModalGrounding (InitiatorPresentFor)

/-- The CPT map preserves access on the full control carrier. -/
theorem cptPreservesControlAccess (u v : World) :
    access (cpt.image u) (cpt.image v) ↔ access u v := by
  rcases u with ⟨i, j⟩
  rcases v with ⟨k, l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> simp [access, cpt]

/-- Every token's exact CPT image lies outside that token's access class. -/
theorem cptLeavesControlAccessClass (v : World) : ¬ access v (cpt.image v) := by
  rcases v with ⟨i, j⟩
  cases i <;> cases j <;> simp [access, cpt]

/-- The chosen outcome table realizes every advertised power at actuality,
regardless of the second bearer's persistence at the alternative. -/
private theorem actualPowersHaveInitiator (persists : Bool) :
    ∀ p, InitiatorPresentFor (frame persists) powerFor actual p := by
  intro p g h
  change g = true ∧ (p actual ∨ p alternate) at h
  rcases h with ⟨rfl, hp | hp⟩
  · exact ⟨actual, rfl, hp, Or.inl rfl⟩
  · exact ⟨alternate, rfl, hp, Or.inl rfl⟩

private theorem sharedControl (persists : Bool) :
    ActualDescriptionPoweredAt powerFor desc actual true ∧
    CPTDescriptionCovarianceAt powerFor desc cpt actual true ∧
    CPTDescriptionInitiatorPresentAt (frame persists) powerFor desc cpt actual ∧
    CPTDescriptionMovesAt desc cpt actual ∧
    ChiralAtCPTImageAt (profile persists) cpt actual handed ∧
    HandednessReversedByCPTAt cpt handed actual ∧
    ¬ (profile persists).ontic.frame.access actual (cpt.image actual) ∧
    RouteNotCollapsedAt (profile persists).ontic actual := by
  have hPower : ActualDescriptionPoweredAt powerFor desc actual true := ⟨rfl, Or.inl rfl⟩
  have hCov : CPTDescriptionCovarianceAt powerFor desc cpt actual true :=
    fun _ => ⟨rfl, Or.inr rfl⟩
  have hPresent : CPTDescriptionInitiatorPresentAt (frame persists) powerFor desc cpt actual :=
    actualPowersHaveInitiator persists _
  have hMoves : CPTDescriptionMovesAt desc cpt actual := by
    simp [CPTDescriptionMovesAt, desc, cpt, actual]
  refine ⟨hPower, hCov, hPresent, hMoves, ?_, ?_, ?_,
    notCollapsedOfCPTDescription (frame persists) powerFor desc cpt
      actual true hPower hCov hPresent hMoves⟩
  · refine ⟨false, trivial, Or.inr (Or.inl rfl), fun hn => ?_⟩
    change existsAt persists (cpt.image actual) false at hn
    simp [existsAt, cpt, actual, alternate] at hn
  · simp [HandednessReversedByCPTAt, HandednessReversedAt, handed, desc, cpt, actual]
  · exact cptLeavesControlAccessClass actual

/-- All bearers exist at every accessible token in the persistence control. -/
private theorem presentAtEveryAccessibleToken (v : World) (x : Bool)
    (hAccess : access actual v) : existsAt true v x := by
  rcases v with ⟨i, j⟩
  cases i <;> cases j <;> simp_all [access, existsAt, actual, alternate]

/-- Matched controls distinguishing description noncollapse, exact image
accessibility, and a concrete bearer's contingency. -/
theorem cptDescriptionBoundary : Control.CPTDescriptionBoundary := by
  have hExcludes : CPTDescriptionExcludesActualBearerAt (profile false) desc cpt actual := by
    refine ⟨false, trivial, Or.inr (Or.inl rfl), ?_⟩
    intro v hAccess hDesc
    change access actual v at hAccess
    change desc v = desc (cpt.image actual) at hDesc
    change ¬ existsAt false v false
    rcases v with ⟨i, j⟩
    cases i <;> cases j <;> simp_all [access, desc, existsAt, cpt, actual, alternate]
  refine ⟨sharedControl, ?_, ?_, hExcludes, ?_⟩
  · rintro ⟨x, _, _, hAbsence⟩
    exact hAbsence alternate rfl rfl (presentAtEveryAccessibleToken alternate x rfl)
  · rintro ⟨x, _, _, v, hAccess, hAbsence⟩
    exact hAbsence (presentAtEveryAccessibleToken v x hAccess)
  · obtain ⟨hPower, hCov, hPresent, _⟩ := sharedControl false
    exact contingentOfCPTDescription (frame false)
      TruthCore.Modal.ModalGrounding.Model.allConcrete TruthCore.Modal.ModalGrounding.Model.noGrounds
      powerFor desc cpt actual true hPower hCov hPresent hExcludes

end TruthCore.Results.Modal.MirrorPowers
