import TruthCore.Causality.GradesFrame
import TruthCore.Causality.DirectEsseRootPerfectionGoodness
import TruthCore.Causality.ExistenceActuality
import TruthCore.Case.Catholicism.StageTwo
import TruthCore.Logic.ExcludedMiddle

/-! Proposed scratch proofs, NOT elaborated or registered as results.
Analyst formulations; historical attribution deferred. See the 2026-12-08
continuation of docs/notes/actuality-esse-research.md.

One shared grades frame, one selected world and one selected source. The
effect-existence hypothesis is explicit because CausesIn is tenseless and
the grades frame itself does not connect it to ExistsAt.
-/

namespace ActualityEsseResearch

open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

variable {W B T R : Type} (F : GradesFrame W B T R) (n : B)

/-- Exact residual of the existing perfection endpoint, given independent
esse-coverage and preexistence. No definition of actual being is changed. -/
theorem perfect_iff_residual
    (hAll : CausesAllInGenus F.InAct F.CausesIn F.esse n)
    (hPre : PerfectionsOfEffectPreexistInCauseReading F.InAct F.CausesIn F.esse)
    (hEM : ExcludedMiddle) :
    IsPerfect F.InAct n ↔
      (∀ x r, x ≠ n → F.InAct x r → F.InAct x F.esse ∨ F.InAct n r) := by
  constructor
  · intro h x r _ hx
    exact Or.inr (h x r hx)
  · intro h x r hx
    rcases hEM (x = n) with heq | hne
    · exact heq ▸ hx
    · rcases h x r hne hx with he | hp
      · exact hPre n x r (hAll x hne he) hx
      · exact hp

/-- The analogous residual for causal coverage, without any world calibration. -/
theorem coverage_iff_residual
    (hAll : CausesAllInGenus F.InAct F.CausesIn F.esse n)
    (hTransfer : UniversalCauseTransfersPerfections F.InAct F.CausesIn F.esse) :
    CausesEveryPerfectionOfOthers F.InAct F.CausesIn n ↔
      (∀ x r, x ≠ n → F.InAct x r → F.InAct x F.esse ∨ F.CausesIn n x r) := by
  constructor
  · intro h x r hne hx
    exact Or.inr (h x r hne hx)
  · intro h x r hne hx
    rcases h x r hne hx with he | hc
    · exact hTransfer n hAll x r hne (hAll x hne he) hx
    · exact hc

/-- Reverse dependency: full actual-effect coverage already entails the target.
This direction does not assume maximality, esse-coverage, or transfer. -/
theorem being_of_actualCoverage (w : W)
    (hn : F.InAct n F.esse)
    (hExisting : ExistingInActAt F.history.ontic F.InAct F.esse w)
    (hEffects : ∀ x r, F.CausesIn n x r → F.history.ontic.ExistsAt w x)
    (hEM : ExcludedMiddle)
    (hCoverage : CausesEveryPerfectionOfOthers F.InAct F.CausesIn n) :
    ActualityOnlyInsofarAsBeingReading F.InAct F.esse := by
  intro x r hx
  rcases hEM (x = n) with heq | hne
  · exact heq.symm ▸ hn
  · exact hExisting x (hEffects x r (hCoverage x r hne hx))

/-- The full causal endpoint and the target are equivalent relative to these
explicit commitments. In particular the causal residual is not a strictly
weaker route in this calibrated setting. -/
theorem calibratedCoverage_iff_being (w : W)
    (hn : F.InAct n F.esse)
    (hAll : CausesAllInGenus F.InAct F.CausesIn F.esse n)
    (hTransfer : UniversalCauseTransfersPerfections F.InAct F.CausesIn F.esse)
    (hExisting : ExistingInActAt F.history.ontic F.InAct F.esse w)
    (hEffects : ∀ x r, F.CausesIn n x r → F.history.ontic.ExistsAt w x)
    (hEM : ExcludedMiddle) :
    CausesEveryPerfectionOfOthers F.InAct F.CausesIn n ↔
      ActualityOnlyInsofarAsBeingReading F.InAct F.esse := by
  constructor
  · exact being_of_actualCoverage F n w hn hExisting hEffects hEM
  · intro hBeing x r hne hx
    exact hTransfer n hAll x r hne (hAll x hne (hBeing x r hx)) hx

/-- Goodness in esse is still a separate commitment: the equivalence concerns
the existing causal definition, not an unrestricted notion of moral goodness. -/
theorem calibratedGoodness_iff_being (w : W) (GoodIn : B → R → Prop)
    (hn : F.InAct n F.esse)
    (hAll : CausesAllInGenus F.InAct F.CausesIn F.esse n)
    (hTransfer : UniversalCauseTransfersPerfections F.InAct F.CausesIn F.esse)
    (hExisting : ExistingInActAt F.history.ontic F.InAct F.esse w)
    (hEffects : ∀ x r, F.CausesIn n x r → F.history.ontic.ExistsAt w x)
    (hEM : ExcludedMiddle) :
    IsSupremelyGood F.InAct GoodIn F.CausesIn F.esse n ↔
      (GoodIn n F.esse ∧ ActualityOnlyInsofarAsBeingReading F.InAct F.esse) := by
  have hc := calibratedCoverage_iff_being F n w hn hAll hTransfer hExisting hEffects hEM
  constructor
  · intro h
    exact ⟨h.1, hc.mp h.2⟩
  · intro h
    exact ⟨h.1, hc.mpr h.2⟩

namespace Controls

inductive Bearer where
  | source | effect | characterized
  deriving DecidableEq

inductive Respect where
  | esse | q | p
  deriving DecidableEq

/-- The existing source and effect have esse and q. The third candidate is
only characterized by p. ownP toggles the source's possession of p. -/
def act (ownP : Bool) : Bearer → Respect → Prop
  | .source, .p => ownP = true
  | .source, _ => True
  | .effect, .p => False
  | .effect, _ => True
  | .characterized, .p => True
  | .characterized, _ => False

/-- edge toggles causal credit for p in the nonexisting candidate. Its positive
setting deliberately violates actual-effect existence, not just transfer. -/
def cause (edge : Bool) : Bearer → Bearer → Respect → Prop
  | .source, .effect, .esse => True
  | .source, .effect, .q => True
  | .source, .characterized, .p => edge = true
  | _, _, _ => False

def existsAt (_ : Unit) (x : Bearer) : Prop := x ≠ .characterized

def model (ownP edge : Bool) : GradesFrame Unit Bearer Unit Respect where
  history := {
    ontic := { frame := ⟨fun _ _ => True⟩, ExistsAt := existsAt,
      Causes := fun _ _ _ => False }
    IsAt := fun w x _ => existsAt w x
    now := () }
  GivesAt := fun _ _ _ _ => False
  CausesIn := cause edge
  MovesIn := fun _ _ _ => False
  DependsForBeing := fun _ _ => False
  PriorSimply := fun _ _ => False
  esse := .esse
  InAct := act ownP
  MoreIn := fun _ c x => c = .source ∧ x ≠ .source

theorem sourceAct (a b : Bool) : (model a b).InAct .source (model a b).esse := by
  trivial

theorem realEffect (a b : Bool) :
    (model a b).history.ontic.ExistsAt () .effect ∧
    (model a b).InAct .effect .q ∧ (model a b).CausesIn .source .effect .q := by
  simp [model, existsAt, act, cause]

theorem esseCoverage (a b : Bool) :
    CausesAllInGenus (model a b).InAct (model a b).CausesIn
      (model a b).esse .source := by
  intro x hne hx
  cases x <;> simp [model, act, cause] at *

theorem existingAct (a b : Bool) :
    ExistingInActAt (model a b).history.ontic (model a b).InAct
      (model a b).esse () := by
  intro x hx
  cases x <;> simp [model, existsAt, act] at *

theorem preexistence (a b : Bool) :
    PerfectionsOfEffectPreexistInCauseReading (model a b).InAct
      (model a b).CausesIn (model a b).esse := by
  intro c x r hc hx
  cases c <;> cases x <;> cases r <;> simp [model, act, cause] at *

theorem transfer (a b : Bool) :
    UniversalCauseTransfersPerfections (model a b).InAct (model a b).CausesIn
      (model a b).esse := by
  intro c _ x r _ hc hx
  cases c <;> cases x <;> cases r <;> simp [model, act, cause] at *

theorem beingFails (a b : Bool) :
    ¬ ActualityOnlyInsofarAsBeingReading (model a b).InAct (model a b).esse := by
  intro h
  have hf := h Bearer.characterized Respect.p (by trivial)
  exact hf

theorem calibrated (a : Bool) :
    ∀ x r, (model a false).CausesIn .source x r →
      (model a false).history.ontic.ExistsAt () x := by
  intro x r hc
  cases x <;> cases r <;> simp [model, existsAt, cause] at *

theorem uncalibrated (a : Bool) :
    ¬ (∀ x r, (model a true).CausesIn .source x r →
      (model a true).history.ontic.ExistsAt () x) := by
  intro h
  exact h Bearer.characterized Respect.p (by rfl) rfl

/-- Strict weakening for perfection survives actual-effect calibration. -/
theorem perfectWithoutBeing :
    IsPerfect (model true false).InAct .source ∧
      ¬ ActualityOnlyInsofarAsBeingReading (model true false).InAct
        (model true false).esse := by
  refine ⟨?_, beingFails true false⟩
  intro x r hx
  cases r <;> simp [model, act]

/-- Without calibration even full causal coverage can coexist with the rival. -/
theorem coverageWithoutBeing :
    CausesEveryPerfectionOfOthers (model true true).InAct
      (model true true).CausesIn .source ∧
      ¬ ActualityOnlyInsofarAsBeingReading (model true true).InAct
        (model true true).esse := by
  refine ⟨?_, beingFails true true⟩
  intro x r hne hx
  cases x <;> cases r <;> simp [model, act, cause] at *

/-- The calibrated perfection model cannot also satisfy full causal coverage. -/
theorem calibratedCoverageFails :
    ¬ CausesEveryPerfectionOfOthers (model true false).InAct
      (model true false).CausesIn .source := by
  intro h
  have hc := h Bearer.characterized Respect.p (by decide) (by trivial)
  exact hc

end Controls
end ActualityEsseResearch
