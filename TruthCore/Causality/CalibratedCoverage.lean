module

public import TruthCore.Causality.GradesFrame
public import TruthCore.Causality.ExistenceActuality
public import TruthCore.Causality.Round2ExistenceAct
public import TruthCore.Case.Catholicism.StageTwo
public import TruthCore.Logic.ExcludedMiddle
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question2.Article3QuartaViaOrder
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question5.Article1

/-!
# Causal coverage, possession and actuality import at one selected world

Analyst formulations; attribution deferred. Diagnostic lemmas and finite
controls for the consumers of `ActualityOnlyInsofarAsBeingReading`
(statement `7067553d`, ST I q.4 a.1 ad 3) in the perfection and causal-goodness
attribute proofs (`DirectEsseRootPerfectionGoodness.perfectOfMaximum`,
`supremelyGoodOfMaximum`). Research note: `docs/notes/actuality-esse-research.md`,
section "Causal coverage, possession and actuality import at one selected world
(2026-12-08)".
No result is registered from this module; its connection plan is recorded
there and in attempt `2578eaf2`.

Everything is stated over one `GradesFrame` `F`: `F.InAct` is IN_ACT_4 (mode
of possession open), `F.CausesIn` is CAUSE_2, `F.esse` the esse respect, and
existence is `F.history.ontic.ExistsAt w` at ONE selected world `w`. The source
`n` is an arbitrary supplied bearer: no God predicate, maximality or naming is
used. Identity of bearers is decided by an explicit `ExcludedMiddle`
hypothesis, as in the existing consumers.

* `perfect_iff_residual`, `coverage_iff_residual`: given esse-coverage by `n`
  and (respectively) preexistence or restricted transfer, the full perfection and
  full causal-coverage endpoints are each equivalent to a pointwise disjunctive
  residual that does not require the target.
* `residual_of_being`, `perfect_of_being`: the target gives the perfection
  residual, hence (with esse-coverage and preexistence) full perfection.
* `being_of_actualCoverage`: full causal coverage by a source in act of esse,
  with `ExistingInActAt` and the selected-world calibration
  `ActualCoveredEffectsExistAt` (every other bearer that is in act in a respect
  `r` and that `n` causes to be `r` exists at `w`) and excluded middle, entails the target. Adding
  esse-coverage and restricted transfer, `calibratedCoverage_iff_being` and
  `calibratedGoodness_iff_being` give equivalences. These are dependency
  results, not support for the target: the calibration and `ExistingInActAt`
  stay OPEN.
* `Controls`: a three-bearer, three-respect frame satisfying both
  existence/esse directions, the consumers' maximum and genus premises,
  esse-coverage, preexistence, restricted transfer and goodness as actuality,
  in which the target fails. Full possession holds there without the target,
  with the calibration: together with `perfect_of_being` this makes full
  possession formally strictly weaker than the target over this background,
  a non-entailment over the IN_ACT_4 parameter witnessed only by counting a
  bearer absent at `w` as in act. By `being_of_actualCoverage` (given the
  source's esse, `ExistingInActAt` and excluded middle), coverage without the
  target requires the calibration to fail; the fourth row shows only that this
  combination is satisfiable with the background.
-/

@[expose] public section

namespace TruthCore.Causality.CalibratedCoverage

open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.Round2ExistenceAct (ActOfEsseSufficesForExistenceAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

variable {W B T R : Type} (F : GradesFrame W B T R) (n : B)

/-- OPEN selected-world calibration of `n`'s causal effects, in the form the
theorems below use, weaker than the all-edges version: every bearer other than `n` that is in act in `r` and
that `n` causes to be `r` exists at `w`. It covers neither self-edges nor edges
to a bearer not in act in the caused respect. Not entailed by the tenseless
`CausesIn` field: a cross-world or merely potential reading of causal credit
rejects it. Motivated by actual production of an actuality of an effect at `w`;
no definition of `CausesIn`, `ExistsAt` or `InAct` is changed. -/
def ActualCoveredEffectsExistAt (w : W) : Prop :=
  ∀ x r, x ≠ n → F.InAct x r → F.CausesIn n x r → F.history.ontic.ExistsAt w x

/-- Pointwise residual of the full perfection endpoint `IsPerfect F.InAct n`:
every other bearer in act in `r` either has esse or `n` itself is in act in `r`. -/
def PerfectionResidual : Prop :=
  ∀ x r, x ≠ n → F.InAct x r → F.InAct x F.esse ∨ F.InAct n r

/-- Pointwise residual of full causal coverage
`CausesEveryPerfectionOfOthers F.InAct F.CausesIn n`: every other bearer in act
in `r` either has esse or is caused by `n` to be `r`. -/
def CoverageResidual : Prop :=
  ∀ x r, x ≠ n → F.InAct x r → F.InAct x F.esse ∨ F.CausesIn n x r

/-- Given esse-coverage by `n` and preexistence, full perfection of `n` is
equivalent to its residual. The target `7067553d` is not a hypothesis. -/
theorem perfect_iff_residual
    (hAll : CausesAllInGenus F.InAct F.CausesIn F.esse n)
    (hPre : PerfectionsOfEffectPreexistInCauseReading F.InAct F.CausesIn F.esse)
    (hEM : ExcludedMiddle) :
    IsPerfect F.InAct n ↔ PerfectionResidual F n := by
  constructor
  · intro h x r _ hx
    exact Or.inr (h x r hx)
  · intro h x r hx
    rcases hEM (x = n) with heq | hne
    · exact heq ▸ hx
    · rcases h x r hne hx with he | hp
      · exact hPre n x r (hAll x hne he) hx
      · exact hp

/-- The target gives the perfection residual through its left disjunct. -/
theorem residual_of_being
    (h : ActualityOnlyInsofarAsBeingReading F.InAct F.esse) :
    PerfectionResidual F n :=
  fun x r _ hx => Or.inl (h x r hx)

/-- With esse-coverage and preexistence, the target gives full perfection of `n`
(the entailment half of strict weakness; the non-entailment half is
`Controls.perfectWithoutBeing`). -/
theorem perfect_of_being
    (hAll : CausesAllInGenus F.InAct F.CausesIn F.esse n)
    (hPre : PerfectionsOfEffectPreexistInCauseReading F.InAct F.CausesIn F.esse)
    (hEM : ExcludedMiddle)
    (h : ActualityOnlyInsofarAsBeingReading F.InAct F.esse) :
    IsPerfect F.InAct n :=
  (perfect_iff_residual F n hAll hPre hEM).mpr (residual_of_being F n h)

/-- Given esse-coverage by `n` and the restricted transfer principle, full causal
coverage by `n` is equivalent to its residual. No world calibration is used. -/
theorem coverage_iff_residual
    (hAll : CausesAllInGenus F.InAct F.CausesIn F.esse n)
    (hTransfer : UniversalCauseTransfersPerfections F.InAct F.CausesIn F.esse) :
    CausesEveryPerfectionOfOthers F.InAct F.CausesIn n ↔ CoverageResidual F n := by
  constructor
  · intro h x r hne hx
    exact Or.inr (h x r hne hx)
  · intro h x r hne hx
    rcases h x r hne hx with he | hc
    · exact hTransfer n hAll x r hne (hAll x hne he) hx
    · exact hc

/-- Reverse dependency: full causal coverage by a source in act of esse, with
`ExistingInActAt` and the calibration at the SAME world `w`, entails the target.
Uses neither esse-coverage, maximality nor transfer. -/
theorem being_of_actualCoverage (w : W)
    (hn : F.InAct n F.esse)
    (hExisting : ExistingInActAt F.history.ontic F.InAct F.esse w)
    (hEffects : ActualCoveredEffectsExistAt F n w)
    (hEM : ExcludedMiddle)
    (hCoverage : CausesEveryPerfectionOfOthers F.InAct F.CausesIn n) :
    ActualityOnlyInsofarAsBeingReading F.InAct F.esse := by
  intro x r hx
  rcases hEM (x = n) with heq | hne
  · exact heq.symm ▸ hn
  · exact hExisting x (hEffects x r hne hx (hCoverage x r hne hx))

/-- Under esse-coverage, restricted transfer, `ExistingInActAt` and the
calibration, full causal coverage by `n` and the target are equivalent. The
forward direction of the target is the existing consumer step. -/
theorem calibratedCoverage_iff_being (w : W)
    (hn : F.InAct n F.esse)
    (hAll : CausesAllInGenus F.InAct F.CausesIn F.esse n)
    (hTransfer : UniversalCauseTransfersPerfections F.InAct F.CausesIn F.esse)
    (hExisting : ExistingInActAt F.history.ontic F.InAct F.esse w)
    (hEffects : ActualCoveredEffectsExistAt F n w)
    (hEM : ExcludedMiddle) :
    CausesEveryPerfectionOfOthers F.InAct F.CausesIn n ↔
      ActualityOnlyInsofarAsBeingReading F.InAct F.esse := by
  constructor
  · exact being_of_actualCoverage F n w hn hExisting hEffects hEM
  · intro hBeing x r hne hx
    exact hTransfer n hAll x r hne (hAll x hne (hBeing x r hx)) hx

/-- The existing causal `IsSupremelyGood` (goodness in esse and full causal
coverage, not moral goodness) is, under the same commitments, equivalent to
goodness in esse together with the target. -/
theorem calibratedGoodness_iff_being (w : W) (GoodIn : B → R → Prop)
    (hn : F.InAct n F.esse)
    (hAll : CausesAllInGenus F.InAct F.CausesIn F.esse n)
    (hTransfer : UniversalCauseTransfersPerfections F.InAct F.CausesIn F.esse)
    (hExisting : ExistingInActAt F.history.ontic F.InAct F.esse w)
    (hEffects : ActualCoveredEffectsExistAt F n w)
    (hEM : ExcludedMiddle) :
    IsSupremelyGood F.InAct GoodIn F.CausesIn F.esse n ↔
      (GoodIn n F.esse ∧ ActualityOnlyInsofarAsBeingReading F.InAct F.esse) := by
  have hc := calibratedCoverage_iff_being F n w hn hAll hTransfer hExisting hEffects hEM
  exact and_congr_right fun _ => hc

namespace Controls

/-- The source, an existing effect, and a candidate that is only characterized
by `p` and does not exist at the selected world. -/
inductive Bearer where
  | source | effect | characterized
  deriving DecidableEq

inductive Respect where
  | esse | q | p
  deriving DecidableEq

/-- Source and effect are in act of esse and `q`; the characterized candidate
only of `p`. `ownP` toggles the source's possession of `p`. Written as a fully
enumerated nested match so that the controls stay axiom-free. -/
def act (ownP : Bool) (x : Bearer) (r : Respect) : Prop :=
  match x with
  | .source => match r with
    | .esse => True
    | .q => True
    | .p => ownP = true
  | .effect => match r with
    | .esse => True
    | .q => True
    | .p => False
  | .characterized => match r with
    | .esse => False
    | .q => False
    | .p => True

/-- The source causes the effect's esse and `q`. `edge` toggles causal credit for
`p` in the characterized candidate; its positive setting violates the
calibration `ActualCoveredEffectsExistAt`. No other causal edge holds. -/
def cause (edge : Bool) (c x : Bearer) (r : Respect) : Prop :=
  match c with
  | .source => match x with
    | .source => False
    | .effect => match r with
      | .esse => True
      | .q => True
      | .p => False
    | .characterized => match r with
      | .esse => False
      | .q => False
      | .p => edge = true
  | .effect => False
  | .characterized => False

/-- Existence at the single world: the source and the effect exist, the
characterized candidate does not. -/
def existsAt (_ : Unit) (x : Bearer) : Prop :=
  match x with
  | .source => True
  | .effect => True
  | .characterized => False

/-- The ontic profile: every world accessible, existence `existsAt`, no ontic
causes. -/
def ontic : TruthCore.German.Kant.CosmologicalInference.Ontic Unit Bearer where
  frame := ⟨fun _ _ => True⟩
  ExistsAt := existsAt
  Causes := fun _ _ _ => False

def history : TruthCore.Modal.TemporalHistory.History Unit Bearer Unit where
  ontic := ontic
  IsAt := fun w x _ => existsAt w x
  now := ()

/-- One world, one moment; existence is `existsAt`. The fields `GivesAt`,
`MovesIn`, `DependsForBeing`, `PriorSimply` and ontic `Causes` are emptied: no
lemma below uses them. `MoreIn r c x` holds when `c` is the source and `x` is
not, in every respect; it is used only for the consumers' maximum and genus
premises (`maximum`, `genus`). -/
def model (ownP edge : Bool) : GradesFrame Unit Bearer Unit Respect where
  history := history
  GivesAt := fun _ _ _ _ => False
  CausesIn := cause edge
  MovesIn := fun _ _ _ => False
  DependsForBeing := fun _ _ => False
  PriorSimply := fun _ _ => False
  esse := .esse
  InAct := act ownP
  MoreIn := fun _ c x => c = .source ∧ x ≠ .source

theorem sourceAct (a b : Bool) : (model a b).InAct .source (model a b).esse :=
  trivial

/-- The causal background is populated by an existing effect. -/
theorem realEffect (a b : Bool) :
    (model a b).history.ontic.ExistsAt () .effect ∧
      (model a b).InAct .effect .q ∧ (model a b).CausesIn .source .effect .q :=
  ⟨trivial, trivial, trivial⟩

theorem esseCoverage (a b : Bool) :
    CausesAllInGenus (model a b).InAct (model a b).CausesIn (model a b).esse .source := by
  intro x hne hx
  cases x with
  | source => exact absurd rfl hne
  | effect => exact trivial
  | characterized => exact hx.elim

/-- The source is the maximum at esse, as `perfectOfMaximum` and
`supremelyGoodOfMaximum` assume. -/
theorem maximum (a b : Bool) :
    IsMaximumIn (model a b).InAct (model a b).MoreIn (model a b).esse .source :=
  ⟨trivial, fun _ h => h.2 rfl⟩

/-- The consumers' genus premise: every maximum at esse causes the esse of every
other bearer in act of esse. Only the source is a maximum at esse. -/
theorem genus (a b : Bool) :
    MaximumInBeingCausesAllBeingsReading (model a b).InAct (model a b).MoreIn
      (model a b).CausesIn (model a b).esse := by
  intro m hm
  cases m with
  | source => exact esseCoverage a b
  | effect => exact (hm.2 Bearer.source ⟨rfl, by decide⟩).elim
  | characterized => exact hm.1.elim

/-- Goodness as actuality (`supremelyGoodOfMaximum`'s `hGoodness`) holds with
`GoodIn := InAct`. -/
theorem goodness (a b : Bool) :
    GoodnessIsActualityReading (model a b).InAct (model a b).InAct :=
  fun _ _ => Iff.rfl

/-- Both directions of the existence/esse calibration hold. -/
theorem existingAct (a b : Bool) :
    ExistingInActAt (model a b).history.ontic (model a b).InAct (model a b).esse () ∧
      ActOfEsseSufficesForExistenceAt (model a b).history.ontic (model a b).InAct
        (model a b).esse () := by
  constructor
  · intro x hx
    cases x with
    | source => exact trivial
    | effect => exact trivial
    | characterized => exact hx.elim
  · intro x hx
    cases x with
    | source => exact trivial
    | effect => exact trivial
    | characterized => exact hx.elim

theorem preexistence (a b : Bool) :
    PerfectionsOfEffectPreexistInCauseReading (model a b).InAct
      (model a b).CausesIn (model a b).esse := by
  intro c x r hc hx
  cases c with
  | effect => exact hc.elim
  | characterized => exact hc.elim
  | source =>
    cases x with
    | source => exact hc.elim
    | characterized => exact hc.elim
    | effect =>
      cases r with
      | esse => exact trivial
      | q => exact trivial
      | p => exact hx.elim

theorem transfer (a b : Bool) :
    UniversalCauseTransfersPerfections (model a b).InAct (model a b).CausesIn
      (model a b).esse := by
  intro c _ x r _ hc hx
  cases c with
  | effect => exact hc.elim
  | characterized => exact hc.elim
  | source =>
    cases x with
    | source => exact hc.elim
    | characterized => exact hc.elim
    | effect =>
      cases r with
      | esse => exact trivial
      | q => exact trivial
      | p => exact hx.elim

/-- The target fails in every row, at the characterized candidate and `p`. -/
theorem beingFails (a b : Bool) :
    ¬ ActualityOnlyInsofarAsBeingReading (model a b).InAct (model a b).esse :=
  fun h => h Bearer.characterized Respect.p trivial

/-- The calibration holds exactly when the edge to the characterized candidate is
absent. -/
theorem calibrated_iff (a b : Bool) :
    ActualCoveredEffectsExistAt (model a b) .source () ↔ b = false := by
  constructor
  · intro h
    cases b with
    | false => rfl
    | true => exact (h Bearer.characterized Respect.p (by decide) trivial rfl).elim
  · intro hb x r _ _ hc
    cases x with
    | source => exact trivial
    | effect => exact trivial
    | characterized =>
      cases r with
      | esse => exact hc.elim
      | q => exact hc.elim
      | p =>
        have hc' : b = true := hc
        exact absurd (hb.symm.trans hc') Bool.false_ne_true

/-- Full possession holds exactly when the source possesses `p`. -/
theorem perfect_iff (a b : Bool) :
    IsPerfect (model a b).InAct .source ↔ a = true := by
  constructor
  · intro h
    exact h Bearer.characterized Respect.p trivial
  · intro ha x r _
    cases r with
    | esse => exact trivial
    | q => exact trivial
    | p => exact ha

/-- Full causal coverage holds exactly when the edge to the characterized
candidate is present. -/
theorem coverage_iff (a b : Bool) :
    CausesEveryPerfectionOfOthers (model a b).InAct (model a b).CausesIn .source ↔
      b = true := by
  constructor
  · intro h
    exact h Bearer.characterized Respect.p (by decide) trivial
  · intro hb x r hne hx
    cases x with
    | source => exact absurd rfl hne
    | effect =>
      cases r with
      | esse => exact trivial
      | q => exact trivial
      | p => exact hx.elim
    | characterized =>
      cases r with
      | esse => exact hx.elim
      | q => exact hx.elim
      | p => exact hb

/-- Full possession without the target survives the calibration. -/
theorem perfectWithoutBeing :
    ActualCoveredEffectsExistAt (model true false) .source () ∧
      IsPerfect (model true false).InAct .source ∧
      ¬ ActualityOnlyInsofarAsBeingReading (model true false).InAct
        (model true false).esse :=
  ⟨(calibrated_iff true false).mpr rfl, (perfect_iff true false).mpr rfl,
    beingFails true false⟩

/-- Coverage, failure of the calibration and failure of the target are jointly
satisfiable with the background. That coverage without the target REQUIRES the
calibration to fail is the general contrapositive of `being_of_actualCoverage`
(given the source's esse, `ExistingInActAt` and excluded middle), not this model. -/
theorem coverageWithoutBeing :
    ¬ ActualCoveredEffectsExistAt (model true true) .source () ∧
      CausesEveryPerfectionOfOthers (model true true).InAct
        (model true true).CausesIn .source ∧
      ¬ ActualityOnlyInsofarAsBeingReading (model true true).InAct
        (model true true).esse :=
  ⟨fun h => Bool.false_ne_true ((calibrated_iff true true).mp h).symm,
    (coverage_iff true true).mpr rfl, beingFails true true⟩

end Controls

end TruthCore.Causality.CalibratedCoverage
