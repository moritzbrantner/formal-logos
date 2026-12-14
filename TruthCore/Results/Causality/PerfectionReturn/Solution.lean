module

public import TruthCore.Causality.PerfectionReturn
public import TruthCore.Causality.Round2PerfectionPrimacy

public import TruthCore.Results.Causality.SpineRivalsRootEsse.Solution
public import TruthCore.Results.Causality.UniversalPreexistence.Solution

@[expose] public section

namespace TruthCore.Results.Causality.PerfectionReturn

open TruthCore.Causality.PerfectionReturn
open TruthCore.Causality.CausalMapsBatch1 (NoMutualEfficientCausation)
open TruthCore.Causality.Round2PerfectionPrimacy (PerfectionCausingInAnotherIsEfficient)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.UniversalPreexistence (UniversalSourcePreexistence)
open TruthCore.Causality.GodMaximalCausal (MoreInIsAsymmetric)
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism

theorem transfer {W B T R : Type} (F : GradesFrame W B T R)
    (hPre : UniversalSourcePreexistence F)
    (hBeing : ActualityOnlyInsofarAsBeingReading F.InAct F.esse)
    (hGrades : GradesByApproachToAMaximumReading F.InAct F.MoreIn)
    (hGenus : MaximumInGenusCausesAllInGenusReading F.InAct F.MoreIn F.CausesIn)
    (hNo : NoReturn F) :
    UniversalCauseTransfersPerfections F.InAct F.CausesIn F.esse := by
  intro c hc x r hxc hcx hx
  have act := hPre c hc x r hxc hcx hx
  apply hGenus r c _ x hxc hx
  refine ⟨act, ?_⟩
  intro y hy
  obtain ⟨m, hm⟩ := hGrades r ⟨y, c, hy⟩
  have hmc : m ≠ c := by
    rintro rfl
    exact hm.2 y hy
  exact hNo c hc m r hmc (hc m hmc (hBeing m r hm.1)) hm.1
    (hGenus r m hm c (Ne.symm hmc) act)

theorem noReturn {W B T R : Type} (F : GradesFrame W B T R)
    (hTransfer : UniversalCauseTransfersPerfections F.InAct F.CausesIn F.esse)
    (hMore : CauseOfQualityInAnotherIsMoreSuchReading F.CausesIn F.MoreIn)
    (hAsym : MoreInIsAsymmetric F.MoreIn) :
    NoReturn F := by
  intro c hc x r hxc hcx hx hback
  exact hAsym r x c (hMore x c r hxc hback)
    (hMore c x r (Ne.symm hxc) (hTransfer c hc x r hxc hcx hx))

theorem fromEfficiency {W B T R : Type} (F : GradesFrame W B T R)
    (EfficientlyCausesIn : B → B → R → Prop)
    (hBridge : PerfectionCausingInAnotherIsEfficient F.CausesIn EfficientlyCausesIn)
    (hApart : NoMutualEfficientCausation EfficientlyCausesIn) :
    NoReturn F := by
  intro c _ x r hxc hcx _ hback
  exact hApart c x F.esse r (hBridge c x F.esse (Ne.symm hxc) hcx)
    (hBridge x c r hxc hback)

open TruthCore.Causality.SpineRivalsRootEsse (UniversalCauseLeavesPerfectionToSecondary)
open TruthCore.Results.Causality.SpineRivalsRootEsse (mereConservation_excludes)

/-- Worked application to the positive rival e3da0672. -/
theorem excludesSecondaryOnly {W B T R : Type} (F : GradesFrame W B T R)
    (hPre : UniversalSourcePreexistence F)
    (hBeing : ActualityOnlyInsofarAsBeingReading F.InAct F.esse)
    (hGrades : GradesByApproachToAMaximumReading F.InAct F.MoreIn)
    (hGenus : MaximumInGenusCausesAllInGenusReading F.InAct F.MoreIn F.CausesIn)
    (hNo : NoReturn F) :
    ¬ UniversalCauseLeavesPerfectionToSecondary F.InAct F.CausesIn F.esse :=
  fun h => mereConservation_excludes F.InAct F.CausesIn F.esse h
    (transfer F hPre hBeing hGrades hGenus hNo)

open TruthCore.Causality.PerfectionReturn.Control
open TruthCore.Causality.SpineRivalsRootEsse.Control (Tier tierMore conserveAct conserveCause)
open TruthCore.Results.Causality.SpineRivalsRootEsse
  (topIsMaximum topCausesAllBeing mereConservationSurvives)
open TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer
  (separator rival)

attribute [local instance] transferFourForallDecidable

private theorem finiteBackground (b : Bool) :
    TransferModelBackground b ∧ Common (table b) ∧
    GradesByApproachToAMaximumReading transferAct (transferMore b) := by
  have h : TransferModelBackground b := by
    cases b
    · exact rival.1
    · exact separator.1
  have hcopy := h
  obtain ⟨hg, hm, hb, hp, _⟩ := hcopy
  refine ⟨h, ⟨⟨UniversalPreexistence.universalPreexistenceOfPreexistence (table b) hp,
    hb, hm, ?_⟩, hg⟩, ?_⟩
  · intro r x y hxy hyx
    exact Nat.lt_asymm hxy hyx
  · intro r _
    cases b <;> cases r
    · exact ⟨.source, by unfold IsMaximumIn transferAct; decide⟩
    · exact ⟨.producer, by unfold IsMaximumIn transferAct; decide⟩
    · exact ⟨.source, by unfold IsMaximumIn transferAct; decide⟩
    · exact ⟨.source, by unfold IsMaximumIn transferAct; decide⟩

private theorem tierShared : Shared tiers := by
  refine ⟨fun _ _ _ _ _ _ _ => trivial, fun _ _ _ => trivial, ?_, ?_⟩
  · rintro y x r _ (⟨_, hy, hx⟩ | ⟨_, hy, hx⟩)
    · exact Or.inl ⟨hy, hx⟩
    · exact Or.inr ⟨hy, hx⟩
  · intro r x y
    change tierMore () x y → ¬ tierMore () y x
    cases x <;> cases y <;> simp [tierMore]

private theorem tierNoReturn : NoReturn tiers := by
  intro c _ x r hne hesse _ hback
  change conserveCause c x false at hesse
  change conserveCause x c r at hback
  rcases hesse with ⟨_, rfl, _⟩ | ⟨h, _⟩
  · rcases hback with ⟨_, he, _⟩ | ⟨_, _, he⟩
    · exact hne he
    · contradiction
  · contradiction

private theorem infiniteCommon : Common unbounded := by
  refine ⟨⟨fun _ _ _ _ _ _ _ => trivial, fun _ _ _ => trivial, ?_, ?_⟩, ?_⟩
  · intro y x r _ h
    cases r
    · exact h
    · exact (show y = x + 1 from h.2) ▸ Nat.lt_succ_self x
  · intro r x y hxy hyx
    cases r
    · exact hxy.2 hyx.1
    · exact Nat.lt_asymm hxy hyx
  · intro r m hm
    cases r
    · have he : m = 0 := by
        cases m
        · rfl
        · exact (hm.2 0 ⟨rfl, Nat.succ_ne_zero _⟩).elim
      subst m
      exact fun _ hx _ => ⟨rfl, hx⟩
    · exact (hm.2 (m + 1) (Nat.lt_succ_self m)).elim

private theorem infiniteNoReturn : NoReturn unbounded := by
  intro c _ x r hxc he _ hback
  obtain ⟨hc, hx⟩ : c = 0 ∧ x ≠ 0 := he
  cases r
  · exact hx hback.1
  · exact hback.1 hc

theorem checks : Control.Checks := by
  have concurrent : NoMutualEfficientCausation (transferCause true) := by
    unfold NoMutualEfficientCausation
    decide
  have both := fromEfficiency (table true) (transferCause true)
    (fun _ _ _ _ h => h) concurrent
  have second : UniversalCauseLeavesPerfectionToSecondary transferAct
      (transferCause false) false :=
    ⟨.source, .recipient, true, .producer, rival.1.2.2.2.2.2.1, by decide,
      by decide, trivial, by decide, by decide, by decide⟩
  have third := mereConservationSurvives.1
  have fourth : UniversalCauseLeavesPerfectionToSecondary
      unbounded.InAct unbounded.CausesIn unbounded.esse :=
    ⟨0, 1, true, 2, fun _ hx _ => ⟨rfl, hx⟩, by decide, ⟨rfl, by decide⟩,
      trivial, fun h => Nat.noConfusion h.2, by decide, ⟨by decide, rfl⟩⟩
  refine ⟨finiteBackground, ⟨both, separator.2.2.1⟩,
    ⟨by decide, by decide, second, ?_, rival.2⟩,
    ⟨tierShared, tierNoReturn, fun _ _ => ⟨.top, topIsMaximum⟩, ?_, ?_, third,
      mereConservation_excludes _ _ _ third⟩,
    ⟨infiniteCommon, infiniteNoReturn, ?_, ?_, fourth,
      mereConservation_excludes _ _ _ fourth⟩⟩
  · intro h
    exact h .source rival.1.2.2.2.2.2.1 .producer true (by decide)
      (by change transferCause false .source .producer false; decide) trivial
      (by change transferCause false .producer .source true; decide)
  · intro m hm
    cases m
    · exact topCausesAllBeing
    · exact (hm.2 .top (Or.inl ⟨rfl, by decide⟩)).elim
    · exact (hm.2 .top (Or.inl ⟨rfl, by decide⟩)).elim
  · intro h
    have bad : conserveCause .top .made true := h true .top topIsMaximum .made (by decide) trivial
    simp [conserveCause] at bad
  · exact fun _ => ⟨0, trivial, fun _ h => h.2 rfl⟩
  · intro h
    obtain ⟨m, hm⟩ := h true ⟨1, 0, Nat.zero_lt_one⟩
    exact hm.2 (m + 1) (Nat.lt_succ_self m)

end TruthCore.Results.Causality.PerfectionReturn
