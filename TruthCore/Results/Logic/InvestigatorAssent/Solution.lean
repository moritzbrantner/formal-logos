module

public import TruthCore.Logic.InvestigatorAssent
public import TruthCore.Results.Logic.ThresholdBelief.Solution
public import TruthCore.Results.Logic.EpistemicAccuracy.Solution
public import TruthCore.Results.Causality.DirectRootSupply.Solution
import Mathlib.Tactic.FinCases

@[expose] public section
namespace TruthCore.Results.Logic.InvestigatorAssent
open MeasureTheory Set
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Case.Catholicism
open TruthCore.Logic.EpistemicAccuracy (error)
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.EpistemicAuthority
open TruthCore.Logic.ThresholdBelief
open TruthCore.Logic.InvestigatorAssent

private theorem wins {q k : ℝ} (upper : k ≤ 1/2) (small : 1 - q < k) : Wins q k := by
  norm_num [Wins, error]
  constructor <;> linarith

/-- Apply the finite intersection bound to the residual error events.
An alternative meeting the shared condition and avoiding each residual
failure satisfies every premise. -/
private theorem joint {Ω I : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype I] (μ : Measure Ω) (k : ℝ)
    (S : Set Ω) (A : I → Set Ω) (h : Budget μ k S A) :
    1 - μ.real (⋂ i, A i) < k := by
  obtain ⟨prob, _, _, bound⟩ := h
  let := prob
  let D := ⋂ i, (A i ∪ Sᶜ)
  have residual := ThresholdBelief.support.1 Ω μ I (fun i => A i ∪ Sᶜ)
  have covers : S ∩ D ⊆ ⋂ i, A i := by
    intro x hx
    exact mem_iInter.mpr fun i => (mem_iInter.mp hx.2 i).resolve_right (fun hn => hn hx.1)
  have mass := measureReal_mono (μ := μ) covers
  have split := measureReal_union_add_inter (μ := μ) (s := S) (Set.toFinite D).measurableSet
  have cap := measureReal_mono (μ := μ) (subset_univ (S ∪ D))
  rw [probReal_univ] at cap
  linarith only [bound, residual, mass, split, cap]

private theorem reason {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℝ}
    {f : Frame} {a : f.Agent} {r : f.Consideration} {aims : f.Preference → Prop}
    {code : Set Ω → f.Content} {actual : Ω}
    (standard : Standard μ k f a r aims code actual)
    (ordinary : OrdinaryDefinition f) (goal : GoalRelativeForce f aims)
    (E : Set Ω) (win : Wins (μ.real E) k) : ForBelief f a r code E := by
  obtain ⟨_, assess, applies, favors⟩ := standard.2 E
  have role : EpistemicRole f a r (f.believe (code E)) :=
    ⟨by rw [f.beliefAbout]; exact assess, applies, favors.mpr win⟩
  refine ⟨⟨(ordinary a r _).mpr role, role⟩, (goal a r _ _).mpr ⟨role, standard.1⟩, ?_⟩
  intro h
  have opposite := (standard.2 Eᶜ).2.2.2.mp ((goal a r _ _).mp h).1.2.2
  rw [measureReal_compl (Set.toFinite E).measurableSet, probReal_univ] at opposite
  have yes := win.1
  have no := opposite.1
  norm_num [error] at yes no
  linarith only [yes, no]

theorem assent {Ω W B V T R : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (m : Ω → Profile W B) (w : Ω → W)
    (G : Ω → GradesFrame V B T R) (part : Ω → B → B → Prop) (name : Ω → B → Prop)
    (μ : Measure Ω) (k : ℝ) (S : Set Ω)
    (f : Frame) (a : f.Agent) (r : f.Consideration) (aims : f.Preference → Prop)
    (code : Set Ω → f.Content) (actual : Ω)
    (bound : Budget μ k S (inputs m w G part name))
    (standard : Standard μ k f a r aims code actual)
    (ordinary : OrdinaryDefinition f) (goal : GoalRelativeForce f aims) :
    Verdict μ k f a r code actual (inputs m w G part name) {s | GodExists (name s)} := by
  let A := inputs m w G part name
  let C := {s | GodExists (name s)}
  have reach : (⋂ i, A i) ⊆ C := by
    intro s hs
    have h := mem_iInter.mp hs
    exact TruthCore.Results.Causality.DirectRootSupply.godExists (m s) (w s) (G s)
      (part s) (name s) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10)
  let := bound.1
  have all := joint μ k S A bound
  have better (E : Set Ω) (sub : (⋂ i, A i) ⊆ E) : Wins (μ.real E) k :=
    wins bound.2.2.1 (lt_of_le_of_lt (sub_le_sub_left (measureReal_mono sub) 1) all)
  have favor := reason standard ordinary goal
  refine ⟨fun i => favor _ (better _ (iInter_subset A i)),
    favor _ (better _ (Subset.refl _)), favor C (better C reach), better C reach,
    (standard.2 C).1, ?_⟩
  intro less
  change μ.real C < 1 at less
  have gap := EpistemicAccuracy.regret (μ.real C) 1
  apply sub_pos.mp
  rw [gap]
  exact sq_pos_of_pos (sub_pos.mpr less)


open TruthCore.Logic.InvestigatorAssent.Control

open TruthCore.Causality.DirectRootSupply.Control (frame part)
open TruthCore.Causality.RetainedGround.Model (fork)

private theorem controlEvents : question = {true} ∧
    ∀ i, events i = if i = 3 then question else univ := by
  obtain ⟨em, root, _, ⟨yes, genus, first, _, _, named⟩, _,
    ⟨no, missing, second, _, _, empty⟩⟩ := TruthCore.Results.Causality.DirectRootSupply.tests
  have q : question = {true} := by
    ext b
    cases b
    · exact iff_of_false empty (by decide)
    · exact iff_of_true named rfl
  refine ⟨q, ?_⟩
  have rest (b : Bool) (i : Fin 11) (ne : i ≠ 3) : b ∈ events i := by
    have other : TruthCore.Causality.DirectRootSupply.Control.Other (frame b false) (names b) := by
      cases b
      · exact no
      · exact yes
    have prior : TruthCore.Causality.NecessaryConcreteRouteBridge.SimplyPriorIsActualConcreteGround
        fork none (frame b false).PriorSimply := by
      cases b
      · exact second
      · exact first
    obtain ⟨existsAct, path, approach, being, transfer, component, full⟩ := other
    fin_cases i
    · exact root
    · exact em
    · exact prior
    · exact (ne rfl).elim
    · exact existsAct
    · exact path
    · exact approach
    · exact being
    · exact transfer
    · exact component
    · exact full
  intro i
  split
  · next h =>
      subst i
      ext b
      cases b
      · exact iff_of_false missing empty
      · exact iff_of_true genus named
  · next h => exact eq_univ_of_forall fun b => rest b i h

theorem tests : Control.Tests := by
  obtain ⟨prob, heavy, _, _, _, _, light, _⟩ := ThresholdBelief.skewSurvivor
  let := prob
  obtain ⟨q, ev⟩ := controlEvents
  have bound : Budget skew (1/10) univ events := by
    refine ⟨prob, by norm_num, by norm_num, ?_⟩
    have loss (i : Fin 11) : 1 - skew.real (events i ∪ univᶜ) =
        if i = 3 then (1:ℝ)/20 else 0 := by
      rw [ev i, compl_univ, union_empty]
      split
      · rw [q, heavy]
        norm_num
      · rw [probReal_univ, sub_self]
    simp_rw [loss]
    rw [probReal_univ]
    norm_num
  have ordinary : OrdinaryDefinition (investigator (1/10)) := by
    intro _ _ _
    exact ⟨fun h => ⟨trivial, trivial, h⟩, fun h => h.2.2⟩
  have goal : GoalRelativeForce (investigator (1/10)) accuracyAim := by
    intro _ _ _ _
    exact ⟨fun h => ⟨⟨trivial, trivial, h.1⟩, h.2⟩, fun h => ⟨h.1.2.2, h.2⟩⟩
  have std : Standard skew (1/10) (investigator (1/10)) () () accuracyAim id false :=
    ⟨rfl, fun _ => ⟨Iff.rfl, trivial, trivial, Iff.rfl⟩⟩
  have verdict := assent (fun _ => fork) (fun _ => none) (fun b => frame b false)
    (fun _ => part) names skew (1/10) univ (investigator (1/10)) () () accuracyAim id false
    bound std ordinary goal
  refine ⟨q, ev, bound, ordinary, goal, std, verdict, by rw [q]; decide, light, ?_, ?_, ?_⟩
  · have swap : ({b | GodExists (names (!b))} : Set Bool)ᶜ = question := by
      ext b
      change ((!b) ∉ question) ↔ b ∈ question
      rw [q]
      cases b <;> decide
    rw [swap]
    exact verdict.2.2.1
  · intro k _ h
    norm_num [q, heavy, error]
    constructor <;> linarith
  · intro k pos cap
    obtain ⟨N, size, _, tickets, impossible⟩ :=
      ThresholdBelief.uniformBoundary.2 (1-k/2) (by linarith) (by linarith)
    refine ⟨N, size, ?_, impossible⟩
    intro i
    have h := tickets i
    unfold Accepted at h
    exact wins cap (by linarith)

end TruthCore.Results.Logic.InvestigatorAssent
