module

public import TruthCore.Causality.ComposerTemporalDefinitionFork
public import TruthCore.Causality.JointGroups
public import TruthCore.Explanation.ExistencePSR
public import TruthCore.Epistemology.UltimateExplanation

/-!
# Relating lemmas for the #2323 declaration-only re-points

Carrier slice 3 (#2323, `docs/notes/carrier-senses-2242.md`) re-pointed
several senses from a Type-valued structure or inductive to the declaration
that carries their meaning. The re-point rule
(`docs/decisions/2026-11-29-01-misregistered-senses.md`) asks for lemmas
relating each new declaration to the old one and to the senses it was confused
with. This module states them for the re-points whose new declaration is not a
bare field projection of the old structure; for a pure projection the
projection's type is that relation (#2414). Nothing here is a registered
result, and no lemma asserts that any interpretation applies to reality.

* `ComposerTemporalDefinitionFork.Temporal` (UNITING_CAUSE_VERSUS_EFFICIENT_CAUSE_4)
  is a definition over the `Frame` profile. `temporal_iff` unfolds it;
  `current_temporal` shows the selected-time reading `Current` implies it;
  `temporal_not_current` shows the converse can fail, so the converse is the
  separate commitment `GlobalPersistence` (from which the frozen result
  `PersistenceStrength` derives `UniterPersistence`). `temporalDefinition_iff`
  records that the calibration claim `TemporalDefinition` is a claim about the
  `Attributed` primitive, not sense 4 itself.
* `UltimateExplanation.Follows` (ONTIC_GROUNDING_LOCAL_LAW_SATISFACTION_PREDICTIVE_2)
  is a predicate of a trace under a `Profile`. `follows_iff` unfolds it, and
  `follows_unique_of_deterministic` relates it to the conditional-uniqueness
  reading `Deterministic` that the shared definition also names: under a
  deterministic profile at most one trace follows it.
* `JointGroups.Exercise` (SHARED_GROUP_RECORD_FOR_FACT_GROUNDS_2) is a separate
  structure containing a `Groups` record as its field `groups`, not a field of
  `Groups`. `exercise_jointlySufficient_iff` shows the exercise reading is
  stated through the record's members and effect; `groups_underdetermine_exercise`
  shows the `Groups` record does not fix the exercise content: scenario
  occurrence varies independently of it, so joint sufficiency can differ over
  one record. A separate reason for the re-point, which no lemma here shows, is
  that sense 1's `AutonomousFullGround` is also stated over `Groups`, so the bare
  record did not distinguish the two uses.
* `ExistencePSR.Model.explains` (DEPENDENCE_SOURCE_AND_WARRANT_ACROSS_REGRESS_6,
  REASON_OR_CAUSE_OF_EXISTENCE_1) is a field of `Model` whose type relates
  `Reason` tokens (the old declaration) to existence facts at a world.
  `explains_free_over_ontic` shows that the ontology, including its causal
  relation `Ontic.Causes` (the cause sense REASON_OR_CAUSE_OF_EXISTENCE_2 is
  stated with), leaves `explains` unconstrained as a structure; `Sound`
  constrains it only through `ExistsAt`.

Analyst formulation, attribution deferred.
-/

@[expose] public section

namespace TruthCore.Causality.CarrierRepointLinks

section Temporal
open TruthCore.Causality.ComposerTemporalDefinitionFork

theorem temporal_iff (f : Frame) (c x : f.Being) (r : f.Respect) :
    Temporal f c x r ↔ ∃ t, f.EfficientAt t c x r :=
  Iff.rfl

theorem current_temporal (f : Frame) (c x : f.Being) (r : f.Respect)
    (h : Current f c x r) : Temporal f c x r :=
  ⟨f.now, h⟩

theorem temporalDefinition_iff (f : Frame) :
    TemporalDefinition f ↔ ∀ c x r, f.Attributed c x r ↔ Temporal f c x r :=
  Iff.rfl

/-- A past-only activity frame: efficient activity at the earlier time and
none at the selected time. -/
def pastOnly : Frame.{0,0,0} where
  Being := Unit
  Respect := Unit
  Time := Bool
  now := true
  EfficientAt t _ _ _ := t = false
  Attributed _ _ _ := True
  Unites _ _ _ _ := True

theorem temporal_not_current :
    Temporal pastOnly () () () ∧ ¬ Current pastOnly () () () :=
  ⟨⟨false, rfl⟩, fun h => Bool.noConfusion h⟩

theorem not_globalPersistence_pastOnly : ¬ GlobalPersistence pastOnly :=
  fun h => temporal_not_current.2 (h () () () temporal_not_current.1)

end Temporal

section Follows
open TruthCore.Epistemology.UltimateExplanation
open TruthCore.Modern.Hume.Induction

theorem follows_iff (p : Profile) (f : Trace) :
    Follows p f ↔ f 0 = p.initial ∧ ∀ t, p.step t (f t) (f (t+1)) :=
  Iff.rfl

theorem follows_unique_of_deterministic (p : Profile) (hd : Deterministic p)
    (f g : Trace) (hf : Follows p f) (hg : Follows p g) : f = g := by
  funext n
  induction n with
  | zero => exact hf.1.trans hg.1.symm
  | succ n ih =>
    have h1 := hf.2 n
    have h2 := hg.2 n
    rw [ih] at h1
    exact hd n (g n) (f (n+1)) (g (n+1)) h1 h2

end Follows

section Exercise
open TruthCore.Causality.JointGroups

theorem exercise_jointlySufficient_iff {B E G S : Type} (m : Exercise B E G S) (g : G) :
    m.jointlySufficient g ↔
      ∀ s, m.allowed s → (∀ e ∈ m.groups.members g, m.occurs s e) →
        m.occurs s (m.groups.effect g) :=
  Iff.rfl

/-- One group with no contributors or enablers and effect `()`. -/
def emptyGroups : Groups Unit Unit where
  contributors _ := ∅
  enablers _ := ∅
  effect _ := ()
  admitted _ := True

def occurring : Exercise Unit Unit Unit Unit where
  groups := emptyGroups
  bearer _ := ()
  occurs _ _ := True
  allowed _ := True
  actual := ()
  exercised _ := True

def absent : Exercise Unit Unit Unit Unit where
  groups := emptyGroups
  bearer _ := ()
  occurs _ _ := False
  allowed _ := True
  actual := ()
  exercised _ := False

theorem groups_underdetermine_exercise :
    occurring.groups = absent.groups ∧
      occurring.jointlySufficient () ∧ ¬ absent.jointlySufficient () := by
  refine ⟨rfl, fun _ _ _ => trivial, fun h => h () trivial ?_⟩
  intro e he
  simp [absent, emptyGroups, Groups.members] at he

end Exercise

section Explains
open TruthCore.Explanation.ExistencePSR
open TruthCore.German.Kant.CosmologicalInference

theorem explains_free_over_ontic {W B : Type} (o : Ontic W B) (w : W)
    (r : Reason B) (e : ExistenceFact B) :
    ∃ m₁ m₂ : Model W B, m₁.ontic = o ∧ m₂.ontic = o ∧
      m₁.explains w r e ∧ ¬ m₂.explains w r e :=
  ⟨⟨o, fun _ _ _ => True⟩, ⟨o, fun _ _ _ => False⟩, rfl, rfl, trivial, id⟩

end Explains

end TruthCore.Causality.CarrierRepointLinks
