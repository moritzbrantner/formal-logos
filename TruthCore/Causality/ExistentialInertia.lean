module

public import TruthCore.Causality.FrameAdapters

/-!
# Existential inertia: the extrinsic and the persistence-power readings

Analyst formulation, attribution deferred: no claim states either definition.
Schmid 2021 (read in the corpus, passage `SCHMID-INERTIA-REPLY-3-ARTICLE`)
motivates the extrinsic reading and Feser's circularity reply (passage
`FESER-INERTIA-REPLY-2021-ARTICLE`) names the persistence-power one; their
assessment is in attempt `05bc2722-960f-4ea4-bf1a-f92bb9a77af9`.

*Existential inertia* is a thing's persisting in being with no other thing
giving it being then. The corpus already separates two variants as rival
interpretations of the concurrent-actualization premises
(`ConcurrentActualization.Control.Certificate`, parts 1 and 2), but had no
predicate for either. This module types them over the shared causality frame (owner decision
2026-11-19, #1784): the frame's temporal history (`F.history`) and its
primitive `F.GivesAt` (definition `158301bc`, GIVER_OF_BEING_1, strict
esse-giving reading). No new primitive is introduced, and the frame's
`CausesIn` field is not used. The checks below run on frames built from the
existing `SustainingCausation` and `ConcurrentActualization` controls and use
the adapters of `FrameAdapters` (`giving`, `ConcurrentlyActualized`).

* **Extrinsic inertia** (`PersistsWithNoGiver`): `x` is present at `t`, was
  present at an earlier moment, and nothing gives `x` being at `t`.
* **Persistence-power inertia** (`PersistsBySelfGivingAlone`): `x` is present
  at `t`, was present at an earlier moment, gives itself being at `t`, and
  nothing other than `x` gives it being at `t`.

Both deny that something *other* than `x` gives it being at `t`; they differ in
whether anything gives it being then. Neither is Newtonian inertia, a body's
perseverance in a state of rest or uniform motion (definition `fc8cc73a`,
`Alternatives.Inertia`): that concerns a state of motion, not being, and no
argument passes between the two (disambiguation INERTIA).

*Structural properties.* Both are per-moment and per-history; neither says
why the thing persists (the inertialist explanation by earlier presence and no
inducer of cessation is `TimeSymmetricGiving.originOrInertia`, definition
`8c20c988`, a separate explanation relation), and neither says that the thing
has no cause of being in the tenseless sense (`CausesIn … esse`): extrinsic
inertia at a later moment is compatible with an originating cause at an
earlier one. The two are exclusive at one moment (the examples below), and the
examples check that each is satisfiable and that each falsifies one version of
concurrent actualization. Applicability to anything real remains OPEN.
-/

@[expose] public section

namespace TruthCore.Causality.ExistentialInertia

open TruthCore.Causality.Frame (CausalityFrame)

variable {W B T R : Type}

/-- `x` persists at `t` in world `v` of the frame's history: it is present at
`t` and at some earlier moment. -/
def PersistsAt [Preorder T] (F : CausalityFrame W B T R) (v : W) (x : B) (t : T) : Prop :=
  F.history.IsAt v x t ∧ ∃ s, s < t ∧ F.history.IsAt v x s

/-- INERTIA_2, extrinsic reading: `x` persists at `t` and nothing gives `x`
being at `t`. -/
def PersistsWithNoGiver [Preorder T] (F : CausalityFrame W B T R) (v : W) (x : B) (t : T) :
    Prop :=
  PersistsAt F v x t ∧ ∀ g, ¬ F.GivesAt v g x t

/-- INERTIA_3, persistence-power reading: `x` persists at `t`, gives itself
being at `t`, and whatever gives `x` being at `t` is `x` itself. -/
def PersistsBySelfGivingAlone [Preorder T] (F : CausalityFrame W B T R) (v : W) (x : B)
    (t : T) : Prop :=
  PersistsAt F v x t ∧ F.GivesAt v x x t ∧ ∀ g, F.GivesAt v g x t → g = x

/-! ## Checked facts about the two readings (not registered results) -/

/-- The readings exclude each other at one moment. -/
example [Preorder T] (F : CausalityFrame W B T R) (v : W) (x : B) (t : T) :
    ¬ (PersistsWithNoGiver F v x t ∧ PersistsBySelfGivingAlone F v x t) :=
  fun ⟨⟨_, hNo⟩, ⟨_, hSelf, _⟩⟩ => hNo x hSelf

/-- Extrinsic inertia of a thing with received esse falsifies the weak
concurrent actualization over the frame. -/
example {P : Type} [Preorder T] (F : CausalityFrame W B T R) (EsseReceivedIn : B → P → Prop)
    (v : W) (x : B) (t : T) (z : P) (hz : EsseReceivedIn x z)
    (hI : PersistsWithNoGiver F v x t) :
    ¬ FrameAdapters.ConcurrentlyActualized F EsseReceivedIn := fun hC =>
  let ⟨g, hg⟩ := hC v x t z hz hI.1.1
  hI.2 g hg

/-- Persistence-power inertia of a thing with received esse falsifies the
strong concurrent actualization (a giver other than the thing) over the frame.
It does not by itself falsify the weak version: at that moment the thing has
a giver, itself. -/
example {P : Type} [Preorder T] (F : CausalityFrame W B T R) (EsseReceivedIn : B → P → Prop)
    (v : W) (x : B) (t : T) (z : P) (hz : EsseReceivedIn x z)
    (hI : PersistsBySelfGivingAlone F v x t) :
    ¬ ConcurrentActualization.ConcurrentlyActualizedByAnother F.history
      (FrameAdapters.giving F) EsseReceivedIn := fun hC =>
  let ⟨g, hne, hg⟩ := hC v x t z hz hI.1.1
  hne (hI.2.2 g hg)

/-- A frame from a control history and giving, with no causes of being,
moving, dependence or priority. -/
def controlFrame {W B T : Type} (h : TruthCore.Modal.TemporalHistory.History W B T)
    (G : SustainingCausation.BeingGiving W B T) : CausalityFrame W B T Unit where
  history := h
  GivesAt := G.GivesAt
  CausesIn := fun _ _ _ => False
  MovesIn := fun _ _ _ => False
  DependsForBeing := fun _ _ => False
  PriorSimply := fun _ _ => False
  esse := ()

/-- Satisfiable: in the existing extrinsic-inertia control, `false` persists
at time `2` with no giver. -/
example : PersistsWithNoGiver (controlFrame SustainingCausation.Control.inertia
    SustainingCausation.Control.inertiaGiving) () false 2 := by
  refine ⟨⟨Or.inr ⟨rfl, by decide⟩, 1, by decide, Or.inr ⟨rfl, le_refl 1⟩⟩, ?_⟩
  rintro g ⟨-, -, h2⟩
  exact absurd h2 (by decide)

/-- Satisfiable: in the existing persistence-power control, `false` persists
at time `2` giving itself being alone. -/
example : PersistsBySelfGivingAlone (controlFrame SustainingCausation.Control.inertia
    ConcurrentActualization.Control.selfGiving) () false 2 := by
  refine ⟨⟨Or.inr ⟨rfl, by decide⟩, 1, by decide, Or.inr ⟨rfl, le_refl 1⟩⟩,
    ⟨rfl, Or.inr ⟨rfl, by decide⟩⟩, ?_⟩
  rintro g ⟨-, ⟨-, h2⟩ | ⟨hg, -⟩⟩
  · exact absurd h2 (by decide)
  · exact hg

end TruthCore.Causality.ExistentialInertia
