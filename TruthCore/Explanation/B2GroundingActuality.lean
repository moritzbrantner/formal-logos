module

public import TruthCore.Results.Explanation.BruteContingencyParity.Solution
public import TruthCore.Results.Causality.ReceivedEsseActualGiver.Solution

/-!
# The actuality requirement of the B2 grounding route

Analyst scope boundary for result 19260537, attribution deferred. Existentially
closing its `concrete` and `grounds` parameters yields exactly the requirement
that every contingent target has a distinct esse-cause existing at the selected
world. Plain B2 does not require that presence. The existing, separately stated
`UnitingCausesPresent` interface suffices to recover it; no actuality condition
is added to the shared frame or to the original B2 statement.

The converse witness below sets `concrete := True` and interprets grounding as
distinct esse-causation. This is a formal characterization of the quantified
bundle, not an intended interpretation or an independent warrant for that
bridge. It licenses no `restates_conclusion` marker. The absent-source control
is an omission model of the unconstrained frame, not a claim that a nonexistent
source can productively explain an actual being.
-/

@[expose] public section

namespace TruthCore.Explanation.B2GroundingActuality

open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Causality.ReceivedEsseActualGiver (ContingentHasActualEsseGiverAt)
open TruthCore.Causality.ReceivedEsseActualGiver.Control (absentSourceFrame)
open TruthCore.Causality.FirstMoverNecessity (ContingentHasDistinctEsseCause groundProfile)
open TruthCore.Causality.BruteFoundationBoundary (EveryContingentGroundedAt)
open TruthCore.Causality.GradedSupportFoundation (ActualGroundIsDistinctEsseCause)
open TruthCore.Causality.UnderivedNonComposite (UnitingCausesPresent)
open TruthCore.Explanation.BruteContingencyParity (ContingentsConcrete)
open TruthCore.German.Kant.CosmologicalInference (ContingentAt)

variable {W B T R : Type}

/-- Existential closure of the exact three premises of result 19260537. No
intended meaning of the selected grounding relation is fixed by this closure. -/
def SomeGroundingClosureBundle (F : CausalityFrame W B T R) (w : W) : Prop :=
  ∃ concrete : B → Prop, ∃ grounds : W → B → B → Prop,
    ContingentsConcrete F concrete w ∧
    EveryContingentGroundedAt (groundProfile F concrete grounds) w ∧
    ActualGroundIsDistinctEsseCause (groundProfile F concrete grounds) w F.CausesIn F.esse

/-- The precise content of the unpinned grounding bundle. Its forward direction
retains the existence of the SAME ground obtained by the original closure;
the converse is the explicitly causal witness, not independent grounding. -/
theorem groundingClosure_iff (F : CausalityFrame W B T R) (w : W) :
    SomeGroundingClosureBundle F w ↔ ContingentHasActualEsseGiverAt F w := by
  constructor
  · rintro ⟨concrete, grounds, hConcrete, hClosure, hBridge⟩ x hx
    have hxc := hConcrete x hx
    obtain ⟨c, hcc, hcw, hGround⟩ := hClosure x hxc hx.1 hx
    obtain ⟨hne, hc⟩ := hBridge c x ⟨hcc, hcw⟩ ⟨hxc, hx.1⟩ hGround
    exact ⟨c, hne, hcw, hc⟩
  · intro h
    refine ⟨fun _ => True, fun _ c x => c ≠ x ∧ F.CausesIn c x F.esse, ?_, ?_, ?_⟩
    · intro x hx
      trivial
    · intro x _ _ hx
      obtain ⟨c, hne, hcw, hc⟩ := h x hx
      exact ⟨c, True.intro, hcw, hne, hc⟩
    · intro c x _ _ hc
      exact hc

/-- Existing cause actuality is a sufficient additional premise. It is stronger
than needed: it makes every distinct esse-cause of an existent present, whereas
the characterization needs one present witness per contingent target. -/
theorem existingCauseOfB2AndPresence (F : CausalityFrame W B T R) (w : W)
    (hB2 : ContingentHasDistinctEsseCause F w)
    (hPresent : UnitingCausesPresent F.history.ontic F.CausesIn F.esse w) :
    ContingentHasActualEsseGiverAt F w := by
  intro x hx
  obtain ⟨c, hne, hc⟩ := hB2 x hx
  exact ⟨c, hne, hPresent c x hx.1 hne hc, hc⟩

/-- With the existing presence premise the failed converse is repaired. This
asserts a selectable formal grounding relation, not that an independently
specified grounding relation has the required properties. -/
theorem groundingClosureOfB2AndPresence (F : CausalityFrame W B T R) (w : W)
    (hB2 : ContingentHasDistinctEsseCause F w)
    (hPresent : UnitingCausesPresent F.history.ontic F.CausesIn F.esse w) :
    SomeGroundingClosureBundle F w :=
  (groundingClosure_iff F w).mpr (existingCauseOfB2AndPresence F w hB2 hPresent)

/-- The existing absent-source countermodel of `ReceivedEsseActualGiver`
refutes every choice of `concrete` and `grounds` for this bundle. No new
ontology or copy of the countermodel is needed. -/
theorem absentSourceNoGroundingBundle : ¬ SomeGroundingClosureBundle absentSourceFrame true := by
  have h := TruthCore.Results.Causality.ReceivedEsseActualGiver.absentSourceSeparatesB2FromActualGiver
  exact fun hBundle => h.2.2.1 ((groundingClosure_iff absentSourceFrame true).mp hBundle)

/-- The closure's exact content, the sufficient existing actuality bridge, and
its nonvacuous strictness over plain B2. All scopes retain the same frame,
world, contingent target and esse-cause relation. -/
def Certificate : Prop :=
  (∀ (W B T R : Type) (F : CausalityFrame W B T R) (w : W),
    SomeGroundingClosureBundle F w ↔ ContingentHasActualEsseGiverAt F w) ∧
  (∀ (W B T R : Type) (F : CausalityFrame W B T R) (w : W),
    ContingentHasDistinctEsseCause F w →
    UnitingCausesPresent F.history.ontic F.CausesIn F.esse w →
    SomeGroundingClosureBundle F w) ∧
  (ContingentAt absentSourceFrame.history.ontic true true ∧
    ContingentHasDistinctEsseCause absentSourceFrame true ∧
    ¬ SomeGroundingClosureBundle absentSourceFrame true ∧
    ¬ UnitingCausesPresent absentSourceFrame.history.ontic
      absentSourceFrame.CausesIn absentSourceFrame.esse true)

theorem certificate : Certificate := by
  have h := TruthCore.Results.Causality.ReceivedEsseActualGiver.absentSourceSeparatesB2FromActualGiver
  exact ⟨fun _ _ _ _ => groundingClosure_iff,
    fun _ _ _ _ => groundingClosureOfB2AndPresence,
    h.1, h.2.1, absentSourceNoGroundingBundle, h.2.2.2⟩

end TruthCore.Explanation.B2GroundingActuality
