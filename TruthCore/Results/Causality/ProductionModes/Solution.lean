module

public import TruthCore.Causality.ProductionModes

@[expose] public section

namespace TruthCore.Results.Causality.ProductionModes
open TruthCore.Modal.TemporalHistory
open TruthCore.German.Kant.CosmologicalInference
open TruthCore.Modal.NecessaryContingentActivity
open TruthCore.Causality.SustainingCausation
open TruthCore.Causality.ConcurrentActualization
open TruthCore.Causality.ProductionModes
open TruthCore.Causality.ProductionModes.Control

/-- In `begun`, the effect begins at time `1` at world `true`. -/
theorem effectBegins : BeginsAt begun true .effect 1 := by
  refine ⟨Or.inr ⟨rfl, Or.inr ⟨rfl, le_refl 1⟩⟩, ?_⟩
  intro s hs hp
  rcases hp with h | ⟨_, h | ⟨_, h1⟩⟩
  · cases h
  · cases h
  · omega

/-- In `begun`, the effect is present at time `2` at world `true`. -/
theorem effectAtTwo : begun.IsAt true .effect 2 :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, by decide⟩⟩

/-- Giving at onset only does not conserve the effect. -/
theorem onsetNotSustaining : ¬ SustainsBeing begun onsetGiving true .source .effect := by
  rintro ⟨_, hAll⟩
  exact absurd (hAll 2 effectAtTwo).2.2.2 (by decide)

/-- With giving at onset only, the weak sustaining reading fails. -/
theorem onsetNotWeakSustaining :
    ¬ CausingAnothersBeingIsSustaining begun onsetGiving sourceCausesEffect () := by
  intro hS
  exact onsetNotSustaining (hS true .source .effect (by decide) ⟨rfl, rfl⟩ ⟨1, effectBegins.1⟩)

/-- Giving at every moment from onset conserves the effect. -/
theorem fromOnsetSustains : SustainsBeing begun fromOnsetGiving true .source .effect := by
  refine ⟨⟨1, effectBegins.1⟩, ?_⟩
  intro t ht
  rcases ht with h | ⟨_, h | ⟨_, h1⟩⟩
  · cases h
  · cases h
  · exact ⟨rfl, rfl, rfl, h1⟩

theorem begunCoherent : CoherentAtNow begun := by
  intro w x
  constructor
  · rintro (h | ⟨hw, h | h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hw, Or.inr ⟨h, le_refl (1 : Int)⟩⟩
    · exact Or.inr ⟨hw, Or.inl h⟩
  · rintro (h | ⟨hw, h | ⟨h, _⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hw, Or.inr h⟩
    · exact Or.inr ⟨hw, Or.inl h⟩

theorem everlastingCoherent : CoherentAtNow everlasting := by
  intro w x
  constructor
  · rintro (h | ⟨hw, h | h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hw, Or.inr h⟩
    · exact Or.inr ⟨hw, Or.inl h⟩
  · rintro (h | ⟨hw, h | h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hw, Or.inr h⟩
    · exact Or.inr ⟨hw, Or.inl h⟩

/-- Relations among co-presence, ex nihilo giving, production out of a subject
and conservation, with finite controls on one shared world-level ontology. -/
theorem controls : TruthCore.Causality.ProductionModes.Control.Certificate := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  -- (1) general relations
  · rintro W B T _ h G S v c c' x ⟨_, hNo⟩ ⟨m, _, hm, _⟩
    exact hNo m hm
  · rintro W B T _ h G S v c x ⟨_, b, _, hb, hg, _⟩
    exact ⟨b, hb, hg⟩
  · rintro W B T h G S v c x ⟨⟨t, ht⟩, hAll⟩ hNo
    exact ⟨⟨t, ht, hAll t ht⟩, hNo⟩
  · intro W B T _ h G S v c x hC
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟨t, hx, hg⟩, _⟩
      exact ⟨t, hC v c x t hg, hx⟩
    · rintro ⟨_, b, _, hb, hg, _⟩
      exact ⟨b, hC v c x b hg, hb.1⟩
    · rintro ⟨⟨t, ht⟩, hAll⟩
      exact ⟨t, hC v c x t (hAll t ht), ht⟩
  · intro W B T h w c x hS hCoh hc
    have hRel := hS w c x hc
    exact ⟨h.now, (hCoh w c).1 hRel.1, (hCoh w x).1 hRel.2.1⟩
  · intro W B T R _ h G S CI e hP hO v c x hne hc hx
    obtain ⟨ho, hn⟩ := hO v c x hne hc hx
    exact hP v c x ho hn
  -- (2) the shared ontology
  · rintro w x y ⟨rfl, rfl, rfl⟩
    exact ⟨Or.inl rfl, Or.inr ⟨rfl, Or.inl rfl⟩, by decide⟩
  · intro _ _
    exact Or.inl rfl
  · refine ⟨Or.inr ⟨rfl, Or.inl rfl⟩, false, trivial, ?_⟩
    rintro (h | ⟨h, _⟩) <;> cases h
  · exact ⟨rfl, rfl, rfl⟩
  · exact begunCoherent
  · exact everlastingCoherent
  -- (3) co-presence with no giving
  · exact ⟨1, Or.inl rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_refl 1⟩⟩⟩
  · intro _ _ _ _ h
    exact h.elim
  · rintro ⟨⟨_, _, h⟩, _⟩
    exact h
  · rintro ⟨_, _, _, _, h, _⟩
    exact h
  · rintro ⟨_, _, h⟩
    exact h
  · rintro ⟨⟨t, ht⟩, hAll⟩
    exact hAll t ht
  -- (4) production out of the subject at onset
  · exact ⟨.subject, 1, ⟨rfl, rfl, rfl⟩, effectBegins, ⟨rfl, rfl, rfl, rfl⟩, 0, by decide,
      Or.inr ⟨rfl, Or.inl rfl⟩⟩
  · rintro ⟨_, hNo⟩
    exact hNo .subject ⟨rfl, rfl, rfl⟩
  · exact onsetNotSustaining
  · rintro v c x ⟨b, _, rfl, rfl, rfl, _⟩ hNo
    exact (hNo .subject ⟨rfl, rfl, rfl⟩).elim
  · exact onsetNotWeakSustaining
  -- (5) ex nihilo giving at onset only
  · exact ⟨⟨1, effectBegins.1, rfl, rfl, rfl, rfl⟩, fun _ h => h⟩
  · exact ⟨1, effectBegins, rfl, rfl, rfl, rfl⟩
  · rintro v c x t ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inl rfl
  · exact onsetNotSustaining
  · rintro ⟨_, _, h, _⟩
    exact h
  · intro hP
    exact onsetNotSustaining
      (hP true .source .effect ⟨1, effectBegins, rfl, rfl, rfl, rfl⟩ (fun _ h => h))
  · exact onsetNotWeakSustaining
  -- (6) conservation of an effect out of the subject
  · exact fromOnsetSustains
  · exact ⟨.subject, 1, ⟨rfl, rfl, rfl⟩, effectBegins, ⟨rfl, rfl, rfl, le_refl 1⟩, 0,
      by decide, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  · rintro ⟨_, hNo⟩
    exact hNo .subject ⟨rfl, rfl, rfl⟩
  -- (7) conservation of an everlasting effect out of no subject
  · exact ⟨⟨0, Or.inr ⟨rfl, Or.inr rfl⟩⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨⟨0, Or.inr ⟨rfl, Or.inr rfl⟩, rfl, rfl, rfl⟩, fun _ h => h⟩
  · rintro ⟨b, _, hNot⟩
    exact hNot (b - 1) (by omega) (Or.inr ⟨rfl, Or.inr rfl⟩)
  · rintro ⟨b, ⟨_, hNot⟩, _⟩
    exact hNot (b - 1) (by omega) (Or.inr ⟨rfl, Or.inr rfl⟩)
  · rintro v c x t ⟨rfl, rfl, rfl⟩
    exact Or.inl rfl
  · rintro v c x _ ⟨rfl, rfl⟩ ⟨t, ht⟩
    rcases ht with h | ⟨rfl, _⟩
    · cases h
    · exact ⟨⟨t, Or.inr ⟨rfl, Or.inr rfl⟩⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  -- (8) the no-subject persistence bridge restores the weak sustaining reading
  · rintro v c x ⟨b, _, rfl, rfl, rfl, _⟩ _
    exact fromOnsetSustains
  · exact ⟨⟨1, effectBegins.1, rfl, rfl, rfl, le_refl 1⟩, fun _ h => h⟩
  · exact ⟨1, effectBegins, rfl, rfl, rfl, le_refl 1⟩
  · exact fromOnsetSustains
  · rintro v c x _ ⟨rfl, rfl⟩ ⟨t, ht⟩
    rcases ht with h | ⟨rfl, _⟩
    · cases h
    · exact fromOnsetSustains

end TruthCore.Results.Causality.ProductionModes
