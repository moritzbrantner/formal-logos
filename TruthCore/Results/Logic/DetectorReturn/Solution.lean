module

public import TruthCore.Logic.DetectorReturn
public import TruthCore.Results.Logic.FoundationPreference.Solution

@[expose] public section
namespace TruthCore.Results.Logic.DetectorReturn

open TruthCore.Logic.DetectorReturn
open TruthCore.Logic.FoundationPreference.Existence
open TruthCore.Modal.PrussPowerPremises.Model (Bg gFrame)

theorem criterion : Criterion := by
  intro W B T R F S p
  constructor
  · rintro ⟨power, h⟩ v selected possible absent
    obtain ⟨x, here, capable⟩ := (h v selected).1 possible absent
    exact ⟨x, here, (h v selected).2 x capable⟩
  · intro h
    exact ⟨_, fun v hv => ⟨h v hv, fun _ possible => possible⟩⟩

theorem extensions : Extensions := by
  have law (W B T R : Type) (F : TruthCore.Causality.Frame.CausalityFrame W B T R) :
      let m := F.history.ontic
      Uniform F ↔ ∀ v u, m.frame.access v u → ¬ m.ExistsAt u ≤ m.ExistsAt v →
        ∃ z, m.frame.access v z ∧ m.ExistsAt u ≤ m.ExistsAt z ∧
          ∃ x, m.ExistsAt v x ∧ m.ExistsAt z x := by
    intro m
    constructor
    · rintro ⟨power, ok⟩ v u access extra
      let P := fun roster => m.ExistsAt u ≤ roster
      have inc : Monotone P := fun _ _ h hu => le_trans hu h
      obtain ⟨ground, exercise⟩ := ok P inc v
      obtain ⟨x, here, ability⟩ := ground ⟨u, access, le_rfl⟩ extra
      obtain ⟨z, reach, larger, there⟩ := exercise x ability
      exact ⟨z, reach, larger, x, here, there⟩
    · intro extend
      refine ⟨TruthCore.Causality.SelectionScope.possibilityPower F, fun P inc v =>
        ⟨?_, fun _ possible => possible⟩⟩
      rintro ⟨u, access, hu⟩ absent
      obtain ⟨z, reach, larger, x, here, there⟩ :=
        extend v u access (fun sub => absent (inc sub hu))
      exact ⟨x, here, z, reach, inc larger hu, there⟩
  refine ⟨law, (law _ _ _ _ expanded).mpr ?_, ?_⟩
  · intro v u _ _
    refine ⟨none, trivial, fun _ _ => trivial, ?_⟩
    rcases v with _ | (_ | _ | _)
    · exact ⟨.g, trivial, trivial⟩
    · exact ⟨.g, fun h => Bg.noConfusion h, trivial⟩
    · exact ⟨.g, rfl, trivial⟩
    · exact ⟨.c, rfl, trivial⟩
  · intro fit
    have h := (criterion _ _ _ _ _ _ _).mp fit
    obtain ⟨x, here, _, _, ⟨_, excluded⟩, there⟩ :=
      h (some .c) trivial ⟨some .a, trivial, (fun he => Bg.noConfusion he), fun hn => hn rfl⟩
        (fun p => p.2 rfl)
    change x = .c at here
    subst x
    exact excluded there

theorem tests : Tests := by
  obtain ⟨_, _, _, yes, no, _⟩ := FoundationPreference.comparison
  have lasts : persists true := fun _ _ => Or.inl rfl
  have missing : ¬ persists false := fun h => h .c trivial
  refine ⟨?_, ?_, by simp [expanded, gFrame], ?_, ?_⟩
  · intro i
    cases i
    · refine ⟨⟨fun h => (missing h).elim, Bool.noConfusion⟩,
        ⟨fun h => (no h).elim, fun h => (missing h).elim⟩, ?_⟩
      intro S
      unfold live
      rw [criterion]
      constructor
      · intro h hc
        obtain ⟨x, here, _⟩ := h .c hc ⟨.a, trivial, trivial⟩ id
        cases x <;> exact here.elim
      · intro h v selected _ absent
        cases v with
        | a => exact (absent trivial).elim
        | b => exact ⟨false, trivial, .a, trivial, trivial, trivial⟩
        | c => exact (missing (h selected)).elim
    · refine ⟨⟨fun _ => rfl, fun _ => lasts⟩, ⟨fun _ => lasts, fun _ => yes⟩, ?_⟩
      intro S
      refine ⟨fun _ _ => lasts, fun _ => ?_⟩
      unfold live
      rw [criterion]
      exact fun _ _ _ _ => ⟨false, Or.inl rfl, .a, trivial, Or.inr trivial, Or.inl rfl⟩
  · rintro (_ | (_ | _ | _)) <;> simp [expanded, gFrame]
  · rw [criterion]
    intro v _ _ absent
    cases v with
    | none => exact (absent trivial).elim
    | some v =>
      cases v with
      | a => exact (absent (by simp [expanded, gFrame])).elim
      | b => exact ⟨.g, rfl, none, trivial, trivial, trivial⟩
      | c => exact ⟨.c, rfl, none, trivial, trivial, trivial⟩
  · rw [criterion]
    intro h
    obtain ⟨x, here, u, _, rfl, there⟩ :=
      h (some .c) trivial ⟨some .a, trivial, rfl⟩ (by simp)
    exact there here

theorem decisions : Decisions := by
  intro actual
  refine ⟨(FoundationPreference.sensitivity.1 actual).2.2.2, ?_⟩
  intro S c
  have yes : persists true := (tests.1 true).1.mpr rfl
  have no : ¬ persists false := fun h => Bool.noConfusion ((tests.1 false).1.mp h)
  have keep : live S true := ((tests.1 true).2.2 S).mpr fun _ => yes
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    have sound : ∀ i, live S i → persists i := fun i h => ((tests.1 i).2.2 S).mp h hc
    refine ⟨?_, sound, fun i h => (tests.1 i).2.1.mpr (sound i h)⟩
    intro b hb
    refine ⟨true, keep, fun i h => ?_⟩
    rw [(tests.1 i).1.mp (sound i h)]
    rcases b with _ | (_ | _)
    · decide
    · decide
    · exact (hb rfl).elim
  · intro hc
    have both : live S false := ((tests.1 false).2.2 S).mpr fun h => (hc h).elim
    refine ⟨?_, ⟨fun h => no (h false both), fun h => h true keep yes⟩,
      ⟨fun h => no ((tests.1 false).2.1.mp (h false both)),
       fun h => h true keep ((tests.1 true).2.1.mpr yes)⟩⟩
    rintro (_ | (_ | _)) h
    · exact (h rfl).elim
    · exact ⟨true, keep, fun _ _ => by change 1 < 2; decide⟩
    · exact ⟨false, both, fun _ _ => by change 1 < 2; decide⟩
  · exact fun h => ⟨fun p => ((tests.1 actual).2.2 S).mpr (fun _ => p), h actual⟩

end TruthCore.Results.Logic.DetectorReturn
