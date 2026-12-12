module

public import TruthCore.Causality.RootStage

@[expose] public section

namespace TruthCore.Results.Causality.RootStage
open TruthCore.Causality.RootStage
open TruthCore.Causality.RootJudgment.Test

theorem markers : MarkerBoundary := by
  intro Stage proved
  have split := TruthCore.Results.Logic.ExcludedMiddleIrrefutable.excludedMiddleIrrefutable
  have blank (st : Stage) (p : Prop) (n : ¬ proved st p) (m : ¬ proved st (¬ p)) :
      ∀ q, ¬ proved st q := by
    intro q hq
    apply split p
    intro hp
    apply split q
    intro qcase
    have same {r : Prop} (iff : q ↔ r) : proved st r := (propext iff) ▸ hq
    rcases hp with yes | no <;> rcases qcase with y | z
    · exact n (same ⟨fun _ => yes, fun _ => y⟩)
    · exact m (same ⟨fun h => (z h).elim, fun h => (h yes).elim⟩)
    · exact m (same ⟨fun _ => no, fun _ => y⟩)
    · exact n (same ⟨fun h => (z h).elim, fun h => (no h).elim⟩)
  refine ⟨⟨?_, ?_⟩, blank⟩
  · rintro ⟨st, p, n, m⟩
    exact ⟨st, blank st p n m⟩
  · rintro ⟨st, empty⟩
    exact ⟨st, True, empty _, empty _⟩

theorem selective : Selective := by
  have each (b : Bool) : TruthCore.Case.Catholicism.GodExists (described (b = true)) := by
    obtain ⟨_, _, _, _, _, _, _, answer⟩ := RootJudgment.casesAtTwo (b = true)
    exact answer.mpr (Decidable.em _)
  have missTrue : ¬ described (true = true) true := fun h =>
    h.1.2 false ⟨rfl, rfl, rfl⟩
  have missFalse : ¬ described (false = true) false := fun h =>
    Bool.noConfusion (h.1.1.elim id id)
  refine ⟨fun b _ => each b,
    ⟨fun h => Bool.noConfusion (h false trivial), fun h => h true trivial rfl⟩, ?_⟩
  intro x
  cases x
  · refine ⟨fun h => missFalse (h false trivial), ?_⟩
    intro h
    obtain ⟨(_|_), he⟩ := each true
    · exact h true trivial he
    · exact missTrue he
  · refine ⟨fun h => missTrue (h true trivial), ?_⟩
    intro h
    obtain ⟨(_|_), he⟩ := each false
    · exact missFalse he
    · exact h false trivial he

end TruthCore.Results.Causality.RootStage
