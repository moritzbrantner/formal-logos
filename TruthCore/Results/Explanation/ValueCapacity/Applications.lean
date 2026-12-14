module

public import TruthCore.Results.Explanation.ValueCapacity.Solution
public import TruthCore.Results.Causality.GoodFavouring.Solution

/-!
# What can select the companion?

Analyst application to the two tied populations containing individual 0.
The varying input is the first coordinate in the earlier two-choice model.
No personal or impersonal interpretation of that input is built in.
-/

@[expose] public section
namespace TruthCore.Results.Explanation.ValueCapacity
open TruthCore.Explanation.ValueCapacity
open TruthCore.Explanation.ValueCapacity.Test
open TruthCore.Models.STITControls (actual decision here)
open TruthCore.Causality.SelectionScope (SelectsActual)
open TruthCore.Causality.GoodFavouring (GoodBounded FavouringSelects)

def pair (h : (decision false false).Through 0) : P :=
  if h.val.1 then ⟨{0,1}, by decide⟩ else ⟨{0,2}, by decide⟩

/-- Agreement on one coordinate settles the pair. Even history-dependent
content cannot strictly favour it over the other pair if every strict
preference must be backed by the common value ranking. -/
theorem companion :
    let V := table (total lead) exceptFirst
    (∀ h, V.realized (if h.val.1 then 2 else 1) (pair h)) ∧
    SelectsActual false actual pair ∧
    ∀ (C : Type) (fav : C → P → P → Prop) (e : (decision false false).Through 0 → C),
      GoodBounded fav e V.better → ¬ FavouringSelects fav e actual pair := by
  intro V
  refine ⟨?_, ?_, ?_⟩
  · intro h
    change ∀ b : Fin 3, b ∈ (pair h).val ↔ b ≠ exceptFirst (if h.val.1 then 2 else 1)
    unfold pair
    cases h.val.1 <;> decide
  · intro h same
    change true = h.val.1 at same
    unfold pair
    rw [← same]
    rfl
  · intro C fav e bounded
    let other := here false false (false, true)
    exact Causality.GoodFavouring.tie fav e pair actual V.better (pair other) bounded
      ⟨other, rfl⟩ (by decide) (by decide : ¬ 3 < 3)

end TruthCore.Results.Explanation.ValueCapacity
