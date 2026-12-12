/-! A rehearsal for docs/systematic-corpus-loop.md.
Run with lean scripts/testdata/ArgumentComparison.lean.
These examples are tests of abstract inference patterns. -/

section
variable {P R S X C : Prop}
variable (cover : ¬P → R ∨ S) (left : R → X) (right : S → X)
include cover left right

-- If the critic also holds ¬X, denying P creates a conflict.
example (exclude : ¬X) : P := by
  apply Classical.byContradiction
  intro denial
  exact exclude ((cover denial).elim left right)

-- Without ¬X, two routes can still settle the parent C.
example (viaP : P → C) (viaX : X → C) : C := by
  by_cases h : P
  · exact viaP h
  · exact viaX ((cover h).elim left right)
end

-- Keep the assignment order P, R, S, X, C explicit for both tests.
private def cases (P R S X C : Prop) : Prop :=
  (R → X) ∧ (S → X) ∧ (P → C) ∧ (X → C)

-- The second proof allows P to fail while C holds.
example : let P := False
          let R := True
          let S := False
          let X := True
          let C := True
          (¬P → R ∨ S) ∧ cases P R S X C ∧ ¬P ∧ C := by
  dsimp only [cases]
  decide

-- With all five false, drop coverage and keep even the exclusion of X.
example : let P := False
          let R := False
          let S := False
          let X := False
          let C := False
          ¬(¬P → R ∨ S) ∧ cases P R S X C ∧ ¬X ∧ ¬P ∧ ¬C := by
  dsimp only [cases]
  decide
