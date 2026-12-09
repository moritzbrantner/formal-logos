-- #1948 and #2159: declarations equal up to binder annotations (`Expr.eqv`).
def explicitSub (q r : Nat → Nat → Prop) : Prop := ∀ a b, q a b → r a b
def implicitSub (q r : Nat → Nat → Prop) : Prop := ∀ {a b}, q a b → r a b

theorem restated {n : Nat} : n + 0 = n := sorry
theorem first : True := sorry
theorem second : explicitSub Eq Eq := sorry
