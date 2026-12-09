-- #1948 and #2159: declarations equal up to binder annotations (`Expr.eqv`).
def explicitSub (q r : Nat → Nat → Prop) : Prop := ∀ a b, q a b → r a b
def implicitSub (q r : Nat → Nat → Prop) : Prop := ∀ {a b}, q a b → r a b

-- Kernel oracle: binder annotations are not kernel content.
theorem forallBinderAnnotationIrrelevant : (∀ {n : Nat}, n + 0 = n) = (∀ n : Nat, n + 0 = n) := rfl
theorem subBinderAnnotationIrrelevant : @explicitSub = @implicitSub := rfl

-- #2159: the proof exports `helper` first, so `restated`'s type, `Expr.eqv`-equal
-- to `helper`'s, is exported with `helper`'s explicit binder.
theorem helper (n : Nat) : n + 0 = n := rfl
theorem restated {n : Nat} : n + 0 = n := helper n

-- #1948: `first`'s proof exports `implicitSub` before `second`'s statement reaches
-- `explicitSub`, whose `Expr.eqv`-equal value is exported as `implicitSub`'s.
theorem first : True := (fun (_ : implicitSub Eq Eq) => trivial) (fun h => h)
theorem second : explicitSub Eq Eq := fun _ _ h => h
