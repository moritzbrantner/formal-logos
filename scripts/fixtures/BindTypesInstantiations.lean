/- Exporter fixture for tagged-binder instantiations (#2239). It registers no
research claim. `Tagged` has two implicit binders and an instance binder before
the tagged `God` (argument index 3) and `Rel` (index 4). -/
namespace TruthCore.InstantiationFixture

structure Frame (B : Type) where
  pred : B → Prop
  rel : Nat → B → Prop

def Tagged {B : Type} {R : Type} [Inhabited B] (God : B → Prop) (Rel : B → R → Prop) (r : R) :
    Prop :=
  ∀ x, God x → Rel x r

def isGod (x : Nat) : Prop := x = 0

def isGodAlias : Nat → Prop := isGod

theorem uses (G : Nat → Prop) (Rel : Nat → Nat → Prop) (Rel2 : Nat → Nat → Prop) (F : Frame Nat)
    (hConstant : Tagged isGod Rel 0)
    (hEta : Tagged (fun x => isGod x) Rel 1)
    (hLambda : Tagged (fun x => isGod x ∧ G x) Rel 2)
    (hVariable : Tagged G Rel 3)
    (hApplied : Tagged (Rel2 7) Rel 4)
    (hBound : ∀ P : Nat → Prop, Tagged P Rel 5)
    (hProjection : Tagged F.pred Rel 6)
    (hAppliedProjection : Tagged (F.rel 7) Rel 6)
    (hAlias : Tagged isGodAlias Rel 0)
    (hPartial : @Tagged Nat Nat ⟨0⟩ isGod = @Tagged Nat Nat ⟨0⟩ isGod)
    (hNone : @Tagged Nat Nat ⟨0⟩ = @Tagged Nat Nat ⟨0⟩) :
    Tagged isGod Rel 0 := hConstant

end TruthCore.InstantiationFixture
