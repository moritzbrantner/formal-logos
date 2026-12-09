/- Exporter fixture for the fillings of a `neutral_parameters` marker (#2380).
It registers no research claim. `JointTrue` and `NecessaryAt` stand for two
sense declarations of one term; the marker is on `JointTrue`'s binder `S`
(argument index 1). -/
namespace TruthCore.NeutralFixture

def NecessaryAt (w : Nat) (x : Nat) : Prop := x = w

def JointTrue (A : Nat) (S : Nat → Prop) (w : Nat) : Prop := ∀ f, S f → f = A + w

/-- A project definition whose value reaches `NecessaryAt`. -/
def NecessarySet (w : Nat) : Nat → Prop := fun x => NecessaryAt w x ∧ x = x

/-- A project definition that reaches no sense. -/
def Members (n : Nat) : Nat → Prop := fun x => x < n

theorem viaVariable (A w : Nat) (S : Nat → Prop) (h : JointTrue A S w) : JointTrue A S w := h

theorem viaFreeFiller (A w n : Nat) (h : JointTrue A (Members n) w) : True := trivial

theorem viaHostileFiller (A w m : Nat) (h : JointTrue A (fun x => NecessaryAt m x ∧ x = w) w) :
    True := trivial

theorem viaDefinition (A w : Nat) (h : JointTrue A (NecessarySet w) w) : True := trivial

theorem viaBound (A w : Nat) (h : ∀ T : Nat → Prop, JointTrue A T w) : True := trivial

theorem viaPartial (A w : Nat) (P : ((Nat → Prop) → Nat → Prop) → Prop) (h : P (JointTrue A)) :
    True := trivial

end TruthCore.NeutralFixture
