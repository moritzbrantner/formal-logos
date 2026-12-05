module

public import TruthCore.Causality.BorrowedFullGround
public import TruthCore.Causality.CogitoNecessaryConcrete
public import TruthCore.Causality.ExistentialSelfActualization

/-! The mixed-token bearer priority of d07314a3 and the weak partial ground
of e25ee66e concern different relations. The route to the NECESSARY_2
self-support ban uses two explicit bridges. One fixes the occurrence that
the selected source presents, at the same world and bearer. The other
interprets that occurrence's bearer-priority edge in the selected PLG
presentation. These bridges are open analyst commitments. -/

@[expose] public section

namespace TruthCore.Causality.ExerciseBorrowing

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.BorrowedFullGround
open TruthCore.Causality.CogitoNecessaryConcrete (unitProfile)
open TruthCore.Causality.ExistentialSelfActualization (BearerPrior)
open TruthCore.Causality.NecessarySupportCoverage (NoNecessaryConcreteSelfSupport)
open TruthCore.Explanation.ExistenceIngredient (Fact positive essential other)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Modern.Fine.PureLogicOfGround
open Sequent

variable {W B E O : Type}

/-- Each selected necessary self-edge has a source fact labelled by an
occurring exercise of that bearer at the very world of the edge. The existence
and concreteness tests concern the bearer in the existing Profile. The act
token has an explicit world assignment and its occurrence stays a premise. -/
def SelectedSourceExercise (m : Profile W B) (w : W)
    (source : W → B → Fact B O) (Occurs : E → Prop)
    (bearer : E → B) (world : E → W) (label : E → O) : Prop :=
  ∀ a v, m.concrete a → NecessaryAt m.ontic w a → m.ontic.ExistsAt v a →
    m.grounds v a a → ∃ e, Occurs e ∧ bearer e = a ∧ world e = v ∧
      source v a = other (label e)

/-- For an occurring act with a bearer that exists at the act's assigned
world, a bearer-priority edge gives a weak partial ground of the act's fact
label in the presentation at that world. The bridge concerns only this
cross-token direction. It does not interpret arbitrary priority edges. -/
def BearerPriorityToWeakGround (m : Profile W B)
    (S : W → Set (Sequent (Fact B O))) (Occurs : E → Prop)
    (bearer : E → B) (world : E → W) (label : E → O)
    (Prior : Sum B E → Sum B E → Prop) : Prop :=
  ∀ e, Occurs e → m.ontic.ExistsAt (world e) (bearer e) →
    Prior (.inl (bearer e)) (.inr e) →
    Derivable (S (world e)) (weakPartial (positive (bearer e)) (other (label e)))

/-- Each occurring exercise whose bearer exists at the assigned world has
a derivable weak full ground there with the bearer's positive existence among
its members. Other members are allowed, and no member's sufficiency alone is
assumed. This is a separate open application of PLG to exercise facts. -/
def ExerciseFullGroundWithBearer (m : Profile W B)
    (S : W → Set (Sequent (Fact B O))) (Occurs : E → Prop)
    (bearer : E → B) (world : E → W) (label : E → O) : Prop :=
  ∀ e, Occurs e → m.ontic.ExistsAt (world e) (bearer e) →
    ∃ Δ, positive (bearer e) ∈ Δ ∧
      Derivable (S (world e)) (weakFull Δ (other (label e)))

namespace Control

/-- One actual necessary concrete bearer with a selected self-edge. -/
def profile : Profile Unit Unit :=
  { unitProfile True True with grounds := fun _ _ _ => True }

def occurs (_ : Unit) : Prop := True

def prior : Sum Unit Unit → Sum Unit Unit → Prop
  | .inl _, .inr _ => True
  | _, _ => False

def source (_ _ : Unit) : Fact Unit Unit := other ()

def strictPresentation (_ : Unit) : Set (Sequent (Fact Unit Unit)) :=
  {strictFull {other ()} (positive ())}

def weakPresentation (_ : Unit) : Set (Sequent (Fact Unit Unit)) :=
  {weakPartial (positive ()) (other ())}

/-- Both presentations keep the bearer, selected edge, source, occurrence and
priority fixed. Strict contribution without the priority export coexists
with the selected edge, and priority export without strict contribution
coexists with it too. Formal controls with uninterpreted fact labels. -/
def MatchedControls : Prop :=
  ¬ NoNecessaryConcreteSelfSupport profile () ∧
  BearerPrior occurs id prior ∧ SelectedSourceExercise profile () source occurs id id id ∧
  PresentationsConsistent strictPresentation ∧ SelfEdgeSourceStrict profile () strictPresentation source ∧
  ¬ BearerPriorityToWeakGround profile strictPresentation occurs id id id prior ∧
  ¬ SelfEdgeSourceBorrows profile () strictPresentation source ∧
  PresentationsConsistent weakPresentation ∧
  BearerPriorityToWeakGround profile weakPresentation occurs id id id prior ∧
  SelfEdgeSourceBorrows profile () weakPresentation source ∧
  ¬ SelfEdgeSourceStrict profile () weakPresentation source

/-- An account with the same bearer and exercise but with the essential
fact selected as source. The exercise can borrow while the essential source
strictly and fully grounds existence with no weak return. -/
def essentialSource (_ _ : Unit) : Fact Unit Unit := essential ()

def essentialPresentation (_ : Unit) : Set (Sequent (Fact Unit Unit)) :=
  {s | s = strictFull {essential ()} (positive ()) ∨
    s = weakPartial (positive ()) (other ())}

def EssentialSourceControl : Prop :=
  ¬ NoNecessaryConcreteSelfSupport profile () ∧ BearerPrior occurs id prior ∧
  PresentationsConsistent essentialPresentation ∧
  BearerPriorityToWeakGround profile essentialPresentation occurs id id id prior ∧
  Derivable (essentialPresentation ()) (strictFull {essential ()} (positive ())) ∧
  SelfEdgeSourceStrict profile () essentialPresentation essentialSource ∧
  ¬ SelectedSourceExercise profile () essentialSource occurs id id id ∧
  ¬ SelfEdgeSourceBorrows profile () essentialPresentation essentialSource

end Control
end TruthCore.Causality.ExerciseBorrowing
