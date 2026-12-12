module

public import TruthCore.Causality.ExerciseBorrowing
public import TruthCore.Causality.ProductiveDeletion

/-! # Contributor and enabler tests at one exercise (#2316)

Analyst formulations. The records use fact labels, and the cut changes
which records can be used, leaving the facts and worlds alone. The PLG
presentation is independent. See the #2316 discussion in
`docs/notes/contractive-borrowed-power-1378.md`. -/

@[expose] public section

namespace TruthCore.Causality.ExerciseContributionGround

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.BorrowedFullGround
open TruthCore.Causality.ExerciseBorrowing
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Causality.ProductiveDeletion (withoutInputs SuppliedStep)
open TruthCore.Causality.NecessarySupportCoverage (NoNecessaryConcreteSelfSupport)
open TruthCore.Explanation.ExistenceIngredient (Fact positive essential other)
open TruthCore.Explanation.ExplanatoryClosure (allMembers FullSupply)
open TruthCore.Modern.Fine.PureLogicOfGround
open Sequent

variable {W B E O G : Type}

/-- At each occurring exercise whose bearer exists, the exercise fact is
supplied, and loses supply on deleting every record using the existence
of that bearer as a contributor. The same stops remain available. -/
def ExerciseContributorLoss (m : Profile W B)
    (h : W → Groups (Fact B O) G) (I : W → Fact B O → Prop)
    (Occurs : E → Prop) (bearer : E → B) (world : E → W) (label : E → O) : Prop :=
  ∀ e, Occurs e → m.ontic.ExistsAt (world e) (bearer e) →
    Supply (h (world e)) (I (world e)) (other (label e)) ∧
    ¬ Supply (withoutInputs (h (world e)) {positive (bearer e)})
      (I (world e)) (other (label e))

/-- The selected records describe constitutive contribution in the following
respect. Each input counted as a contributor in a record whose contributors
all have supply weakly grounds its effect, provided the record is admitted.
This open bridge does not treat an enabler as contributing by default. -/
def ContributionToGround (h : W → Groups (Fact B O) G) (I : W → Fact B O → Prop)
    (S : W → Set (Sequent (Fact B O))) : Prop :=
  ∀ v x y, SuppliedStep (h v) (I v) x y → Derivable (S v) (weakPartial x y)

namespace Test
open TruthCore.Causality.ExerciseBorrowing.Control

/-- Only the essential label is a stop. The false record supplies
existence from it. The true record uses both existence and the essential
label for the exercise. Only the role of existence changes. -/
def records (asContributor : Bool) (_ : Unit) : Groups (Fact Unit Unit) Bool where
  contributors g := {f | f = essential () ∨ g = true ∧ asContributor = true ∧ f = positive ()}
  enablers g := {f | g = true ∧ asContributor = false ∧ f = positive ()}
  effect g := if g then other () else positive ()
  admitted _ := True

def stop (_ : Unit) (f : Fact Unit Unit) : Prop := f = essential ()

def enablingPresentation (_ : Unit) : Set (Sequent (Fact Unit Unit)) :=
  {s | s = strictFull {other ()} (positive ()) ∨ s = weakPartial (essential ()) (other ())}

/-- Both roles lose the exercise under the all-member cut. The contributor
cut distinguishes them. With the export required in each row, a consistent
presentation gives a weak return in the contributor case, whereas the
enabler case permits strict contribution in the reverse direction. -/
def Controls : Prop :=
  ¬ NoNecessaryConcreteSelfSupport profile () ∧
  SelectedSourceExercise profile () source occurs id id id ∧
  (∀ g, (records true ()).members g = (records false ()).members g) ∧
  (∀ c, FullSupply (records c ()) (stop ()) (other ()) ∧
    ¬ Supply (withoutInputs (allMembers (records c ())) {positive ()}) (stop ()) (other ())) ∧
  ExerciseContributorLoss profile (records true) stop occurs id id id ∧
  Supply (withoutInputs (records false ()) {positive ()}) (stop ()) (other ()) ∧
  PresentationsConsistent essentialPresentation ∧
  ContributionToGround (records true) stop essentialPresentation ∧
  SelfEdgeSourceBorrows profile () essentialPresentation source ∧
  PresentationsConsistent enablingPresentation ∧
  ContributionToGround (records false) stop enablingPresentation ∧
  SelfEdgeSourceStrict profile () enablingPresentation source ∧
  ¬ SelfEdgeSourceBorrows profile () enablingPresentation source

end Test
end TruthCore.Causality.ExerciseContributionGround
