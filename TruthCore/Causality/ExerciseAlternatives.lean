module

public import TruthCore.Causality.ExerciseContributionGround
public import TruthCore.Explanation.ContributionDescent

/-!
# A contribution that reaches the exercise despite alternatives (#2316)

Analyst formulations with attribution deferred. The contribution test
uses the existing fixed point equation on supplied contributor steps.
Intrinsic supply, occurrence, actual exercise and PLG interpretation
remain distinct. See docs/notes/exercise-alternatives.md.
-/

@[expose] public section

namespace TruthCore.Causality.ExerciseAlternatives

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.BorrowedFullGround
open TruthCore.Causality.ExerciseBorrowing
open TruthCore.Causality.ExerciseContribution (Step)
open TruthCore.Causality.ExerciseContributionGround
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Causality.JointGroups (Groups Exercise)
open TruthCore.Causality.ParticularActuality (restrict)
open TruthCore.Causality.ProductiveDeletion (withoutInputs SuppliedStep)
open TruthCore.Causality.NecessarySupportCoverage (NoNecessaryConcreteSelfSupport)
open TruthCore.Explanation.ExistenceIngredient (Fact positive other)
open TruthCore.Explanation.ContributionDescent (Forced)
open TruthCore.Logic.Regress (Graph)
open TruthCore.Modern.Fine.PureLogicOfGround
open Sequent

variable {W B E O G : Type}

/-- Mark u directly. Each supplied record transmits the mark of any
contributor. All contributors still need inductive supply for the step. -/
def Marked (h : Groups E G) (I : E → Prop) (u t : E) : Prop :=
  Forced ⟨SuppliedStep h I⟩ (· = u) t

/-- Only records already exercised should be used for a claim of actual
contribution. The assignment of records to occurrences is open. -/
def BearerContribution (m : Profile W B)
    (h : W → Groups (Fact B O) G) (I : W → Fact B O → Prop)
    (Occurs : E → Prop) (bearer : E → B) (world : E → W) (label : E → O) : Prop :=
  ∀ e, Occurs e → m.ontic.ExistsAt (world e) (bearer e) →
    Marked (h (world e)) (I (world e)) (positive (bearer e)) (other (label e))

/-- The restriction preserves supply of every supplied fact before
the contributor cut. It can only discard records. -/
def Isolates (h : Groups E G) (I : E → Prop) (u t : E) : Prop :=
  ∃ keep, (∀ x, Supply h I x → Supply (restrict h keep) I x) ∧
    Supply h I t ∧ ¬ Supply (withoutInputs (restrict h keep) {u}) I t

/-- At one pair of labels, with only the weak export required of a
presentation. The strict converse option uses its own presentation. -/
def Boundary : Prop :=
  ∀ (E G : Type) (h : Groups E G) (I : E → Prop) (u t : E),
    let exports := fun S : Set (Sequent E) =>
      ∀ x y, SuppliedStep h I x y → Derivable S (weakPartial x y)
    (Marked h I u t ↔ Relation.ReflTransGen (SuppliedStep h I) u t) ∧
    (Marked h I u t ↔ ∀ S, Consistent S → exports S → Derivable S (weakPartial u t)) ∧
    (¬ Marked h I u t ↔ ∃ S, Consistent S ∧ exports S ∧
      Derivable S (strictFull {t} u) ∧ ¬ Derivable S (weakPartial u t))

/-- Effects along a path exposed by deletion have no intrinsic supply.
Acyclicity is a sufficient condition for the converse only. -/
def IsolationTest : Prop :=
  ∀ (E G : Type) (h : Groups E G) (I : E → Prop) (u t : E),
    let path := Relation.TransGen (fun x y => SuppliedStep h I x y ∧ ¬ I y) u t
    (Isolates h I u t → path) ∧
    ((Graph.mk (SuppliedStep h I)).NoCycles → path → Isolates h I u t)

namespace Example
open TruthCore.Causality.ExerciseBorrowing.Control
open TruthCore.Causality.ExerciseContributionGround.Test

/-- The old two records plus another record for the very same effect.
The new record counts positive existence only as an enabler. Both
records for the exercise are admitted, even in the backup row. -/
def trial (both : Bool) : Exercise Unit (Fact Unit Unit) (Option Bool) Unit where
  groups := {
    contributors g := (records g.isSome ()).contributors (g.getD true)
    enablers g := (records g.isSome ()).enablers (g.getD true)
    effect g := (records g.isSome ()).effect (g.getD true)
    admitted _ := True }
  bearer _ := ()
  occurs _ _ := True
  actual := ()
  allowed _ := True
  exercised g := g = some true → both = true

def table (both : Bool) (_ : Unit) := (trial both).exercisedGroups

/-- True exercises both records. False leaves the record with positive
existence as contributor in reserve. The exercise itself occurs in both. -/
def Comparison : Prop :=
  ¬ NoNecessaryConcreteSelfSupport profile () ∧
  SelectedSourceExercise profile () source occurs id id id ∧
  (trial true).groups = (trial false).groups ∧
  (trial true).occurs = (trial false).occurs ∧
  (∀ b, (trial b).coherent ∧
    Supply (withoutInputs (table b ()) {positive ()}) (stop ()) (other ()) ∧
    ¬ ExerciseContributorLoss profile (table b) stop occurs id id id) ∧
  Step (trial true) (positive ()) (other ()) ∧
  Isolates (table true ()) (stop ()) (positive ()) (other ()) ∧
  BearerContribution profile (table true) stop occurs id id id ∧
  PresentationsConsistent essentialPresentation ∧
  ContributionToGround (table true) stop essentialPresentation ∧
  SelfEdgeSourceBorrows profile () essentialPresentation source ∧
  ¬ Step (trial false) (positive ()) (other ()) ∧
  ¬ BearerContribution profile (table false) stop occurs id id id ∧
  PresentationsConsistent enablingPresentation ∧
  ContributionToGround (table false) stop enablingPresentation ∧
  SelfEdgeSourceStrict profile () enablingPresentation source ∧
  ¬ SelfEdgeSourceBorrows profile () enablingPresentation source

/-- If the exercise is the only contributor to existence, the
exercise-to-existence cut blocks all attempts to expose the reverse
path. The essential label supplies the exercise separately. -/
def feedback (_ : Unit) : Groups (Fact Unit Unit) (Option Bool) :=
  { (table true ()) with
    contributors := fun g => match g with
      | some false => {other ()}
      | _ => (table true ()).contributors g
    enablers := fun _ => ∅ }

def weakSteps (_ : Unit) : Set (Sequent (Fact Unit Unit)) :=
  {s | ∃ x y, SuppliedStep (feedback ()) (stop ()) x y ∧ s = weakPartial x y}

def FeedbackBoundary : Prop :=
  (∀ (E G : Type) (h : Groups E G) (I : E → Prop) (u t : E),
    Isolates h I u t → Supply (withoutInputs h {t}) I u) ∧
  ¬ stop () (other ()) ∧
  SuppliedStep (feedback ()) (stop ()) (positive ()) (other ()) ∧
  SuppliedStep (feedback ()) (stop ()) (other ()) (positive ()) ∧
  ¬ Supply (withoutInputs (feedback ()) {other ()}) (stop ()) (positive ()) ∧
  ¬ Isolates (feedback ()) (stop ()) (positive ()) (other ()) ∧
  PresentationsConsistent weakSteps ∧ ContributionToGround feedback stop weakSteps ∧
  SelfEdgeSourceBorrows profile () weakSteps source ∧
  Derivable (weakSteps ()) (weakPartial (other ()) (positive ())) ∧
  ¬ SelfEdgeSourceStrict profile () weakSteps source

end Example
end TruthCore.Causality.ExerciseAlternatives
