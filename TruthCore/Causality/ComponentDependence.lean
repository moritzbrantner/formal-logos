module

public import TruthCore.Causality.ActPriorityAtFirst
public import TruthCore.Causality.ComponentFirstness
public import TruthCore.Causality.Round2Grounding
public import TruthCore.Causality.SpineRivalsAttributes
public import TruthCore.Causality.CartesianAdequacy
public import TruthCore.Results.Causality.GradesAtBeingRoutes.Solution
public import TruthCore.Results.Causality.RootSupplyInterface.Solution
public import TruthCore.Results.Mereology.UniversalFusionBoundary.Solution

/-! Analyst comparison for #143. Keep proper parthood and entry into composition
separate. No transfer from the former to the latter is built into the frame. -/

@[expose] public section

namespace TruthCore.Causality.ComponentDependence
open TruthCore.Causality.BruteFoundationBoundary
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.WholeRosterFoundation
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.DirectEsseRootRoute
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism

open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Mereology.UniversalFusionBoundary
open TruthCore.Causality.SpineRivalsAttributes (FirstBeingIsAComponentReading)

variable {W B T R : Type}

/-- Each component actual in being receives being from a distinct cause.
No existence condition on the whole and no ordering of the bearers. -/
def DependentComponents (G : GradesFrame W B T R) (part : B → B → Prop) : Prop :=
  ∀ p x, part p x → G.InAct p G.esse → DistinctCause (fun c y => G.CausesIn c y G.esse) p

namespace Control

/-- All bodies exist. The selected source supplies every other body. -/
def profile (s : Body) : Profile Unit Body where
  ontic := ⟨⟨fun _ _ => True⟩, fun _ _ => True, fun _ c x => c = s ∧ x ≠ s⟩
  concrete := fun _ => True
  grounds := fun _ c x => c = s ∧ x ≠ s

/-- Both being and a second respect are actual. Simple priority remains empty. -/
def grades (s : Body) : GradesFrame Unit Body Unit Bool :=
  CartesianAdequacy.gradesOf (fun _ _ => True) (fun _ y x => y = s ∧ x ≠ s)
    (fun c x _ => c = s ∧ x ≠ s) false

/-- The non-priority background and the original one-way naming premise. -/
def Background (s : Body) (part : Body → Body → Prop) (name : Body → Prop) : Prop :=
  let m := profile s
  let G := grades s
  InhabitedConcreteAt m.ontic m.concrete () ∧ WholeRosterNotTrapped m () ∧
  ExcludedMiddle ∧ SimplyPriorIsActualConcreteGround m () G.PriorSimply ∧
  MaximumInGenusCausesAllInGenusReading G.InAct G.MoreIn G.CausesIn ∧
  ExistingInActAt m.ontic G.InAct G.esse () ∧
  EsseCauseIsActualConcreteGround m () G.CausesIn G.esse ∧
  GradesToMaximumAtBeing G.InAct G.MoreIn G.esse ∧
  ActualityOnlyInsofarAsBeingReading G.InAct G.esse ∧
  UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse ∧
  GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse part name

def unionLaw (s : Body) : Prop :=
  CompositeHasAUnitingCauseReading Composite (grades s).CausesIn (grades s).esse

/-- With all proper parts counted, a source below the sum and a source
identical to the sum give opposite answers to the two dependence tests.
The third case counts the sole sum as a mere aggregate. -/
def Cases : Prop :=
  let a := atom false
  let part : Body → Body → Prop := (· < ·)
  let nonePart : Body → Body → Prop := fun _ _ => False
  Unrestricted (B := Body) ∧ a < whole ∧
  (Background a part (fun _ => False) ∧ unionLaw a ∧
    FirstBeingIsAComponentReading part (grades a).PriorSimply ∧
    ¬ DependentComponents (grades a) part ∧ ¬ GodExists (fun _ : Body => False)) ∧
  (Background whole part (· = whole) ∧ ¬ unionLaw whole ∧
    DependentComponents (grades whole) part ∧
    ¬ NoComponentIsFirstBeingReading part (grades whole).PriorSimply ∧
    ¬ (∃ prior, SimplyPriorIsActualConcreteGround (profile whole) () prior ∧
      CompositePosteriorToComponentsReading part prior) ∧
    GodExists (· = whole)) ∧
  (Background a nonePart (· = a) ∧ unionLaw a ∧
    DependentComponents (grades a) nonePart ∧ GodExists (· = a))

/-- Count both supply of being and proper parthood as grounds. The actual
source is the same atom as in the first case above. -/
def supports (x y : Body) : Prop := (profile (atom false)).grounds () x y ∨ x < y

def withParts : Profile Unit Body :=
  { profile (atom false) with grounds := fun _ => supports }

/-- All the existence-only parent inputs except the component ban, together
with part priority and a distinct cause for every composite. Participation
off the source and absence of potency isolate the disputed disjunction. -/
def Repair : Prop :=
  let a := atom false
  let G := grades a
  let part : Body → Body → Prop := (· < ·)
  let pot : Body → Bool → Prop := fun _ _ => False
  let received : Body → Prop := (· ≠ a)
  let empty : Body → Prop := fun _ => False
  Background a part empty ∧ ActualRoot withParts () a ∧
  InhabitedConcreteAt withParts.ontic withParts.concrete () ∧ WholeRosterNotTrapped withParts () ∧
  ExistingInActAt withParts.ontic G.InAct G.esse () ∧
  SimplyPriorIsActualConcreteGround withParts () supports ∧
  EsseCauseIsActualConcreteGround withParts () G.CausesIn G.esse ∧
  CompositePosteriorToComponentsReading part supports ∧
  FirstBeingIsAComponentReading part supports ∧ ¬ NoComponentIsFirstBeingReading part supports ∧
  Round2Grounding.ParticipatedEsseHasDistinctCause received G.CausesIn G.esse ∧
  ActPriorityAtFirst.ActAndPotencyMakeComposite G.InAct pot Composite ∧ unionLaw a ∧
  ¬ ComponentFirstness.ComponentIsPotentialOrParticipated part pot received ∧
  ¬ GodExists empty

end Control
end TruthCore.Causality.ComponentDependence
