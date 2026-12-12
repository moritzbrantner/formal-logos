module

public import TruthCore.Results.Causality.ComponentDependence.Solution
public import TruthCore.Alternatives.NameApplicationTransfer
public import TruthCore.Results.Logic.ExcludedMiddleIrrefutable.Solution

/-! Separating a witness from the impossibility of denial on the component
route to GOD_4. Analyst formulations for #143. -/
@[expose] public section

namespace TruthCore.Causality.RootJudgment
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge (EsseCauseIsActualConcreteGround)
open TruthCore.Causality.WholeRosterFoundation (WholeRosterNotTrapped)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.ComponentDependence (DependentComponents)
open TruthCore.Alternatives.NameApplicationTransfer (FullDescriptorExists)

/-- The selected domain validates identity from impossibility of difference.
Neither an identity test nor an assumption about every domain. -/
def StableIdentity (B : Type) : Prop := ∀ x y : B, ¬¬ (x = y) → x = y

/-- An exhaustive list of actual concrete individuals, with each grounding
edge on it settled. No finiteness of merely possible candidates is needed.
All conditions are propositions, with no executable decision procedure claimed. -/
def Inspected {W B : Type} (m : Profile W B) (w : W) : Prop :=
  ∃ l : List B, (∀ x, x ∈ l ↔ ActualConcrete m w x) ∧
    ∀ x ∈ l, ∀ y ∈ l, m.grounds w y x ∨ ¬ m.grounds w y x

/-- Denial concerns the same predicate as the naming premise. -/
def Denial {B : Type} (name : B → Prop) : Prop := ¬ GodExists name

def NoDenial {B : Type} (name : B → Prop) : Prop := ¬ Denial name

namespace Test

/-- Premises common to the supplied-root and weak-roster tests.
The cross-respect genus rule is kept here to test the original route. -/
def Background {B : Type} (m : Profile Unit B) (G : GradesFrame Unit B Unit Unit)
    (part : B → B → Prop) : Prop :=
  MaximumInGenusCausesAllInGenusReading G.InAct G.MoreIn G.CausesIn ∧
  ExistingInActAt m.ontic G.InAct G.esse () ∧
  EsseCauseIsActualConcreteGround m () G.CausesIn G.esse ∧
  GradesToMaximumAtBeing G.InAct G.MoreIn G.esse ∧
  ActualityOnlyInsofarAsBeingReading G.InAct G.esse ∧
  UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse ∧
  DependentComponents G part

/-- Does a supplied root always suffice for the full description on B? -/
def FromRoot (B : Type) : Prop :=
  ∀ (m : Profile Unit B) (G : GradesFrame Unit B Unit Unit) (part : B → B → Prop),
    ActualRootExistsAt m () → Background m G part →
    FullDescriptorExists G.InAct G.MoreIn G.CausesIn G.esse part

/-- The original ten other premises on two candidates, one world and
one respect. The conclusion must hold for every eligible name. -/
def FromRoster : Prop :=
  ∀ (m : Profile Unit Bool) (G : GradesFrame Unit Bool Unit Unit)
    (part : Bool → Bool → Prop) (name : Bool → Prop),
    InhabitedConcreteAt m.ontic m.concrete () → WholeRosterNotTrapped m () →
    Background m G part →
    GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse part name →
    GodExists name

/-- true is always present. false is present just when P and grounds
true in that event. The raw edge stays fixed under the actuality guard. -/
def scene (P : Prop) : Profile Unit Bool where
  ontic := ⟨⟨fun _ _ => True⟩, fun _ x => x = true ∨ P,
    fun _ c x => c = false ∧ x = true ∧ P⟩
  concrete := fun _ => True
  grounds := fun _ c x => c = false ∧ x = true

def table (P : Prop) : GradesFrame Unit Bool Unit Unit :=
  CartesianAdequacy.gradesOf (fun x _ => x = true ∨ P)
    (fun _ y x => y = false ∧ x = true ∧ P)
    (fun y x _ => y = false ∧ x = true ∧ P) ()

def nonePart : Bool → Bool → Prop := fun _ _ => False

/-- Use all five clauses of the full description to determine the
extension in the test. No naming of a maximum by fiat. -/
def described (P : Prop) (x : Bool) : Prop :=
  let G := table P
  IsMaximumIn G.InAct G.MoreIn G.esse x ∧ CausesAllInGenus G.InAct G.CausesIn G.esse x ∧
    CausesEveryPerfectionOfOthers G.InAct G.CausesIn x ∧ RemoteFromAll nonePart x ∧
    ∀ y, IsMaximumIn G.InAct G.MoreIn G.esse y → y = x

def Cases : Prop :=
  ∀ P : Prop,
    let m := scene P
    let G := table P
    InhabitedConcreteAt m.ontic m.concrete () ∧ WholeRosterNotTrapped m () ∧
    Background m G nonePart ∧
    GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse nonePart (described P) ∧
    NoDenial (described P) ∧
    (Inspected m () ↔ P ∨ ¬ P) ∧
    (ActualRootExistsAt m () ↔ P ∨ ¬ P) ∧
    (GodExists (described P) ↔ P ∨ ¬ P)

def IdentityBoundary : Prop := ∀ B : Type, FromRoot B ↔ StableIdentity B

def RosterBoundary : Prop := FromRoster ↔ ExcludedMiddle

end Test
end TruthCore.Causality.RootJudgment
