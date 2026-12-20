module

public import TruthCore.Causality.CompactSuppliers
public import TruthCore.Causality.ExerciseContribution

/-! Analyst conditions for compactness of direct grounds. The actual
exercise table and the modal profile are independent inputs. Their
agreement on actual contributions to existence is an open bridge. -/

@[expose] public section
namespace TruthCore.Causality.SupplierRecords
open TruthCore.Causality.JointGroups (Exercise)
open TruthCore.Causality.ExerciseContribution (Step)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.CompactSuppliers
open TruthCore.Causality.CompactAncestry (CompactPopulation)
open TruthCore.Causality.RetainedGround (Retention)
open TruthCore.Causality.SubtractionArgument (ConcretePresence)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)

variable {W B E G S : Type}

/-- Keep the witness record of a single Step. The parameter esse selects
occurrences interpreted as an individual's existence. A contributor must
occur and its record must be admitted and exercised. -/
def row (e : Exercise B E G S) (esse : E → Prop) (x : B) (g : G) : Set B :=
  {y | e.exercisedGroups.admitted g ∧ esse (e.groups.effect g) ∧
    e.bearer (e.groups.effect g) = x ∧ e.occurs e.actual (e.groups.effect g) ∧
    ∃ u ∈ e.groups.contributors g, e.occurs e.actual u ∧ e.bearer u = y}

/-- Two directions of the interpretation bridge. No mediated path or
mere enabler qualifies by that fact alone. -/
def Matches (m : Profile W B) (w : W) (e : Exercise B E G S) (esse : E → Prop) : Prop :=
  ∀ x, ActualConcrete m w x → NecessaryAt m.ontic w x →
    ∀ y, ActualConcrete m w y →
      (ActualConcreteGround m w y x ↔
        ∃ u v, e.bearer u = y ∧ e.bearer v = x ∧ esse v ∧ Step e u v)

/-- A finite choice of records per recipient covers all actual concrete
contributors. The total record set and the contributors per record may be infinite. -/
def FiniteCover (m : Profile W B) (w : W) (e : Exercise B E G S) (esse : E → Prop) : Prop :=
  ∀ x, ActualConcrete m w x → NecessaryAt m.ontic w x →
    ∃ s : Finset G, ∀ y, ActualConcrete m w y → (∃ g, y ∈ row e esse x g) →
      ∃ g ∈ s, y ∈ row e esse x g

/-- Each contributor set is closed relative to the actual population. -/
def ClosedRows (m : Profile W B) (w : W) (T : TopologicalSpace B)
    (e : Exercise B E G S) (esse : E → Prop) : Prop :=
  ∀ x, ActualConcrete m w x → NecessaryAt m.ontic w x →
    ∀ g, ∃ U : Set B, @IsClosed B T U ∧
      ∀ y, ActualConcrete m w y → (y ∈ U ↔ y ∈ row e esse x g)

/-- The separate, positive test for membership in a record. -/
def OpenRows (m : Profile W B) (w : W) (T : TopologicalSpace B)
    (e : Exercise B E G S) (esse : E → Prop) : Prop :=
  ∀ x, ActualConcrete m w x → NecessaryAt m.ontic w x →
    ∀ g, ∃ U : Set B, @IsOpen B T U ∧
      ∀ y, ActualConcrete m w y → (y ∈ U ↔ y ∈ row e esse x g)

/-- The coarsest topology making the accessible concrete populations closed. -/
abbrev byAbsence (m : Profile W B) (w : W) : TopologicalSpace B :=
  TopologicalSpace.generateFrom
    {U | ∃ v, m.ontic.frame.access w v ∧ U = {y | ConcretePresence m y v}ᶜ}

namespace Test
open TruthCore.Causality.CompactSuppliers.Model (scene topology)

/-- Keep the population of the earlier model with recipient zero. The
extra point supplies zero exactly when the extra record is exercised. -/
def profile (on : Bool) : Profile Nat (Option Nat) :=
  { scene (some 0) with grounds := fun v y x =>
      (scene (some 0)).grounds v y x ∧ (y ≠ none ∨ on = true) }

/-- One token per bearer, all occurring in the base scenario. The extra
record includes every candidate except zero and one. Singletons include
each positive index separately. All records are admitted. -/
def table (on : Bool) : Exercise (Option Nat) (Option Nat) (Option Nat) Unit where
  groups := {
    contributors := fun g => match g with
      | none => {some 0, some 1}ᶜ
      | some n => {some (n + 1)}
    enablers := fun _ => ∅
    effect := fun _ => some 0
    admitted := fun _ => True }
  bearer := id
  occurs := fun _ _ => True
  actual := ()
  allowed := fun _ => True
  exercised := fun g => g ≠ none ∨ on = true

def Common (on : Bool) : Prop :=
  let m := profile on
  let e := table on
  e.coherent ∧ Matches m 0 e (fun _ => True) ∧
    ClosedRows m 0 topology e (fun _ => True) ∧ OpenRows m 0 topology e (fun _ => True) ∧
    CompactPopulation m 0 topology ∧ ClosedPresence m 0 topology ∧ Retention m 0 ∧
    NecessaryAt m.ontic 0 (some 0) ∧
    (∀ n, ActualConcreteGround m 0 (some (n + 1)) (some 0)) ∧
    ¬ ClosedRows m 0 (byAbsence m 0) e (fun _ => True)

def Comparison : Prop :=
  (∀ on, Common on) ∧
    (FiniteCover (profile true) 0 (table true) (fun _ => True) ∧
      CompactSupplies (profile true) 0 topology ∧ NecessarySupply (profile true) 0) ∧
    (¬ FiniteCover (profile false) 0 (table false) (fun _ => True) ∧
      ¬ CompactSupplies (profile false) 0 topology ∧ ¬ NecessarySupply (profile false) 0) ∧
    ¬ Matches (profile false) 0 (table true) (fun _ => True)

end Test
end TruthCore.Causality.SupplierRecords
