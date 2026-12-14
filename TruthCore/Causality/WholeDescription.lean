module

public import TruthCore.Causality.DirectRootSupply
public import TruthCore.Causality.RootDescription
public import TruthCore.Causality.TermSenseForks4
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article7Uniting
public import TruthCore.Results.Causality.SharedOrigins.Applications

/-! Analyst comparison for #143. Attribution deferred. The nominal description
and the longer attribute description differ already on composition. -/
@[expose] public section
namespace TruthCore.Causality.WholeDescription

open BruteFoundationBoundary (Profile)
open NecessaryRootFork (ActualRoot)
open NecessaryConcreteRouteBridge
open DirectRootSupply (EsseCauseHasPath)
open Grades (GradesFrame)
open TermSenseForks (NominalGod)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)

/-- For one actual root, test the naming rule on every proposed extension
and the distinct-cause rule on every proposed classification of composites.
The unindexed rule also covers candidates lacking esse in act. -/
def Boundary {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (ComponentOf : B → B → Prop) : Prop :=
  ∃ n, ActualRoot m w n ∧ NecessaryAt m.ontic w n ∧
    NominalGod G.InAct G.MoreIn G.CausesIn G.esse ComponentOf n ∧
    (∀ name : B → Prop, GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn
      G.esse ComponentOf name ↔ name n) ∧
    ∀ Composite : B → Prop,
      CompositeHasAUnitingCauseReading Composite G.CausesIn G.esse ↔
        IsSimple Composite n ∧ CompositeHasAUnitingCauseReading
          (fun x => Composite x ∧ ¬ G.InAct x G.esse) G.CausesIn G.esse

namespace Control
open WorldwiseCompositeGround
open WorldwiseCompositeGround.Body
open TruthCore.Results.Causality.SharedOrigins (mixed localBody)
open CausalPowerConcreteness (IntendedProfile P2At P3At)
open CartesianAdequacy (gradesOf)
open ExistenceActuality (ExistingInActAt)
open DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open PrimaPars.Question3.Article7Uniting (CompositeHasTwoDistinctComponentsReading)

abbrev World := Bool × Bool

/-- A model assignment to the component parameter. Take the actual proper
parts in the local order, transported along the world-specific bijection.
No inference from parthood to the unrestricted component reading is assumed. -/
def component (w : World) (p x : Body) : Prop :=
  actualProperPart false (localBody w p) (localBody w x)

def composite (w : World) (x : Body) : Prop := ∃ p, component w p x

/-- The extra perfection is held by the whole and one of the two present atoms. -/
def act (w : World) (x : Body) (r : Bool) : Prop :=
  mixed.ontic.ExistsAt w x ∧ (r = false ∨ localBody w x ≠ atom false false)

/-- A separate instance of the unindexed grades frame at each selected world.
The whole outranks each other bearer in the respects that bearer has.
Priority and causation are assigned from support, independently of the order. -/
def frame (w : World) : GradesFrame Unit Body Unit Bool :=
  { gradesOf (act w) (fun r c x => c = whole ∧ x ≠ whole ∧ act w x r)
      (fun c x r => mixed.ontic.Causes w c x ∧ act w x r) false with
    PriorSimply := mixed.grounds w }

/-- Exactly the inputs of the path argument before naming, at w. -/
def Inputs (w : World) : Prop :=
  let G := frame w
  NecessaryActualRootAt mixed w ∧ TruthCore.Logic.ExcludedMiddle ∧
  SimplyPriorIsActualConcreteGround mixed w G.PriorSimply ∧
  MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse ∧
  ExistingInActAt mixed.ontic G.InAct G.esse w ∧ EsseCauseHasPath mixed w G ∧
  GradesToMaximumAtBeing G.InAct G.MoreIn G.esse ∧
  ActualityOnlyInsofarAsBeingReading G.InAct G.esse ∧
  UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse ∧
  NoComponentIsFirstBeingReading (component w) G.PriorSimply

/-- Even allowing all other fields to vary, the longer description still
requires a root that is simple under the specified classification. -/
def NoLongerDescription (w : World) (Composite : Body → Prop) : Prop :=
  ∀ (P : Type) (p : PrimaPars.Question3.Article4.Profile Body P Bool)
    (good potency : Body → Bool → Prop)
    (matter infinite eternal intellect will : Body → Prop),
    ¬ RootDescription.UniqueDescription mixed w p good potency (frame w).MoreIn
      (frame w).PriorSimply (component w) Composite matter infinite eternal intellect will

def Tests : Prop :=
  (∃ p : IntendedProfile World Body, p.underlying = mixed ∧
    (∀ x, ¬ p.abstract x) ∧ (∀ v x, p.hasCausalPower v x ↔ x = whole) ∧
    ∀ v, P2At p v ∧ P3At p v) ∧
  SharedOrigins.Active mixed (false, false) ∧
  (¬ ∃ x, (∃ v, component v x whole) ∧ NecessaryAt mixed.ontic (false, false) x) ∧
  ∀ w, let G := frame w
    Inputs w ∧ ActualRoot mixed w whole ∧ NecessaryAt mixed.ontic w whole ∧
    NominalGod G.InAct G.MoreIn G.CausesIn G.esse (component w) whole ∧
    (∀ name : Body → Prop, GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn
      G.esse (component w) name ↔ name whole) ∧
    composite w whole ∧ CompositeHasTwoDistinctComponentsReading (composite w) (component w) ∧
    (∃ a b, component w a whole ∧ component w b whole ∧
      G.MoreIn G.esse whole a ∧ G.CausesIn whole a true ∧ ¬ G.InAct b true) ∧
    ¬ CompositePosteriorToComponentsReading (component w) G.PriorSimply ∧
    (∀ x, composite w x → G.InAct x G.esse) ∧
    ∀ Composite : Body → Prop, (∀ x, composite w x → Composite x) →
      ¬ CompositeHasAUnitingCauseReading Composite G.CausesIn G.esse ∧
      NoLongerDescription w Composite
end Control
end TruthCore.Causality.WholeDescription
