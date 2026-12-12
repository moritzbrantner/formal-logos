module

public import TruthCore.Causality.CompactSuppliers
public import TruthCore.Causality.CartesianAdequacy
public import TruthCore.Causality.EsseCausePriority
public import TruthCore.Causality.DirectEsseRootUniquenessAtBeing

/-! Analyst comparison of one grounding step with a positive path at esse.
Only the world-independent fields of the grades frame enter. The profile
fixes existence and the selected grounding relation. Attribution deferred. -/
@[expose] public section
namespace TruthCore.Causality.DirectRootSupply

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.Grades (GradesFrame)

/-- At the selected world, each distinct cause of an actual concretum's
esse reaches that very concretum through one or more actual concrete grounds.
The source is required to be actual even when not given as such. -/
def EsseCauseHasPath {W B V T R : Type} (m : Profile W B) (w : W)
    (G : GradesFrame V B T R) : Prop :=
  ∀ c x, c ≠ x → ActualConcrete m w x → G.CausesIn c x G.esse →
    Relation.TransGen (ActualConcreteGround m w) c x

/-- Auxiliary profile for applying the direct theorem. A step here can span
many original steps. No identification of the two relations is assumed. -/
def paths {W B : Type} (m : Profile W B) : Profile W B :=
  {m with grounds := fun v => Relation.TransGen (ActualConcreteGround m v)}

namespace Control
open TruthCore.Causality.RetainedGround.Model (Role fork link)
open TruthCore.Causality.RetainedGround.Model.Role
open TruthCore.Causality.CartesianAdequacy (gradesOf)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.CompactSuppliers (NecessarySupply)
open TruthCore.Causality.EsseCausePriority (ActualEsseCausePriority)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

/-- With mediation the source also answers for the recipient. -/
def scope (via : Bool) (c x : Role) : Prop :=
  link c x ∨ (via = true ∧ c = source ∧ x = recipient)

/-- All have esse. The source and recipient also have the other perfection. -/
def act (x : Role) (r : Bool) : Prop := r = false ∨ x = source ∨ x = recipient

def frame (cause prior : Bool) : GradesFrame Unit Role Unit Bool :=
  {gradesOf act (fun r c x => c = source ∧ x ≠ source ∧ act x r)
      (fun c x r => scope cause c x ∧ act x r) false with
    PriorSimply := scope prior}

def part (p x : Role) : Prop := p = middle false ∧ x = recipient
def named (x : Role) : Prop := x = source
def emptyName (_ : Role) : Prop := False

/-- The non-modal inputs other than priority correspondence and maximum
causation, which are varied separately. -/
def Other (G : GradesFrame Unit Role Unit Bool) (name : Role → Prop) : Prop :=
  ExistingInActAt fork.ontic G.InAct G.esse none ∧
  EsseCauseHasPath fork none G ∧
  GradesToMaximumAtBeing G.InAct G.MoreIn G.esse ∧
  ActualityOnlyInsofarAsBeingReading G.InAct G.esse ∧
  UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse ∧
  NoComponentIsFirstBeingReading part G.PriorSimply ∧
  GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse part name

def Genus (G : GradesFrame Unit Role Unit Bool) : Prop :=
  MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse

def Priority (G : GradesFrame Unit Role Unit Bool) : Prop :=
  ActualEsseCausePriority fork none G.CausesIn G.esse G.PriorSimply

def Direct (G : GradesFrame Unit Role Unit Bool) : Prop :=
  EsseCauseIsActualConcreteGround fork none G.CausesIn G.esse

/-- Compare the original priority correspondence, priority following the
same paths as causes, and immediate causes alone with no named being. -/
def Tests : Prop :=
  ExcludedMiddle ∧ NecessaryActualRootAt fork none ∧ ¬ NecessarySupply fork none ∧
  (Other (frame true false) named ∧ Genus (frame true false) ∧
    SimplyPriorIsActualConcreteGround fork none (frame true false).PriorSimply ∧
    ¬ Priority (frame true false) ∧ ¬ Direct (frame true false) ∧ GodExists named) ∧
  (Other (frame true true) named ∧ Genus (frame true true) ∧
    SimplyPriorIsActualConcreteGround (paths fork) none (frame true true).PriorSimply ∧
    Priority (frame true true) ∧ ¬ Direct (frame true true) ∧
    ¬ SimplyPriorIsActualConcreteGround fork none (frame true true).PriorSimply ∧
    GodExists named) ∧
  (Other (frame false false) emptyName ∧ ¬ Genus (frame false false) ∧
    SimplyPriorIsActualConcreteGround fork none (frame false false).PriorSimply ∧
    Priority (frame false false) ∧ Direct (frame false false) ∧ ¬ GodExists emptyName)
end Control
end TruthCore.Causality.DirectRootSupply
