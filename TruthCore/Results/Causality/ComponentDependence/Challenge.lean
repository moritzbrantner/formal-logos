import TruthCore.Causality.ComponentDependence
namespace TruthCore.Results.Causality.ComponentDependence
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
open TruthCore.Causality.ComponentDependence
open TruthCore.Causality.ComponentFirstness
open TruthCore.Causality.ActPriorityAtFirst

theorem componentsAtBeing {W B T R : Type} (G : GradesFrame W B T R) (part : B → B → Prop)
    (pot : B → R → Prop) (participated composite : B → Prop)
    (split : ComponentIsPotentialOrParticipated part pot participated)
    (receive : TruthCore.Causality.Round2Grounding.ParticipatedEsseHasDistinctCause participated G.CausesIn G.esse)
    (mixed : ActAndPotencyMakeComposite G.InAct pot composite)
    (unite : CompositeHasAUnitingCauseReading composite G.CausesIn G.esse) :
    DependentComponents G part := by
  sorry

theorem exactScope {W B T R : Type} (G : GradesFrame W B T R) (part : B → B → Prop)
    (s : B) (act : G.InAct s G.esse)
    (uncaused : ¬ DistinctCause (fun c y => G.CausesIn c y G.esse) s)
    (all : CausesAllInGenus G.InAct G.CausesIn G.esse s) :
    DependentComponents G part ↔ RemoteFromAll part s := by
  sorry

theorem godExists {W B T R : Type} (m : Profile W B) (w : W) (G : GradesFrame W B T R)
    (part : B → B → Prop) (name : B → Prop)
    (pop : InhabitedConcreteAt m.ontic m.concrete w)
    (roster : WholeRosterNotTrapped m w) (em : ExcludedMiddle)
    (genus : MaximumInGenusCausesAllInGenusReading G.InAct G.MoreIn G.CausesIn)
    (existing : ExistingInActAt m.ontic G.InAct G.esse w)
    (ground : EsseCauseIsActualConcreteGround m w G.CausesIn G.esse)
    (grades : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse)
    (being : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (transfer : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (dep : DependentComponents G part)
    (full : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse part name) :
    GodExists name := by
  sorry

theorem cover {W B T R : Type} [PartialOrder B] (G : GradesFrame W B T R)
    (part : B → B → Prop) (s x u : B) (sx : x ≠ s) (su : s ≤ u) (xu : x ≤ u)
    (act : G.InAct s G.esse)
    (uncaused : ¬ DistinctCause (fun c y => G.CausesIn c y G.esse) s)
    (bridge : ∀ a b, a < b → part a b) :
    (s < u ∧ part s u ∧ ¬ DependentComponents G part) ∨
    (s = u ∧ Composite s ∧ ¬ CompositeHasAUnitingCauseReading Composite G.CausesIn G.esse ∧
      ∀ prior, IsFirstBeing prior s → ¬ CompositePosteriorToComponentsReading part prior) := by
  sorry

theorem comparison : Control.Cases := by
  sorry

theorem repair : Control.Repair := by
  sorry

end TruthCore.Results.Causality.ComponentDependence
