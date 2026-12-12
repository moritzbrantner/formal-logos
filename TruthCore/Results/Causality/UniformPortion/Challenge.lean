import TruthCore.Causality.UniformPortion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace TruthCore.Results.Causality.UniformPortion
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.ComponentFirstness
open TruthCore.Causality.ComponentDependence
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Mereology.UniversalFusionBoundary
open TruthCore.Ontology.Spatiotemporal (Frame PartOfSpacetime Located)
open TruthCore.Ontology.Naturalism
open TruthCore.Ontology.NaturalismContrasts
open TruthCore.Ontology.NaturalismConsequences
open TruthCore.Causality.UniformPortion
open TruthCore.Causality.ActPriorityThetaEight (ActInBeingAndPotencyMakeComposite)
open TruthCore.Causality.Round2Grounding (ParticipatedEsseHasDistinctCause)
open TruthCore.German.Kant.CosmologicalInference (Ontic)

theorem crossing {B : Type} (part : B → B → Prop) (atSpan : B → Span)
    (material : CommonMaterial part atSpan) (p x : B) (hp : part p x)
    (uniform : Uniform part atSpan p x) : ∃ z, part z p ∧ z ≠ p := by
  sorry

theorem dependence {W B T R : Type} (G : GradesFrame W B T R)
    (part : B → B → Prop) (atSpan : B → Span) (pot : B → R → Prop)
    (received composite : B → Prop)
    (cover : Coverage part atSpan pot received)
    (material : CommonMaterial part atSpan)
    (make : PartMakesComposite part composite)
    (take : ParticipatedEsseHasDistinctCause received G.CausesIn G.esse)
    (mixed : ActInBeingAndPotencyMakeComposite G.InAct pot G.esse composite)
    (unite : CompositeHasAUnitingCauseReading composite G.CausesIn G.esse) :
    DependentComponents G part := by
  sorry

theorem witness {W B T R : Type} (m : Profile W B) (w : W)
    (G : GradesFrame W B T R) (part : B → B → Prop) (composite : B → Prop)
    (existsRoot : ActualRootExistsAt m w)
    (existing : ExistingInActAt m.ontic G.InAct G.esse w)
    (ground : EsseCauseIsActualConcreteGround m w G.CausesIn G.esse)
    (unite : CompositeHasAUnitingCauseReading composite G.CausesIn G.esse)
    (dep : DependentComponents G part) :
    ExistingSimpleRemote m.ontic part composite w := by
  sorry

theorem againstPart {W B : Type} (o : Ontic W B) (F : Frame B) (w : W)
    (part : B → B → Prop) (composite : B → Prop)
    (candidate : ExistingSimpleRemote o part composite w)
    (proper : ExistingProperPartsAreComponents o F part w)
    (internal : ExistingComponentsMakeWholeComposite o F part composite w)
    (two : TwoExist o w) :
    ExistenceNaturalismFails o (PartOfSpacetime F) w := by
  sorry

theorem continuousCase : Control.ContinuousCase := by
  sorry

theorem atomicCase : Control.AtomicCase := by
  sorry

end TruthCore.Results.Causality.UniformPortion
