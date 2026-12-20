import TruthCore.Logic.CredentialPriority
import TruthCore.Results.Logic.EpistemicReasonBearer.Solution
import TruthCore.Results.Logic.EpistemicUnderminers.Solution
import TruthCore.Results.Logic.ExcludedMiddleIffDne.Solution

namespace TruthCore.Results.Logic.CredentialPriority

open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.EpistemicCredentialing
open TruthCore.Logic.EpistemicReasonBearer
open TruthCore.Logic.EpistemicUnderminers
open TruthCore.Logic.GlobalThesisBoundaries
open TruthCore.Logic.CredentialPriority
open TruthCore.German.Kant.CosmologicalInference (Ontic)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Ontology.ConcreteAbstract (HasEsseInRe)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)

theorem irrefutable (f : Frame) (d : CredentialData f) (b : BasisData f)
    (accepted : SomeJustifiedBelief d.believes d.warranted)
    (basis : AcceptedWarrantNeedsBasis (joint f d b))
    (counts : SurvivingBasisGivesReason (joint f d b) f.Reason)
    (presented : ConsiderationPresentation f)
    (certified : UniversalCredential f d)
    (wf : CredentialWellFounded f d) :
    ¬¬ CredentialWithoutPriorReason f d := by
  sorry

theorem located (f : Frame) (d : CredentialData f) (b : BasisData f)
    (accepted : SomeJustifiedBelief d.believes d.warranted)
    (basis : AcceptedWarrantNeedsBasis (joint f d b))
    (counts : SurvivingBasisGivesReason (joint f d b) f.Reason)
    (presented : ConsiderationPresentation f)
    (certified : UniversalCredential f d)
    (wf : CredentialWellFounded f d)
    (em : ExcludedMiddle) :
    CredentialWithoutPriorReason f d := by
  sorry

theorem withPopulation (f : Frame) (d : CredentialData f) (b : BasisData f)
    {W B R : Type} (rep : f.Agent → B) (m : Ontic W B)
    (InAct : B → R → Prop) (esse : R) (w : W)
    (accepted : SomeJustifiedBelief d.believes d.warranted)
    (basis : AcceptedWarrantNeedsBasis (joint f d b))
    (counts : SurvivingBasisGivesReason (joint f d b) f.Reason)
    (presented : ConsiderationPresentation f)
    (certified : UniversalCredential f d) (wf : CredentialWellFounded f d)
    (present : ReasonBearerPresentAt f.Reason rep m w)
    (classify : ExistingInActAt m InAct esse w) :
    InhabitedConcreteAt m (HasEsseInRe InAct esse) w ∧
    (ExcludedMiddle → CredentialWithoutPriorReason f d) := by
  sorry

theorem controls : CredentialPriorityControls := by
  sorry

end TruthCore.Results.Logic.CredentialPriority
