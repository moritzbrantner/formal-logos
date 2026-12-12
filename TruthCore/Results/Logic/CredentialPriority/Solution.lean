module

public import TruthCore.Logic.CredentialPriority
public import TruthCore.Results.Logic.EpistemicReasonBearer.Solution
public import TruthCore.Results.Logic.EpistemicUnderminers.Solution
public import TruthCore.Results.Logic.ExcludedMiddleIffDne.Solution

@[expose] public section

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
  intro absent
  obtain ⟨a, p, reason⟩ :=
    EpistemicReasonBearer.reasonsFromWarrant (joint f d b) f.Reason accepted basis counts
  obtain ⟨r, hr⟩ := (presented a p).mp reason
  -- In the induction step each earlier active instance is already impossible.
  -- No decision procedure for the set of earlier supports is needed.
  have impossible (x : Instance f) : ¬ Active f a x := by
    induction (wf a).apply x with
    | intro y _ ih =>
      intro active
      obtain ⟨c, hc⟩ := certified a y active
      obtain ⟨bb, supports, survives⟩ := basis a c hc.2.1 hc.2.2
      have someReason := (presented a c).mp (counts a bb c supports survives)
      exact absent ⟨a, y, c, active, hc, someReason, fun t ht earlier => ih (t, c) earlier ht⟩
  exact impossible (r, p) hr

theorem located (f : Frame) (d : CredentialData f) (b : BasisData f)
    (accepted : SomeJustifiedBelief d.believes d.warranted)
    (basis : AcceptedWarrantNeedsBasis (joint f d b))
    (counts : SurvivingBasisGivesReason (joint f d b) f.Reason)
    (presented : ConsiderationPresentation f)
    (certified : UniversalCredential f d)
    (wf : CredentialWellFounded f d)
    (em : ExcludedMiddle) :
    CredentialWithoutPriorReason f d := by
  exact ExcludedMiddleIffDne.excludedMiddleIffDoubleNegationElimination.mp em _
    (irrefutable f d b accepted basis counts presented certified wf)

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
  exact ⟨EpistemicReasonBearer.populationFromReasons f.Reason rep m InAct esse w
    (EpistemicReasonBearer.reasonsFromWarrant (joint f d b) f.Reason accepted basis counts)
    present classify, located f d b accepted basis counts presented certified wf⟩

private theorem flatControlUncalibrated (b : BasisData goalRelative) :
    ¬ (AcceptedWarrantNeedsBasis (joint goalRelative flatData b) ∧
      SurvivingBasisGivesReason (joint goalRelative flatData b) goalRelative.Reason) := by
  rintro ⟨hNeeds, hCounts⟩
  obtain ⟨bb, hs, hu⟩ := hNeeds () Content.rain trivial trivial
  have h : Content.rain = Content.even := hCounts () bb _ hs hu
  cases h

private theorem directCredential (x : Instance directFrame) :
    Credential directFrame directData () x true :=
  ⟨rfl, trivial, trivial⟩

private theorem directNoPrior : ¬ PriorCredentialReason directFrame directData := by
  intro h
  obtain ⟨_, _, hbad⟩ := h () ((), false) true trivial (directCredential _)
  exact hbad

/-- The flat profile admits no calibration; the direct profile meets every
epistemic premise and exhibits the witness. -/
theorem controls : CredentialPriorityControls := by
  refine ⟨flatControlUncalibrated, ⟨(), false, trivial, trivial⟩,
    fun _ _ _ _ => ⟨(), trivial, fun h => h⟩, fun _ _ _ _ _ => trivial, ?_, ?_, ?_,
    directNoPrior, ?_, directCredential _, directCredential _⟩
  · intro _ _
    exact ⟨fun _ => ⟨(), trivial⟩, fun _ => trivial⟩
  · intro _ _ _
    exact ⟨true, directCredential _⟩
  · intro _
    exact ⟨fun x => Acc.intro x (fun _ h => False.elim h)⟩
  · exact ⟨(), ((), false), true, trivial, directCredential _, ⟨(), trivial⟩,
      fun _ _ h => h⟩

end TruthCore.Results.Logic.CredentialPriority
