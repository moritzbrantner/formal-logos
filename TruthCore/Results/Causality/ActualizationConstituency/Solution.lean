module

public import TruthCore.Causality.ActualizationConstituencyControls
public import TruthCore.Results.Causality.IntentionalUnity.Solution
public import TruthCore.Results.Causality.ActualizationConstituency.ControlProofs
public import TruthCore.Results.Causality.ActualizationConstituency.Restatement

/-! Consequences of the frozen criteria. The prior posterior-constitution
result is reused rather than rebuilding its priority argument. Every
metaphysical application premise stays explicit. -/

@[expose] public section

namespace TruthCore.Results.Causality.ActualizationConstituency

open TruthCore.Causality.ActualizationConstituency
open TruthCore.Causality.IntentionalUnity
open TruthCore.Causality.ImitabilityGrounding
  (FactPriorityAsymmetricAt FactPriorityTransitiveAt)
open TruthCore.Explanation.PSRStrength (Arena)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.PossibiliaContent (RootsConstitutivelySimple)
open TruthCore.Causality.IntentionalExemplarExtension.ObjectiveEminence
  (ConstitutivelySimple)

theorem coverageAudit : CoverageAuditLaw := by
  intro W B F A C I w real b whole eligible realize specification target
    hAsym hTrans hPosterior hContribute hWhole
  constructor
  · exact (TruthCore.Results.Causality.IntentionalUnity.posteriorConstitutionLaws
      W B C A F I w real b whole eligible realize specification target
      hAsym hTrans hPosterior hContribute).2
  · intro hSimple a ha
    obtain ⟨c, hc, hRealize⟩ := hWhole.2
    exact ⟨c, hc, hRealize.trans (hSimple a whole ha hWhole.1).symm⟩

theorem supportCoverage : SupportCoverageLaws := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro B A C S V O real b whole eligible realize support state response
      hProper hLocal hDetect a ha hDistinct
    obtain ⟨c, hc, s, t, hVariation, hDifferent⟩ := hDetect a ha hDistinct
    refine ⟨c, hc, ?_⟩
    by_contra hMissing
    apply hDifferent
    apply hLocal c hc s t
    intro z hz
    apply hVariation.2 z (hProper c hc z hz).2
    intro hza
    subst z
    exact hMissing hz
  · intro B A C real b whole eligible realize support hWhole hSupport hClosed a ha
    by_cases h : a = whole
    · obtain ⟨c, hc, hRealize⟩ := hWhole.2
      exact ⟨c, hc, hRealize.trans h.symm⟩
    · obtain ⟨c, hc, hMember⟩ := hSupport a ha h
      exact hClosed c hc a hMember
  · intro A C eligible realize support hSingleton c hc a ha
    exact ⟨c, hc, (hSingleton c hc a ha).symm⟩

theorem supportClosureAudit : SupportClosureAuditLaw := by
  intro B A C real b whole eligible realize support hProper hWhole hSupport
  constructor
  · exact supportCoverage.2.1 B A C real b whole eligible realize support hWhole hSupport
  · intro hCover c hc a ha
    exact hCover a (hProper c hc a ha).1

theorem simpleSupportConstancy : SimpleSupportConstancyLaw := by
  intro B A C S V O real b whole eligible realize support state response
    hSimple hWhole hProper hLocal c hc s t
  apply hLocal c hc s t
  intro a ha
  have hFactor := hProper c hc a ha
  exact (hFactor.2 (hSimple a whole hFactor.1 hWhole.1)).elim

theorem uniformRoles : UniformRoleLaw := by
  intro B A C K S O real b eligible realize index evaluate response
    hSimple hIntrinsic hAccount hUniform c hc d hd s
  calc
    response s c = evaluate (realize c) (index c) s := hAccount s c
    _ = evaluate (realize d) (index d) s := by
      rw [hSimple (realize c) (realize d) (hIntrinsic c hc) (hIntrinsic d hd),
        hUniform c hc d hd]
    _ = response s d := (hAccount s d).symm

theorem roleGroundTrilemma : RoleGroundTrilemmaLaw := by
  classical
  intro B A C K S O real b eligible realize index evaluate response hIntrinsic hDifference
  by_cases hSimple : ConstitutivelySimple real b
  · right
    by_cases hAccount : IndexedRoleAccount realize index evaluate response
    · right
      obtain ⟨c, hc, d, hd, s, hDifferent⟩ := hDifference
      refine ⟨c, hc, d, hd, ?_⟩
      intro hSameIndex
      apply hDifferent
      calc
        response s c = evaluate (realize c) (index c) s := hAccount s c
        _ = evaluate (realize d) (index d) s := by
          rw [hSimple (realize c) (realize d) (hIntrinsic c hc) (hIntrinsic d hd),
            hSameIndex]
        _ = response s d := (hAccount s d).symm
    · exact Or.inl hAccount
  · exact Or.inl hSimple

theorem roleIndexAudit : RoleIndexAuditLaw := by
  classical
  intro B A C K S O real b eligible realize index evaluate response
    hSimple hIntrinsic hAccount hFaithful
  constructor
  · intro hUniform hDifference
    obtain ⟨c, hc, d, hd, s, hDifferent⟩ := hDifference
    exact hDifferent (uniformRoles B A C K S O real b eligible realize index evaluate response
      hSimple hIntrinsic hAccount hUniform c hc d hd s)
  · intro hNoDifference c hc d hd
    apply hFaithful (realize c) (index c) (index d)
    intro s
    have hAgree : response s c = response s d := by
      by_contra hDifferent
      exact hNoDifference ⟨c, hc, d, hd, s, hDifferent⟩
    have hRealize := hSimple (realize c) (realize d) (hIntrinsic c hc) (hIntrinsic d hd)
    calc
      evaluate (realize c) (index c) s = response s c := (hAccount s c).symm
      _ = response s d := hAgree
      _ = evaluate (realize d) (index d) s := hAccount s d
      _ = evaluate (realize c) (index d) s := by rw [hRealize]

theorem ordinaryControls : Control.OrdinaryControls := ControlProofs.ordinaryControls

theorem omissionControls : Control.OmissionControls := ControlProofs.omissionControls

theorem roleControls : Control.RoleControls := ControlProofs.roleControls

theorem rootsSimpleFromActualization {W B F A C S V O : Type}
    (m : Profile W B) (I : Arena W B F) (w : W) (real : B → A → Prop)
    (D : Presentation B A C F S V O)
    (hAsym : FactPriorityAsymmetricAt I w)
    (hTrans : FactPriorityTransitiveAt I w)
    (hWhole : RootsHaveWholePresentations m w real D)
    (hPosterior : RootSpecificationsPosterior m I w D)
    (hContribute : RootRealizersContribute m I w real D)
    (hLocal : RootsHaveLocalSupports m w real D)
    (hDetect : RootConstituentsDetectable m w real D)
    (hClosed : RootRealizersSupportClosed m w D) :
    RootsConstitutivelySimple m w real := by
  intro b hb
  have hSupport := supportCoverage.1 B A C S V O real b (D.whole b)
    (D.eligible b) (D.realize b) (D.support b) (D.state b) (D.response b)
    (hLocal b hb).1 (hLocal b hb).2 (hDetect b hb)
  have hCover := supportCoverage.2.1 B A C real b (D.whole b)
    (D.eligible b) (D.realize b) (D.support b) (hWhole b hb) hSupport (hClosed b hb)
  exact (TruthCore.Results.Causality.IntentionalUnity.posteriorConstitutionLaws
    W B C A F I w real b (D.whole b) (D.eligible b) (D.realize b)
    (D.specification b) (D.target b) hAsym hTrans (hPosterior b hb)
    (hContribute b hb)).2 hCover

end TruthCore.Results.Causality.ActualizationConstituency
