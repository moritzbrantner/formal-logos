module

public import TruthCore.Causality.ApprehensionOrigin
public import TruthCore.Results.Causality.ThinkingRootFork.Solution
public import TruthCore.Logic.RootDescent

@[expose] public section

namespace TruthCore.Results.Causality.ApprehensionOrigin

open TruthCore.Causality.ApprehensionOrigin
open TruthCore.Alternatives.ChineseRoom (Frame)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.SelectedAncestry (Cone ConeWellFounded accessibleOfConeWellFounded)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.RootDescent (acc_exists_minimal)
open TruthCore.Results.Causality.ThinkingRootFork
  (actualOfPositiveGroundPath ancestorOfPositiveGroundPath)

/-- Actual apprehension and well-founded actual grounding locate an
apprehending ancestor with no apprehending predecessor. Its root/grounded
classification does not decide whether a noncognitive realization explains
the apprehension or whether intellect is a pure perfection. -/
theorem apprehensionOrigin {W B α C K E : Type}
    (m : Profile W B) (w : W) (F : Frame B α C K E) (selected : B)
    (hActual : SelectedActualApprehender m w F selected)
    (hFounded : ConeWellFounded m w selected)
    (hEM : ExcludedMiddle) : ApprehensionOriginFork m w F selected := by
  have hAcc := accessibleOfConeWellFounded m w selected hActual.1 hFounded
  obtain ⟨x, ⟨hCone, hApprehends⟩, hMinimal⟩ := acc_exists_minimal
    (P := fun x => Cone m w selected x ∧ Apprehender F x)
    (fun _ _ => hEM _) hAcc.transGen
    ⟨⟨hActual.1, Relation.ReflTransGen.refl⟩, hActual.2⟩
  have hNoEarlier : NoApprehendingPredecessor m w F x := by
    intro y hPath hApprehendsY
    exact hMinimal y hPath
      ⟨⟨actualOfPositiveGroundPath m w hPath,
        ancestorOfPositiveGroundPath m w hPath hCone.2⟩, hApprehendsY⟩
  obtain ⟨content, hContent⟩ := hApprehends
  refine ⟨x, content, hCone, hContent, hNoEarlier, ?_⟩
  rcases hEM (∃ y, ActualConcreteGround m w y x) with hGrounded | hNoGround
  · exact Or.inr hGrounded
  · exact Or.inl ⟨hCone.1, fun y hy => hNoGround ⟨y, hy⟩⟩

end TruthCore.Results.Causality.ApprehensionOrigin
