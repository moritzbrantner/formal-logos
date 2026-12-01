module

public import TruthCore.Causality.ApprehensionOrigin
public import TruthCore.Results.Causality.ThinkingRootFork.Solution
public import TruthCore.Logic.RootDescent

/-! The weakest sufficient foundation premise for the apprehension origin fork
(#1017). Minimal descent needs accessibility only of apprehending ground
predecessors; nonapprehending grounds below the selected bearer may regress or
cycle. Selected-cone well-foundedness implies that accessibility, and a finite
control shows the implication is strict. No premise is established. -/

@[expose] public section

namespace TruthCore.Results.Causality.ApprehensionOriginAccessible

open TruthCore.Causality.ApprehensionOrigin
open TruthCore.Alternatives.ChineseRoom (Frame)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.SelectedAncestry (Cone ConeWellFounded coneWellFounded_iff_acc)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.RootDescent (acc_exists_minimal)
open TruthCore.Results.Causality.ThinkingRootFork
  (actualOfPositiveGroundPath ancestorOfPositiveGroundPath)

/-- Actual apprehension and accessibility of apprehending ground predecessors
locate an apprehending ancestor with no apprehending predecessor, classified as
a selected-relation root or a grounded terminal apprehender. Nonapprehending
grounds are not required to be well-founded. -/
theorem apprehensionOriginOfAccessible {W B α C K E : Type}
    (m : Profile W B) (w : W) (F : Frame B α C K E) (selected : B)
    (hActual : SelectedActualApprehender m w F selected)
    (hAcc : ApprehendingPredecessorAccessible m w F selected)
    (hEM : ExcludedMiddle) : ApprehensionOriginFork m w F selected := by
  obtain ⟨x, ⟨hCone, hApprehends⟩, hMinimal⟩ := acc_exists_minimal
    (r := ApprehendingPredecessor m w F)
    (P := fun x => Cone m w selected x ∧ Apprehender F x)
    (fun _ _ => hEM _) hAcc
    ⟨⟨hActual.1, Relation.ReflTransGen.refl⟩, hActual.2⟩
  have hNoEarlier : NoApprehendingPredecessor m w F x := by
    intro y hPath hApprehendsY
    exact hMinimal y ⟨hApprehendsY, hPath⟩
      ⟨⟨actualOfPositiveGroundPath m w hPath,
        ancestorOfPositiveGroundPath m w hPath hCone.2⟩, hApprehendsY⟩
  obtain ⟨content, hContent⟩ := hApprehends
  refine ⟨x, content, hCone, hContent, hNoEarlier, ?_⟩
  rcases hEM (∃ y, ActualConcreteGround m w y x) with hGrounded | hNoGround
  · exact Or.inr hGrounded
  · exact Or.inl ⟨hCone.1, fun y hy => hNoGround ⟨y, hy⟩⟩

/-- Selected-cone well-foundedness implies apprehending-predecessor
accessibility at the selected bearer, for every understanding frame. Every
apprehending predecessor lies in the cone, where the cone premise gives
accessibility under actual concrete grounding and hence under its transitive
closure. No actuality of the selected bearer is needed. -/
theorem apprehendingAccessibleOfConeWellFounded {W B α C K E : Type}
    (m : Profile W B) (w : W) (F : Frame B α C K E) (selected : B)
    (hFounded : ConeWellFounded m w selected) :
    ApprehendingPredecessorAccessible m w F selected := by
  refine Acc.intro _ (fun y hy => ?_)
  have hAccY : Acc (ActualConcreteGround m w) y :=
    (coneWellFounded_iff_acc m w selected).mp hFounded y
      ⟨actualOfPositiveGroundPath m w hy.2,
        ancestorOfPositiveGroundPath m w hy.2 Relation.ReflTransGen.refl⟩
  exact Subrelation.accessible (fun h => h.2) hAccY.transGen

/-- The finite control satisfies the selected actual-apprehender premise and
apprehending-predecessor accessibility while its selected cone is not
well-founded, so the weakening is strict. -/
theorem strictness : Control.Strictness := by
  refine ⟨⟨⟨trivial, trivial⟩, ⟨(), rfl⟩⟩, Acc.intro _ (fun y hy => ?_), fun hWF => ?_⟩
  · obtain ⟨⟨_, hTrue⟩, hPath⟩ := hy
    have hEq : y = true := hTrue
    subst hEq
    obtain ⟨_, hFirst, _⟩ := Relation.TransGen.head'_iff.mp hPath
    exact Bool.noConfusion hFirst.2.2
  · let a : {x // Cone Control.profile () true x} :=
      ⟨false, ⟨trivial, trivial⟩, Relation.ReflTransGen.single ⟨trivial, trivial, rfl⟩⟩
    have hLoop : ∀ b, Acc (fun a b : {x // Cone Control.profile () true x} =>
        Control.profile.grounds () a.val b.val) b → b = a → False := by
      intro b hb
      induction hb with
      | intro b _ ih =>
        intro hba
        subst hba
        exact ih a rfl rfl
    exact hLoop a (hWF.apply a) rfl

end TruthCore.Results.Causality.ApprehensionOriginAccessible
