import TruthCore.Explanation.ValueIndependence
import TruthCore.Results.Explanation.AbstractValueFoundation.Solution
import TruthCore.Results.Causality.AxiarchicFoundation.Solution

namespace TruthCore.Results.Explanation.ValueIndependence

open TruthCore.Explanation.ValueIndependence
open TruthCore.Explanation.ValueIndependence.Control
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.PSRStrength (Arena)
open TruthCore.Causality.GoodFavouring (Profile)
open TruthCore.Causality.AxiarchicFoundation (NoIndependentStandIn)

theorem noIndependentStandInOfUnderived {W B F D S X C : Type}
    (A : Arena W B F) (w : W) (a : B)
    (Has : B → D → Prop) (favours : Profile S X → D) (fact : B → Profile S X → F)
    (Present : S → X → Prop) (stand : B → X → C) (Contains Produces : B → C → Prop)
    (hU : UnderivedInclusivelyAt A w a)
    (hB : SoleFavouringBearer Has favours a)
    (hG : IndependentItemRequiresReason A w Has favours fact Present stand Contains Produces)
    (hT : FavouringReasonsExplainExistence A w a Has favours fact) :
    NoIndependentStandIn Has favours Present stand Contains Produces := by
  sorry

/-- The selected individual alone needs no restriction on other bearers. -/
theorem atSelectedBearer {W B F D S X C : Type}
    (A : Arena W B F) (w : W) (a : B)
    (Has : B → D → Prop) (favours : Profile S X → D) (fact : B → Profile S X → F)
    (Present : S → X → Prop) (stand : B → X → C) (Contains Produces : B → C → Prop)
    (hU : UnderivedInclusivelyAt A w a)
    (hG : IndependentItemRequiresReason A w Has favours fact Present stand Contains Produces)
    (hT : FavouringReasonsExplainExistence A w a Has favours fact) :
    NoIndependentStandIn (fun b d => b = a ∧ Has b d) favours Present stand Contains Produces := by
  sorry

/-- At the level of facts, identity suffices for transfer. This does not
identify facts by equality of their extensions. -/
theorem transferOfIdentity {W B F D S X : Type}
    (A : Arena W B F) (w : W) (a : B)
    (Has : B → D → Prop) (favours : Profile S X → D) (fact : B → Profile S X → F)
    (h : ∀ φ, Has a (favours φ) → fact a φ = A.exist a) :
    FavouringReasonsExplainExistence A w a Has favours fact := by
  sorry

open TruthCore.Causality.SelectionScope (Outcome)
open TruthCore.Causality.GoodFavouring.Model (better fits fitOrder)
open TruthCore.Causality.ImpersonalFoundationJoint.Control (hasSrc personalSrc favTok)
open TruthCore.Causality.AxiarchicFoundation.Control (Item)
open TruthCore.Explanation.PSRStrength (ContingentPSR)
open TruthCore.Explanation.AbstractValueFoundation.Control (rootCauses)

theorem valueIndependenceControls : ValueIndependenceControls := by
  sorry

end TruthCore.Results.Explanation.ValueIndependence
