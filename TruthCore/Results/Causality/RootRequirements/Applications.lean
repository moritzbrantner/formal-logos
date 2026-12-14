module

public import TruthCore.Results.Causality.RootRequirements.Solution
public import TruthCore.Results.Causality.CompactSuppliers.Solution
public import TruthCore.Results.Causality.RootPanel.Solution

/-! Worked application on concrete populations. The supplied rules need not be
the actual grounding menus. Keep overlap and retention explicit. -/

@[expose] public section
namespace TruthCore.Results.Causality.RootRequirements
open TruthCore.Modal.PopulationRequirements
open TruthCore.Results.Modal.PopulationRequirements (survive amalgamate)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessarilyUnderived (ActualReflexive)
open TruthCore.Causality.SubtractionArgument (ConcretePresence SubtractableAt)
open TruthCore.Causality.CompactSuppliers
open TruthCore.Causality.CompactAncestry (CompactPopulation)
open TruthCore.Causality.RetainedGround (Shared Retention)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Logic (ExcludedMiddle)

theorem byRules {W B : Type} (m : Profile W B) (w : W) (r : Rules B)
    (hr : ActualReflexive m.ontic w)
    (hs : Sound r m.ontic.frame (ConcretePresence m) w)
    (hd : DirectedRequirements r)
    (ht : Thinning r m.ontic.frame (ConcretePresence m) w) :
    SubtractableAt m w ∧
    ∀ T : TopologicalSpace B, ClosedPresence m w T → CompactWitness m w T ∧
      (CompactPopulation m w T → Shared m w → CompactSupplies m w T →
       Retention m w → SupplierDescent m w → ExcludedMiddle → NecessaryActualRootAt m w) := by
  have ha := amalgamate _ _ _ _ ht (survive _ _ _ _ hs hd)
  refine ⟨RootPanel.subtract m w hr ha, fun T closed => ?_⟩
  have pick := CompactSuppliers.witness m w T ⟨w, hr⟩ ha closed
  refine ⟨pick, fun pop shared sup keep desc em => ?_⟩
  exact CompactSuppliers.root m w em (CompactSuppliers.individual m w T pick pop shared)
    (CompactSuppliers.supply m w T pick sup keep) desc

end TruthCore.Results.Causality.RootRequirements
