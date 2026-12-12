import TruthCore.Causality.SupplierEvidence
import TruthCore.Results.Causality.MaximumCausation.Solution

namespace TruthCore.Results.Causality.SupplierEvidence
open TruthCore.Causality.SupplierEvidence
open TruthCore.Causality.JointSuppliers (Node)
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.HeadlessCausalAncestry (AncestorCone)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)

theorem joining {B P R I V : Type} (p : Profile B P R)
    (read : Readout p I V) (keep seen : Register p V)
    (hLocal : LocalOutputs p read) (hCover : Coverage p read keep seen)
    (hMissing : MissingPairs p keep seen) : LocalForksJoin (graph p) := by
  sorry

open TruthCore.Causality.SupplierEvidence.Control
open TruthCore.Causality.JointSuppliers.Control (a b r)
open TruthCore.Causality.MaximumCausation.Control (plural)
open TruthCore.Causality.RootPositiveIntellectWillControl (profile)

theorem comparison : Comparison := by
  sorry

theorem shift : Shift := by
  sorry

end TruthCore.Results.Causality.SupplierEvidence
