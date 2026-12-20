import TruthCore.Causality.NamedNecessity

namespace TruthCore.Results.Causality.NamedNecessity
open TruthCore.Case.Catholicism
open TruthCore.Causality.BruteFoundationBoundary (Profile EveryContingentGroundedAt)
open TruthCore.Causality.ActualAncestralSource (GodReachesActualConcreta)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.NamedNecessity
open TruthCore.Modal.ModalOntologicalCase (NecessaryGodConcreteAt)
open TruthCore.Logic (ExcludedMiddle)

theorem necessary {W : Type} (σ : Signature) (m : Profile W σ.Being) (w : W)
    (hGod : GodExists σ.IsGod) (hReach : GodReachesActualConcreta m w σ.IsGod)
    (hRoot : ActualRootExistsAt m w) (hDep : EveryContingentGroundedAt m w)
    (em : ExcludedMiddle) : NecessaryGodConcreteAt σ m w := by
  sorry

theorem dependence {W : Type} (σ : Signature) (m : Profile W σ.Being) (w : W)
    (hNecessary : NecessaryGodConcreteAt σ m w)
    (hReach : GodReachesActualConcreta m w σ.IsGod) : EveryContingentGroundedAt m w := by
  sorry

theorem variation : Variation := by
  sorry

end TruthCore.Results.Causality.NamedNecessity
