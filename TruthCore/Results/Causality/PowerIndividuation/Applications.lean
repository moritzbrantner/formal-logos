module

public import TruthCore.Results.Causality.PowerIndividuation.Solution
public import TruthCore.Results.Causality.RootPerfectionExclusion.Solution
public import TruthCore.Results.Causality.RootIndividuation.Solution

@[expose] public section
namespace TruthCore.Results.Causality.PowerIndividuation
open TruthCore.Causality.PowerIndividuation
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.RootMultiplication (HasLimitingPrinciple UnlimitedBeingsShareNature)
open TruthCore.Causality.RootIndividuation (Basis Separates ThereUnlimited)
open TruthCore.Causality.RootPurity (ActualRootsWithoutLimitingPrinciple UnlimitedDeterminationsArePure)
open TruthCore.Causality.RootPerfectionExclusion
open TruthCore.Causality.ConstitutiveNatureUniqueness (ConstitutiveContentComplete)
open TruthCore.Latin.Aquinas.SummaTheologiae (IndividuatingBasisIsIncommunicableReading)
open TruthCore.Logic (ExcludedMiddle)
variable {W B P D : Type}

/-- An application to d516423a. The same content counts as real
determinations at each world, and the same family tests joint possession.
There is no premise admitting every pure determination. -/
theorem fromOmissions (m : Profile W B) (w : W)
    (Composite : B → Prop) (Prior : B → B → Prop) (basis nature esse : B → P)
    (adm : Set D → Prop) (content : P → D → Prop) (pure : D → Prop)
    (em : ExcludedMiddle)
    (here : ActualRootsWithoutLimitingPrinciple m w Composite Prior nature esse)
    (there : ThereUnlimited m w Composite Prior nature esse)
    (anchor : ∀ v, v = w ∨ m.ontic.frame.access w v →
      RootProfilesAdmissible m v adm (fun x => content (nature x)))
    (closed : ∀ v, v = w ∨ m.ontic.frame.access w v →
      NoUnexplainedAbsenceAtRoots m v adm (fun x => content (nature x)))
    (purity : UnlimitedDeterminationsArePure Composite Prior nature esse
      (fun x => content (nature x)) pure)
    (extend : PureExtensionsAdmissible adm pure)
    (start : ActualRootExistsAt m w)
    (individual : IndividuatingBasisIsIncommunicableReading basis)
    (adapter : Basis m w basis nature)
    (separate : Separates m w nature content) :
    NecessaryActualRootAt m w := by
  apply RootIndividuation.necessary m w basis nature content start individual adapter separate
  have limit := RootPerfectionExclusion.positiveExclusionLimits adm _ pure
    Composite Prior nature esse em purity extend
  refine matching m w Composite Prior nature esse adm content pure em here there ?_ purity limit
  intro v hv x hx _
  exact (RootPerfectionExclusion.noUnexplainedAbsenceIffMaximal adm _ x em
    (anchor v hv x hx)).mp (closed v hv x hx)

/-- Stronger scope for fb3315ca. The extra commitments concern all
unlimited individuals and all principle values, including those
outside the root comparison. -/
theorem sharedNature (Composite : B → Prop) (Prior : B → B → Prop)
    (nature esse : B → P) (adm : Set D → Prop) (content : P → D → Prop) (pure : D → Prop)
    (em : ExcludedMiddle)
    (purity : UnlimitedDeterminationsArePure Composite Prior nature esse
      (fun x => content (nature x)) pure)
    (limit : PositiveProfileExclusionLimits adm (fun x => content (nature x)) pure
      Composite Prior nature esse)
    (maxima : ∀ x, ¬ HasLimitingPrinciple Composite Prior nature esse x →
      Maximal adm (ActualProfile (fun y => content (nature y)) x))
    (complete : ConstitutiveContentComplete content) :
    UnlimitedBeingsShareNature Composite Prior nature esse :=
  fun x y hx hy => complete _ _ (agree Composite Prior nature esse adm _ pure em purity
    limit hx hy (maxima x hx) (maxima y hy))

end TruthCore.Results.Causality.PowerIndividuation
