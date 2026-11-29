module

public import TruthCore.Causality.ActualizationConstituencyControls

/-! Finite proofs for the frozen actualization and role controls. These
certify only the supplied interpretations; the role controls do not assert
the full root-application bundle. -/

@[expose] public section

namespace TruthCore.Results.Causality.ActualizationConstituency.ControlProofs

open TruthCore.Causality.ActualizationConstituency
open TruthCore.Causality.IntentionalUnity (RealizersCoverConstituents)
open TruthCore.Causality.IntentionalExemplarExtension.ObjectiveEminence
  (ConstitutivelySimple)

theorem ordinaryControls : Control.OrdinaryControls := by
  simp only [Control.OrdinaryControls, Control.WholeFactorControl,
    Control.DecomposedControl, Control.WholeFixedControl, WholePresented,
    ProperSupports, SupportLocal, ConstituentsDetectable, ProperVariation,
    SupportsCoverConstituents, RealizersClosedUnderSupport, RealizersCoverConstituents,
    SingletonRealizerSupports, AllConstituentsActualAt, ConstitutivelySimple,
    Control.real, Control.whole, Control.wholeRealizer, Control.decomposedRealizer,
    Control.support, Control.state, Control.response, Control.decomposedResponse,
    Function.Injective, TruthCore.Causality.IntentionalUnity.Control.arena,
    Set.mem_univ]
  simp [Fin.forall_fin_succ, Fin.exists_fin_succ, Prod.forall, Prod.exists,
    Bool.forall_bool, Bool.exists_bool]

theorem omissionControls : Control.OmissionControls := by
  simp only [Control.OmissionControls, Control.OmitDetection, Control.OmitLocality,
    Control.OmitProperSupports, WholePresented, ProperSupports, SupportLocal,
    ConstituentsDetectable, ProperVariation, SupportsCoverConstituents,
    Control.real, Control.whole, Control.wholeRealizer, Control.leftSupport,
    Control.wholeSupport, Control.state, Control.response, Control.leftResponse,
    Set.mem_univ, Set.mem_singleton_iff]
  simp [Fin.forall_fin_succ, Prod.forall, Prod.exists, Bool.forall_bool, Bool.exists_bool]

theorem roleControls : Control.RoleControls := by
  simp only [Control.RoleControls, Control.IndexedControl, Control.OmitIndexFaithfulness,
    ConstitutivelySimple, IndexedRoleAccount, IndexFaithful, DifferentRoleProfiles,
    UniformRoleIndex, Control.simpleReal, Control.index,
    Control.evaluate, Control.indexedResponse, Control.constantEvaluation,
    Control.constantRoleResponse, Set.mem_univ]
  decide

end TruthCore.Results.Causality.ActualizationConstituency.ControlProofs
