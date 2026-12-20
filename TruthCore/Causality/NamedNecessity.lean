module

public import TruthCore.Causality.ActualAncestralSource
public import TruthCore.Causality.NecessaryClassicalGodRootControl
public import TruthCore.Causality.NecessarySenseFork
public import TruthCore.Modal.ModalOntologicalCase

/-! Analyst comparison of actual naming with the necessary existence of
the same concretum. Keep the four-role case signature and all actual edges.
At the other world keep only edges whose endpoints are present. -/

@[expose] public section
namespace TruthCore.Causality.NamedNecessity
open TruthCore.Case.Catholicism
open TruthCore.Causality.BruteFoundationBoundary (Profile EveryContingentGroundedAt)
open TruthCore.Causality.ActualAncestralSource (GodReachesActualConcreta)
open TruthCore.Causality.NecessaryClassicalGodRootControl (signature)
open TruthCore.Causality.RootPositiveIntellectWillControl (prior)
open TruthCore.Causality.NecessarySenseFork (RootFacts NecessaryRootBoxK)
open TruthCore.Modal.ModalOntologicalCase (NecessaryGodConcreteAt)

def scene (other : TransferRole → Prop) : Profile Bool TransferRole where
  ontic := { frame := ⟨fun _ _ => True⟩
             ExistsAt := fun v x => v = false ∨ other x
             Causes := fun v c x =>
               (v = false ∨ other c) ∧ (v = false ∨ other x) ∧ prior c x }
  concrete := fun _ => True
  grounds := fun v c x => (v = false ∨ other c) ∧ (v = false ∨ other x) ∧ prior c x

/-- All assignments of presence elsewhere. The attributes are those of
the old control, including its world-independent eternity predicate. -/
def Variation : Prop :=
  ∀ other : TransferRole → Prop,
    let m := scene other
    RootFacts signature m false TransferRole.source ∧
    GodReachesActualConcreta m false signature.IsGod ∧
    GodExists signature.IsGod ∧
    (EveryContingentGroundedAt m false ↔ other .source) ∧
    (NecessaryGodConcreteAt signature m false ↔ other .source) ∧
    (∀ cn, NecessaryRootBoxK signature m false cn ↔ other .source)

end TruthCore.Causality.NamedNecessity
