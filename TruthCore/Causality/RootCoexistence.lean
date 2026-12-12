module

public import TruthCore.Causality.RetainedGround
public import TruthCore.Causality.RootPositiveIntellectWill

/-! Analyst conditions on the existing concrete grounding profile. The
candidates are rigid. A world in which two candidates coexist need not
carry over either candidate's grounding relations by definition. -/
@[expose] public section
namespace TruthCore.Causality.RootCoexistence
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
variable {W B : Type}

/-- Local uniqueness and existence. The witness can vary. -/
def Local (m : Profile W B) (w : W) : Prop :=
  ∀ v, m.ontic.frame.access w v → UniqueActualRootAt m v

/-- Root status passes from here or any successor to any successor
where that individual exists. No existence is thereby required. -/
def Stable (m : Profile W B) (w : W) : Prop :=
  ∀ u, u = w ∨ m.ontic.frame.access w u → ∀ x, ActualRoot m u x →
    ∀ v, m.ontic.frame.access w v → m.ontic.ExistsAt v x → ActualRoot m v x

/-- Each pair consisting of a root here and a root at a successor can
coexist at some successor. The meeting world may depend on the pair. -/
def Together (m : Profile W B) (w : W) : Prop :=
  ∀ x, ActualRoot m w x → ∀ u, m.ontic.frame.access w u → ∀ y, ActualRoot m u y →
    ∃ v, m.ontic.frame.access w v ∧ m.ontic.ExistsAt v x ∧ m.ontic.ExistsAt v y

/-- Given local uniqueness, the pair of bridges is exactly what is
required for the unique root to retain its role throughout. -/
def Comparison : Prop :=
  ∀ (W B : Type) (m : Profile W B) (w : W), UniqueActualRootAt m w → Local m w →
    ((Stable m w ∧ Together m w ↔
      ∃ x, ActualRoot m w x ∧ ∀ v, m.ontic.frame.access w v → ActualRoot m v x) ∧
     (Stable m w → (Together m w ↔ NecessaryActualRootAt m w)))

namespace Model
open TruthCore.Causality.RetainedGround.Model (table swap pair chain)
open TruthCore.Causality.ActualCommonRoot (ActualCommonRootAt)

/-- At the base there is no individual. The only accessible world
contains an ungrounded individual. -/
def emptyHere : Profile Bool Unit :=
  let m := table (fun v _ => v = true) (fun _ _ => False)
  {m with ontic := {m.ontic with frame := ⟨fun _ v => v = true⟩}}

/-- The first individual is present throughout. The second is present
at true only, and supplies the first there. -/
def demotion : Profile Bool Bool :=
  table (fun v x => v = true ∨ x = false) (fun y x => y = true ∧ x = false)

def Tests : Prop :=
  (Local swap false ∧ Stable swap false ∧ UniqueActualRootAt swap false ∧
    ¬ Together swap false ∧ ¬ NecessaryActualRootAt swap false) ∧
  (Local demotion true ∧ Together demotion true ∧ UniqueActualRootAt demotion true ∧
    ¬ Stable demotion true ∧ ¬ NecessaryActualRootAt demotion true) ∧
  (ActualRootExistsAt (pair false) none ∧ Stable (pair false) none ∧
    Together (pair false) none ∧ ¬ Local (pair false) none ∧
    ¬ NecessaryActualRootAt (pair false) none) ∧
  (Local emptyHere false ∧ Stable emptyHere false ∧ Together emptyHere false ∧
    ¬ ActualRootExistsAt emptyHere false ∧ ¬ NecessaryActualRootAt emptyHere false) ∧
  (ActualCommonRootAt chain false ∧ Stable chain false ∧ Together chain false ∧
    ¬ ActualRootExistsAt chain true ∧ ¬ NecessaryActualRootAt chain false) ∧
  (Local demotion false ∧ UniqueActualRootAt demotion false ∧ Together demotion false ∧
    NecessaryActualRootAt demotion false ∧ ¬ Stable demotion false)

end Model
end TruthCore.Causality.RootCoexistence
