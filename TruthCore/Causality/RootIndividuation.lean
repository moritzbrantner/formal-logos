module

public import TruthCore.Causality.RootCoexistence
public import TruthCore.Causality.RootPurity
public import TruthCore.Modal.CounterpartNecessity

/-! Comparing the natures of roots without requiring joint presence.
Analyst formulations. The functions for nature, individuation and
constitutive content use one dictionary on the whole candidate domain.
They make no assertions of presence, activity or causal efficacy. -/
@[expose] public section
namespace TruthCore.Causality.RootIndividuation
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.RootCoexistence (Stable Local)
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Causality.RootPurity (ActualRootsWithoutLimitingPrinciple)
open TruthCore.Causality.RootMultiplication (SameActProfile UnlimitedBeingsShareNature HasLimitingPrinciple)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Modal.CounterpartNecessity (Relation)

variable {W B P D : Type}

/-- The basis of individuality coincides with nature for roots here and
at the accessible worlds. No claim that these individuals count as God. -/
def Basis (m : Profile W B) (w : W) (basis nature : B → P) : Prop :=
  ∀ u, u = w ∨ m.ontic.frame.access w u →
    GodSuppositumIsNatureReading (ActualRoot m u) basis nature

/-- Compare an actual root with a root of a successor. SameActProfile
is used only for pointwise equivalence of the proposed content. -/
def Corresponds (m : Profile W B) (w : W) (nature : B → P)
    (content : P → D → Prop) : Relation W B :=
  fun u x v y => u = w ∧ ActualRoot m w x ∧ m.ontic.frame.access w v ∧
    ActualRoot m v y ∧ SameActProfile content (nature x) (nature y)

/-- One counterpart per successor suffices for each root here.
No ban on further, dissimilar roots. -/
def Matches (m : Profile W B) (w : W) (nature : B → P) (content : P → D → Prop) : Prop :=
  ∀ x, ActualRoot m w x → ∀ v, m.ontic.frame.access w v →
    ∃ y, ActualRoot m v y ∧ SameActProfile content (nature x) (nature y)

/-- Restrict constitutive completeness to the pairs under comparison.
The restriction need not distinguish arbitrary principle values. -/
def Separates (m : Profile W B) (w : W) (nature : B → P) (content : P → D → Prop) : Prop :=
  ∀ x v y, Corresponds m w nature content w x v y → nature x = nature y

/-- Apply the familiar no-limitation condition to one root at each successor.
The represented properties remain fixed across the comparisons. -/
def ThereUnlimited (m : Profile W B) (w : W) (Composite : B → Prop) (Prior : B → B → Prop)
    (nature esse : B → P) : Prop :=
  ∀ v, m.ontic.frame.access w v →
    ∃ y, ActualRoot m v y ∧ ¬ HasLimitingPrinciple Composite Prior nature esse y

/-- Given uniqueness here and stability, the cost of the content proposal
is exact. If uniqueness holds there too, even a necessary root suffices
for separation of the compared pairs, whatever the content assignment. -/
def Cost : Prop :=
  ∀ (W B P D : Type) (m : Profile W B) (w : W) (basis nature : B → P)
    (content : P → D → Prop), UniqueActualRootAt m w → Stable m w →
    IndividuatingBasisIsIncommunicableReading basis → Basis m w basis nature →
    ((Separates m w nature content →
      (Matches m w nature content ↔ NecessaryActualRootAt m w)) ∧
     (Local m w → Matches m w nature content →
      (Separates m w nature content ↔ NecessaryActualRootAt m w)))

namespace Model
open TruthCore.Causality.RetainedGround.Model (swap)
open TruthCore.Causality.PureActRoot.Control (sameHas thisHas actOnly oneRoot)
open TruthCore.Causality.PureActRoot
  (ActualRootDeterminationsArePure ActualRootHasEveryPureDetermination)
open TruthCore.Causality.ConstitutiveNatureUniqueness (ConstitutiveContentComplete)

def Tests : Prop :=
  (UniqueActualRootAt swap false ∧ Local swap false ∧ Stable swap false ∧
    ¬ NecessaryActualRootAt swap false ∧
    (∀ v, ActualRootsWithoutLimitingPrinciple swap v (fun _ => False)
      (fun _ _ => False) id id) ∧
    ¬ UnlimitedBeingsShareNature (fun _ : Bool => False) (fun _ _ => False) id id ∧
    IndividuatingBasisIsIncommunicableReading (id : Bool → Bool) ∧
    Basis swap false id id ∧
    Matches swap false id sameHas ∧ ¬ Separates swap false id sameHas ∧
    ConstitutiveContentComplete thisHas ∧ Separates swap false id thisHas ∧
    ¬ Matches swap false id thisHas ∧
    (∀ v, ActualRootHasEveryPureDetermination swap v thisHas actOnly ∧
      ¬ ActualRootDeterminationsArePure swap v thisHas actOnly) ∧
    (∀ v, ActualRootDeterminationsArePure swap v thisHas (fun _ => True) ∧
      ¬ ActualRootHasEveryPureDetermination swap v thisHas (fun _ => True)) ∧
    (let c : Bool → Bool := fun _ => false
     Matches swap false c thisHas ∧ Separates swap false c thisHas ∧
     Basis swap false c c ∧ ¬ IndividuatingBasisIsIncommunicableReading c ∧
     ¬ Basis swap false id c)) ∧
  (UniqueActualRootAt oneRoot () ∧ Basis oneRoot () id id ∧
    Matches oneRoot () id sameHas ∧ Separates oneRoot () id sameHas ∧
    ¬ ConstitutiveContentComplete sameHas ∧ NecessaryActualRootAt oneRoot ())
end Model
end TruthCore.Causality.RootIndividuation
