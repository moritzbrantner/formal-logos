module

public import TruthCore.Logic.JointAssent
public import TruthCore.Results.Explanation.RootAlternation.Coverage.Naming.Solution

/-! Analyst comparison for #143. Each point fixes a complete interpretation
including its own accessibility relation. Attribution deferred. -/

@[expose] public section
namespace TruthCore.Logic.ActualAssent

open MeasureTheory Set
open TruthCore.Case.Catholicism (GodExists GodIsOne)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open EpistemicReasonDefinitionFork EpistemicAuthority InvestigatorAssent

/-- The inputs of 6f171628 differ from 4fa57ac9 at index zero alone. -/
def actualInputs {Ω W B V T R : Type} (m : Ω → Profile W B) (w : Ω → W)
    (G : Ω → GradesFrame V B T R) (part : Ω → B → B → Prop) (name : Ω → B → Prop) :
    Fin 11 → Set Ω :=
  Function.update (inputs m w G part name) 0 {s | ActualRootExistsAt (m s) (w s)}

/-- The rival requires de re existence throughout the accessible worlds
of every individual to whom the name applies. It allows an empty extension. -/
def requirement {Ω W B : Type} (m : Ω → Profile W B) (w : Ω → W)
    (name : Ω → B → Prop) : Set Ω :=
  {s | ∀ x, name s x → NecessaryAt (m s).ontic (w s) x}

/-- K is the original conjunction, J its actual-root counterpart.
Keep the question C, weights, consideration and price fixed. -/
def Comparison : Prop :=
  ∀ (Ω W B V T R : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (m : Ω → Profile W B) (w : Ω → W) (G : Ω → GradesFrame V B T R)
    (part : Ω → B → B → Prop) (name : Ω → B → Prop)
    (μ : Measure Ω) [IsProbabilityMeasure μ],
    let N := inputs m w G part name
    let A := actualInputs m w G part name
    let K := ⋂ i, N i
    let J := ⋂ i, A i
    let C := {s | GodExists (name s)}
    let D := requirement m w name
    let L := 1 - μ.real J
    let extra := μ.real (J \ K)
    K = J ∩ N 0 ∧ J ⊆ C ∧ J ∩ D = K ∩ D ∧
    ((∀ s ∈ K, GodIsOne (name s)) → J ∩ D = K) ∧
    1 - μ.real K = L + extra ∧ extra ≤ 1 - μ.real D ∧
    1 - μ.real C = L - μ.real (C \ J) ∧
    ∀ (k : ℝ) (f : Frame) (a : f.Agent) (r : f.Consideration)
      (aims : f.Preference → Prop) (code : Set Ω → f.Content) (here : Ω),
      0 < k → k ≤ 1/2 → Standard μ k f a r aims code here →
      OrdinaryDefinition f → GoalRelativeForce f aims →
      (Verdict μ k f a r code here A C ↔ L < k) ∧
      (Verdict μ k f a r code here N C ↔ L + extra < k) ∧
      (ForBelief f a r code C ↔ L - μ.real (C \ J) < k) ∧
      (μ.real D = 1 → (Verdict μ k f a r code here A C ↔ Verdict μ k f a r code here N C))

end TruthCore.Logic.ActualAssent
