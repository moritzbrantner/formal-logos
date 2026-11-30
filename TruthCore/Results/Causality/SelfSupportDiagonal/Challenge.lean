import TruthCore.Causality.NecessarySupportCoverage
import TruthCore.Causality.ReflexiveDependenceScope
import TruthCore.Causality.NecessarilyUnderived
import TruthCore.Results.Causality.ExistenceAccountIntegration.Solution

namespace TruthCore.Results.Causality.SelfSupportDiagonal

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.ExistenceAccountIntegration
open TruthCore.Causality.NecessaryConcreteUnderived
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Causality.NecessarySupportCoverage
  (NoNecessaryConcretaMutualSupport NoNecessaryConcreteSelfSupport)
open TruthCore.Causality.ReflexiveDependenceScope (ActualGroundingIrreflexive)
open TruthCore.Causality.NecessarilyUnderived
  (PresentEsseSupport WellFoundedPresentEsseSupport NecessaryPredecessorLifting
    NonRefutableNecessarilyUnderived UnionNecessarySupport
    WellFoundedUnionNecessarySupport ActualReflexive NoNovelNecessarySupport)
open TruthCore.German.Kant.CosmologicalInference
  (MostRealUnique NecessaryIsMostReal RealityProfile Ontic NecessaryAt NecessaryBeing)

/-- Strength order: the ban on mutual support among necessary concreta gives
its diagonal, the ban on self-support of one necessary concretum at a world
where it exists. The proof instantiates the strong ban at `a = b`, `v = u`. -/
theorem selfSupportBanOfMutualBan {W B : Type} (m : Profile W B) (w : W)
    (hNoMutual : NoNecessaryConcretaMutualSupport m w) :
    NoNecessaryConcreteSelfSupport m w := by
  sorry

/-- Strictness of that order on the existing two-world mutual-pair control:
no necessary concretum grounds itself there, yet the two necessary concreta
support each other across the two worlds. -/
theorem selfSupportBanStrictlyWeaker :
    NoNecessaryConcreteSelfSupport
        TruthCore.Causality.SpineRivalsRootEsse.Control.mutualPair false ∧
      ¬ NoNecessaryConcretaMutualSupport
        TruthCore.Causality.SpineRivalsRootEsse.Control.mutualPair false := by
  sorry

/-- With the rigid reality profile, a concrete supporter of the actual
necessary exemplar would coincide with it, and its supporting edge would be a
self-edge at a world where it exists. Only the ban on self-support is used. -/
theorem underivedOfNoSelfSupport {W B : Type} (m : Profile W B)
    (p : RealityProfile B) (w : W)
    (hActual : ActualConcreteProfile m p w)
    (hPopulation : NecessaryProfilePopulation m p w)
    (hUnique : MostRealUnique p)
    (hIdentify : NecessaryIsMostReal m.ontic p w)
    (hNoContingent : NoContingentConcreteSupport m w)
    (hNoSelf : NoNecessaryConcreteSelfSupport m w) :
    NecessaryConcreteUnderivedAt m w := by
  sorry

/-- Converse direction under the identification commitments only: if Kant
identification and numerical uniqueness hold and some necessary concretum is
underived at every admitted world, no two necessary concreta support each
other. Each member of a putative pair is most real, hence the underived
exemplar, so the pair's first edge would support that exemplar. J1 and the
population premises are not used. -/
theorem mutualBanOfUnderived {W B : Type} (m : Profile W B)
    (p : RealityProfile B) (w : W)
    (hUnique : MostRealUnique p)
    (hIdentify : NecessaryIsMostReal m.ontic p w)
    (hUnderived : NecessaryConcreteUnderivedAt m w) :
    NoNecessaryConcretaMutualSupport m w := by
  sorry

/-- Irreflexivity of the selected relation among existing concreta at every
world gives the ban on necessary self-support. This is the all-world
generalisation of `ActualGroundingIrreflexive`, here only a checked
implication, not a registered premise. -/
theorem selfSupportBanOfEveryWorldIrreflexive {W B : Type} (m : Profile W B) (w : W)
    (hIrreflexive : ∀ v, ActualGroundingIrreflexive m v) :
    NoNecessaryConcreteSelfSupport m w := by
  sorry

/-! ## Weaker well-foundedness inputs for two existing lifting results

`NonRefutationLift.checks` (via `not_not_underived_of_lifting`) and
`UnionFromActual.checks` (via `union_wellFounded_of_actual_wellFounded`)
assume that actual existential support is well-founded on every existing
individual. Both proofs follow only edges between individuals necessary at the
selected world. The theorems below check that well-foundedness of actual
support restricted to edges between individuals necessary at the selected
world suffices for each and is implied
by the original premise. They are not registered as strength siblings. -/

theorem necessaryRestrictedWFOfActualWF {World Being : Type} (m : Ontic World Being)
    (supportsEsse : World → Being → Being → Prop) (w₀ : World)
    (hWF : WellFoundedPresentEsseSupport m supportsEsse w₀) :
    WellFounded (fun source target => NecessaryAt m w₀ source ∧
      NecessaryAt m w₀ target ∧ PresentEsseSupport m supportsEsse w₀ source target) := by
  sorry

theorem notNotUnderivedOfNecessaryRestrictedWF {World Being : Type}
    (m : Ontic World Being) (supportsEsse : World → Being → Being → Prop)
    (w₀ : World) (hNecessary : NecessaryBeing m w₀)
    (hWF : WellFounded (fun source target => NecessaryAt m w₀ source ∧
      NecessaryAt m w₀ target ∧ PresentEsseSupport m supportsEsse w₀ source target))
    (hLift : NecessaryPredecessorLifting m supportsEsse w₀) :
    NonRefutableNecessarilyUnderived m supportsEsse w₀ := by
  sorry

theorem unionWFOfNecessaryRestrictedWF {World Being : Type} (m : Ontic World Being)
    (supportsEsse : World → Being → Being → Prop) (w₀ : World)
    (hReflexive : ActualReflexive m w₀)
    (hNoNovel : NoNovelNecessarySupport m supportsEsse w₀)
    (hWF : WellFounded (fun source target => NecessaryAt m w₀ source ∧
      NecessaryAt m w₀ target ∧ PresentEsseSupport m supportsEsse w₀ source target)) :
    WellFoundedUnionNecessarySupport m supportsEsse w₀ := by
  sorry

end TruthCore.Results.Causality.SelfSupportDiagonal
