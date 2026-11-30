module

public import TruthCore.Causality.NecessarySupportCoverage
public import TruthCore.Causality.ReflexiveDependenceScope
public import TruthCore.Causality.NecessarilyUnderived
public import TruthCore.Results.Causality.ExistenceAccountIntegration.Solution

@[expose] public section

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
  rintro ⟨a, v, haConcrete, haNecessary, haPresent, haGrounds⟩
  exact hNoMutual ⟨a, a, v, v, haConcrete, haConcrete, haNecessary, haNecessary,
    haPresent, haGrounds, haPresent, haGrounds⟩

/-- Strictness of that order on the existing two-world mutual-pair control:
no necessary concretum grounds itself there, yet the two necessary concreta
support each other across the two worlds. -/
theorem selfSupportBanStrictlyWeaker :
    NoNecessaryConcreteSelfSupport
        TruthCore.Causality.SpineRivalsRootEsse.Control.mutualPair false ∧
      ¬ NoNecessaryConcretaMutualSupport
        TruthCore.Causality.SpineRivalsRootEsse.Control.mutualPair false := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, v, -, -, -, hGrounds⟩
    rcases hGrounds with ⟨-, ha, hb⟩ | ⟨-, ha, hb⟩
    · exact Bool.noConfusion (ha.symm.trans hb)
    · exact Bool.noConfusion (ha.symm.trans hb)
  · intro hNoMutual
    exact hNoMutual ⟨false, true, false, true, trivial, trivial,
      fun _ _ => trivial, fun _ _ => trivial, trivial, Or.inl ⟨rfl, rfl, rfl⟩,
      trivial, Or.inr ⟨rfl, rfl, rfl⟩⟩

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
  obtain ⟨n, hnConcrete, hnActual, hnNecessary⟩ :=
    TruthCore.Results.Causality.ExistenceAccountIntegration.necessaryConcrete
      m p w hActual hPopulation hUnique
  refine ⟨n, hnConcrete, hnActual, hnNecessary, ?_⟩
  intro v a haConcrete haPresent haGrounds
  have haNecessary :=
    hNoContingent v ⟨a, haConcrete⟩ ⟨n, hnConcrete⟩ haPresent hnNecessary haGrounds
  have haEq : a = n := hUnique a n (hIdentify a haNecessary) (hIdentify n hnNecessary)
  subst a
  exact hNoSelf ⟨n, v, hnConcrete, hnNecessary, haPresent, haGrounds⟩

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
  obtain ⟨n, -, -, hnNecessary, hnFree⟩ := hUnderived
  rintro ⟨a, b, v, _u, haConcrete, _, haNecessary, hbNecessary, haPresent, hab, _, _⟩
  have haEq : a = n := hUnique a n (hIdentify a haNecessary) (hIdentify n hnNecessary)
  have hbEq : b = n := hUnique b n (hIdentify b hbNecessary) (hIdentify n hnNecessary)
  rw [haEq, hbEq] at hab
  rw [haEq] at haConcrete haPresent
  exact hnFree v n haConcrete haPresent hab

/-- Irreflexivity of the selected relation among existing concreta at every
world gives the ban on necessary self-support. This is the all-world
generalisation of `ActualGroundingIrreflexive`, here only a checked
implication, not a registered premise. -/
theorem selfSupportBanOfEveryWorldIrreflexive {W B : Type} (m : Profile W B) (w : W)
    (hIrreflexive : ∀ v, ActualGroundingIrreflexive m v) :
    NoNecessaryConcreteSelfSupport m w := by
  rintro ⟨a, v, haConcrete, -, haPresent, haGrounds⟩
  exact hIrreflexive v a ⟨haConcrete, haPresent⟩ haGrounds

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
      NecessaryAt m w₀ target ∧ PresentEsseSupport m supportsEsse w₀ source target) :=
  Subrelation.wf (fun {_ _} h => h.2.2) hWF

theorem notNotUnderivedOfNecessaryRestrictedWF {World Being : Type}
    (m : Ontic World Being) (supportsEsse : World → Being → Being → Prop)
    (w₀ : World) (hNecessary : NecessaryBeing m w₀)
    (hWF : WellFounded (fun source target => NecessaryAt m w₀ source ∧
      NecessaryAt m w₀ target ∧ PresentEsseSupport m supportsEsse w₀ source target))
    (hLift : NecessaryPredecessorLifting m supportsEsse w₀) :
    NonRefutableNecessarilyUnderived m supportsEsse w₀ := by
  intro hNone
  obtain ⟨initial, hInitialExists, hInitialNecessary⟩ := hNecessary
  have noActualNecessary : ∀ target,
      NecessaryAt m w₀ target → m.ExistsAt w₀ target → False := by
    intro target
    induction hWF.apply target with
    | intro target _ ih =>
        intro hNec hPresent
        apply hNone
        refine ⟨target, hPresent, hNec, ?_⟩
        intro w source hSource hEdge
        obtain ⟨hSourceNecessary, hActualEdge⟩ :=
          hLift w source target hNec hSource hEdge
        exact ih source ⟨hSourceNecessary, hNec, hActualEdge⟩ hSourceNecessary
          hActualEdge.1
  exact noActualNecessary initial hInitialNecessary hInitialExists

theorem unionWFOfNecessaryRestrictedWF {World Being : Type} (m : Ontic World Being)
    (supportsEsse : World → Being → Being → Prop) (w₀ : World)
    (hReflexive : ActualReflexive m w₀)
    (hNoNovel : NoNovelNecessarySupport m supportsEsse w₀)
    (hWF : WellFounded (fun source target => NecessaryAt m w₀ source ∧
      NecessaryAt m w₀ target ∧ PresentEsseSupport m supportsEsse w₀ source target)) :
    WellFoundedUnionNecessarySupport m supportsEsse w₀ := by
  have hSub : ∀ source target,
      UnionNecessarySupport m supportsEsse w₀ source target →
      (NecessaryAt m w₀ source ∧ NecessaryAt m w₀ target ∧
        PresentEsseSupport m supportsEsse w₀ source target) := by
    intro source target ⟨hSourceNec, hTargetNec, w, hPresent, hEdge⟩
    exact ⟨hSourceNec, hTargetNec, hSourceNec w₀ hReflexive,
      hNoNovel w source target hSourceNec hTargetNec hPresent hEdge⟩
  exact Subrelation.wf (fun {_ _} h => hSub _ _ h) hWF

end TruthCore.Results.Causality.SelfSupportDiagonal
