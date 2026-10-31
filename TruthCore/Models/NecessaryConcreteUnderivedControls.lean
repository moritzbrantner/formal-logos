import TruthCore.Causality.NecessaryConcreteUnderived
import TruthCore.Models.NecessarilyUnderived

/-! Exact-profile omission controls for the concrete-underived composition.
Reuse the existing rotating and switching structures, declaring every candidate
concrete. This is a formal interpretation, not a metaphysical possibility claim.
-/
namespace TruthCore.Models.NecessaryConcreteUnderivedControls

open TruthCore.German.Kant.CosmologicalInference
open TruthCore.Causality.BruteFoundationBoundary
open TruthCore.Causality.NecessaryRootFork
open TruthCore.Causality.NecessarilyUnderived
open TruthCore.Causality.NecessaryConcreteUnderived
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)

/-- Transparent reuse of an ontology and its supplied support relation. All
candidate individuals in these two test structures are stipulated concrete. -/
def allConcrete (m : Ontic W B) (support : W → B → B → Prop) : Profile W B where
  ontic := m
  concrete := fun _ => True
  grounds := support

private theorem actualWF (m : Ontic W B) (s : W → B → B → Prop) (w : W)
    (h : WellFoundedPresentEsseSupport m s w) :
    ActualGroundingWF (allConcrete m s) w := by
  apply Subrelation.wf (r := InvImage (PresentEsseSupport m s w) Subtype.val)
    (fun {a b} hab => ⟨a.property.2, hab⟩)
  exact InvImage.wf Subtype.val h

private theorem unionWF (m : Ontic W B) (s : W → B → B → Prop) (w : W)
    (h : WellFoundedUnionNecessarySupport m s w) :
    ConcreteNecessaryUnionWF (allConcrete m s) w := by
  exact InvImage.wf Subtype.val h

private theorem originalUnionWF (m : Ontic W B) (s : W → B → B → Prop) (w : W)
    (h : ConcreteNecessaryUnionWF (allConcrete m s) w) :
    WellFoundedUnionNecessarySupport m s w := by
  exact InvImage.wf (fun b => (⟨b, trivial⟩ : {b // True})) h

private theorem noUnderived (m : Ontic W B) (s : W → B → B → Prop) (w : W)
    (h : ¬ NecessarilyUnderived m s w) :
    ¬ NecessaryConcreteUnderivedAt (allConcrete m s) w := by
  rintro ⟨b, _, he, hn, hu⟩
  exact h ⟨b, he, hn, fun v a ha => hu v a trivial ha⟩

/-- Same existing two-world rotating-root control, with all candidates concrete. -/
def rotating : Profile Bool Bool := allConcrete TruthCore.Models.NecessarilyUnderived.rotating TruthCore.Models.NecessarilyUnderived.rotatingSupport

/-- Same existing contingent-intermediary control, with all candidates concrete. -/
def switching : Profile Bool TruthCore.Models.NecessarilyUnderived.Role := allConcrete TruthCore.Models.NecessarilyUnderived.switching TruthCore.Models.NecessarilyUnderived.switchingSupport

/-- All other nonlogical premises of the composed route hold, and necessary
concrete population holds, but modal union foundation and the conclusion fail.
This is not a failure of the bare necessary-being conclusion. -/
def UnionOmission : Prop :=
  InhabitedConcreteAt rotating.ontic rotating.concrete false ∧
  ActualGroundingWF rotating false ∧
  EveryContingentGroundedAt rotating false ∧
  ActualReflexive rotating.ontic false ∧
  NoContingentConcreteSupport rotating false ∧
  NecessaryConcreteAt rotating false ∧
  ¬ ConcreteNecessaryUnionWF rotating false ∧
  ¬ NecessaryConcreteUnderivedAt rotating false

/-- All other nonlogical premises hold, including modal union foundation and
actual contingent dependence. Necessary concrete population holds, but a
contingent concrete supporter of necessary existence prevents the conclusion. -/
def ContingentSupportOmission : Prop :=
  InhabitedConcreteAt switching.ontic switching.concrete false ∧
  ActualGroundingWF switching false ∧
  EveryContingentGroundedAt switching false ∧
  ActualReflexive switching.ontic false ∧
  ConcreteNecessaryUnionWF switching false ∧
  NecessaryConcreteAt switching false ∧
  ¬ NoContingentConcreteSupport switching false ∧
  ¬ NecessaryConcreteUnderivedAt switching false ∧
  ∃ target, switching.concrete target ∧ ContingentAt switching.ontic false target

theorem unionOmission : UnionOmission := by
  refine ⟨⟨false, trivial, trivial⟩, actualWF _ _ _ TruthCore.Models.NecessarilyUnderived.rotatingActualWellFounded,
    ?_, TruthCore.Models.NecessarilyUnderived.rotatingReflexive, ?_, ?_, ?_, ?_⟩
  · intro b _ _ hCont
    obtain ⟨_, v, _, hv⟩ := hCont
    exact False.elim (hv trivial)
  · intro _ _ _ _ _ _ _ _
    trivial
  · exact ⟨false, trivial, trivial, fun _ _ => trivial⟩
  · intro h
    exact TruthCore.Models.NecessarilyUnderived.rotatingUnionNotWellFounded (originalUnionWF _ _ _ h)
  · exact noUnderived _ _ _ TruthCore.Models.NecessarilyUnderived.rotatingNoUnderived

theorem contingentSupportOmission : ContingentSupportOmission := by
  obtain ⟨initial, he, hn⟩ := TruthCore.Models.NecessarilyUnderived.switchingNecessary
  refine ⟨⟨initial, trivial, he⟩,
    actualWF _ _ _ TruthCore.Models.NecessarilyUnderived.switchingActualWellFounded,
    ?_, TruthCore.Models.NecessarilyUnderived.switchingReflexive,
    unionWF _ _ _ TruthCore.Models.NecessarilyUnderived.switchingUnionWellFounded,
    ⟨initial, trivial, he, hn⟩, ?_,
    noUnderived _ _ _ TruthCore.Models.NecessarilyUnderived.switchingNoUnderived, ?_⟩
  · intro target _ _ hCont
    cases target with
    | a =>
      obtain ⟨_, v, _, hv⟩ := hCont
      exact False.elim (hv (Or.inl rfl))
    | b =>
      obtain ⟨_, v, _, hv⟩ := hCont
      exact False.elim (hv (Or.inr (Or.inl rfl)))
    | c =>
      exact ⟨.b, trivial, Or.inr (Or.inl rfl),
        Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    | d =>
      have hAbsent : ¬ switching.ontic.ExistsAt false .d := by
        dsimp [switching, allConcrete, TruthCore.Models.NecessarilyUnderived.switching,
          TruthCore.Models.NecessarilyUnderived.switchingExists]
        decide
      exact False.elim (hAbsent hCont.1)
  · intro h
    apply TruthCore.Models.NecessarilyUnderived.switchingHasContingentGround
    intro v source target ha hn hEdge
    exact h v ⟨source, trivial⟩ ⟨target, trivial⟩ ha hn hEdge
  · refine ⟨.c, trivial, ?_, true, trivial, ?_⟩
    · dsimp [switching, allConcrete, TruthCore.Models.NecessarilyUnderived.switching,
        TruthCore.Models.NecessarilyUnderived.switchingExists]
      decide
    · dsimp [switching, allConcrete, TruthCore.Models.NecessarilyUnderived.switching,
        TruthCore.Models.NecessarilyUnderived.switchingExists]
      decide

/-! Projections bind the same joint witnesses to the finite-model registry. -/

theorem rotatingPopulation : InhabitedConcreteAt rotating.ontic rotating.concrete false :=
  unionOmission.1

theorem rotatingActualWF : ActualGroundingWF rotating false :=
  unionOmission.2.1

theorem rotatingDependence : EveryContingentGroundedAt rotating false :=
  unionOmission.2.2.1

theorem rotatingReflexive : ActualReflexive rotating.ontic false :=
  unionOmission.2.2.2.1

theorem rotatingNoContingentSupport : NoContingentConcreteSupport rotating false :=
  unionOmission.2.2.2.2.1

theorem rotatingNecessary : NecessaryConcreteAt rotating false :=
  unionOmission.2.2.2.2.2.1

theorem rotatingNotUnionWF : ¬ ConcreteNecessaryUnionWF rotating false :=
  unionOmission.2.2.2.2.2.2.1

theorem rotatingNoUnderived : ¬ NecessaryConcreteUnderivedAt rotating false :=
  unionOmission.2.2.2.2.2.2.2

theorem switchingPopulation : InhabitedConcreteAt switching.ontic switching.concrete false :=
  contingentSupportOmission.1

theorem switchingActualWF : ActualGroundingWF switching false :=
  contingentSupportOmission.2.1

theorem switchingDependence : EveryContingentGroundedAt switching false :=
  contingentSupportOmission.2.2.1

theorem switchingReflexive : ActualReflexive switching.ontic false :=
  contingentSupportOmission.2.2.2.1

theorem switchingUnionWF : ConcreteNecessaryUnionWF switching false :=
  contingentSupportOmission.2.2.2.2.1

theorem switchingNecessary : NecessaryConcreteAt switching false :=
  contingentSupportOmission.2.2.2.2.2.1

theorem switchingHasContingentSupport : ¬ NoContingentConcreteSupport switching false :=
  contingentSupportOmission.2.2.2.2.2.2.1

theorem switchingNoUnderived : ¬ NecessaryConcreteUnderivedAt switching false :=
  contingentSupportOmission.2.2.2.2.2.2.2.1

end TruthCore.Models.NecessaryConcreteUnderivedControls
