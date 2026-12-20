module

public import TruthCore.Results.Logic.ActualAssent.Solution
public import TruthCore.Results.Explanation.RootAlternation.Coverage.Naming.Applications
import Mathlib.Tactic.FinCases

/-! Worked application to the two producer interpretations. The weights
and price are those of the older two-point control, for illustration only. -/

@[expose] public section
namespace TruthCore.Results.Logic.ActualAssent.Application

open MeasureTheory Set
open TruthCore.Case.Catholicism (GodExists)
open TruthCore.Causality.DirectRootSupply.Control (part)
open TruthCore.Causality.RetainedGround.Model (Role)
open TruthCore.Causality.RetainedGround.Model.Role
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Logic.ThresholdBelief (skew)
open TruthCore.Logic.ActualAssent
open TruthCore.Logic.InvestigatorAssent
open TruthCore.Results.Explanation.RootAlternation.Coverage.Naming.Application
open TruthCore.Results.Causality

abbrev actual (n : Bool → Role → Prop) :=
  actualInputs profile (fun _ => none) (fun _ => G) (fun _ => part) n

abbrev modal (n : Bool → Role → Prop) :=
  inputs profile (fun _ => none) (fun _ => G) (fun _ => part) n

abbrev question (n : Bool → Role → Prop) : Set Bool := {b | GodExists (n b)}

abbrev fixed (_ : Bool) := name
def restricted (b : Bool) (x : Role) := name x ∧ NecessaryAt (profile b).ontic none x

/-- All ten shared inputs hold in both interpretations with the original
extension. Only the last one needs to be retested after changing the name. -/
private theorem caseInputs (b : Bool) (n : Bool → Role → Prop) (hn : ∀ x, name x → n b x) :
    b ∈ ⋂ i, actual n i := by
  obtain ⟨x, hx, _⟩ := ActualAncestralSource.uniqueOfGroundingAncestry _ _ (both b).1
  obtain ⟨em, _, _, ⟨⟨e, _, grade, act, transfer, noPart, full⟩, genus, prior, _⟩, _⟩ :=
    DirectRootSupply.tests
  apply mem_iInter.mpr
  intro i
  fin_cases i
  · exact ⟨x, hx⟩
  · exact em
  · exact prior
  · exact genus
  · exact e
  · exact (both b).2.2.1
  · exact grade
  · exact act
  · exact transfer
  · exact noPart
  · exact fun y a c p r u => hn y (full y a c p r u)

/-- Directly restrict the extension on the original roster. No row is
discarded, and the producer assumptions remain those of producers b. -/
theorem rows :
    (⋂ i, actual fixed i) = univ ∧ question fixed = univ ∧
    (⋂ i, modal fixed i) = {false} ∧ requirement profile (fun _ => none) fixed = {false} ∧
    requirement profile (fun _ => none) restricted = univ ∧
    (⋂ i, actual restricted i) = {false} ∧ (⋂ i, modal restricted i) = {false} ∧
    question restricted = {false} ∧ true ∉ actual restricted 10 := by
  let := ThresholdBelief.skewSurvivor.1
  have cmp (n) := comparison Bool _ _ _ _ _ profile (fun _ => none) (fun _ => G)
    (fun _ => part) n skew
  have all : (⋂ i, actual fixed i) = univ :=
    eq_univ_of_forall (fun b => caseInputs b fixed (fun _ h => h))
  have first (n) : modal n 0 = {false} := by
    ext b
    exact (contrast b).2
  have required : requirement profile (fun _ => none) fixed = {false} := by
    ext b
    constructor
    · exact fun d => d source (both b).2.1 (some true) trivial
    · intro h x hx
      change x = source at hx
      subst x
      rintro (_ | _) _
      · exact trivial
      · exact h
  have good : false ∈ requirement profile (fun _ => none) fixed := by rw [required]; exact rfl
  have positive : false ∈ ⋂ i, actual restricted i :=
    caseInputs false restricted (fun x hx => ⟨hx, good x hx⟩)
  have no : true ∉ question restricted := by
    rintro ⟨x, hx, hn⟩
    change x = source at hx
    subst x
    exact Bool.noConfusion (show true = false from hn (some false) trivial)
  have complete : (⋂ i, actual restricted i) = {false} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr positive)
    rintro (_ | _) h
    · exact rfl
    · exact (no ((cmp restricted).2.1 h)).elim
  have last : true ∉ actual restricted 10 := by
    intro h
    apply no
    have e := mem_iInter.mp (caseInputs true fixed (fun _ h => h))
    exact TruthCore.Results.Explanation.RootAlternation.Coverage.Naming.godExists
      (profile true) none G part (restricted true)
      (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) (e 9) h
  refine ⟨all, eq_univ_of_forall (fun b => ⟨source, (both b).2.1⟩), ?_, required,
    eq_univ_of_forall (fun _ _ h => h.2), complete, ?_, ?_, last⟩
  · exact (cmp fixed).1.trans (congrArg₂ (· ∩ ·) all (first fixed) |>.trans (univ_inter _))
  · exact (cmp restricted).1.trans (congrArg₂ (· ∩ ·) complete (first restricted) |>.trans (inter_self _))
  · apply Subset.antisymm _ (singleton_subset_iff.mpr ((cmp restricted).2.1 positive))
    rintro (_ | _) h
    · exact rfl
    · exact (no h).elim

end TruthCore.Results.Logic.ActualAssent.Application
