module

public import TruthCore.Explanation.LocalDescent
public import TruthCore.Results.Explanation.ExistenceAncestry.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.LocalDescent

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.LocalDescent
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Logic.RootDescent

theorem ofGlobal {W B F : Type} (A : Arena W B F) (w : W)
    (hSound : FactiveWellFoundedAt A w) : LocalDescentAt A w := by
  rintro ⟨z, hz⟩
  refine ⟨z, hz, acc_of_map A.exist (fun _ _ hp => hp)
    (hSound.2.transGen.apply (A.exist z)), ?_⟩
  intro y path
  have truth : ∀ f, Relation.TransGen (A.explains w) (A.exist y) f → A.holds w (A.exist y) := by
    intro f h
    induction h with
    | single hr => exact (hSound.1 w _ _ hr).1
    | tail _ _ ih => exact ih
  exact truth _ path

/-- Keep the path to z in the predicate being minimized. Only existence
facts on that path have the truth guarantee of the local hypothesis. -/
private theorem minimalConcrete {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hLocal : LocalDescentAt (arenaOn m holds exist explains) w)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w) :
    ∃ x, m.concrete x ∧ m.ontic.ExistsAt w x ∧ NecessaryAt m.ontic w x ∧
      ∀ y, m.concrete y → ¬ Relation.TransGen (explains w) (exist y) (exist x) := by
  let A := arenaOn m holds exist explains
  obtain ⟨z, hz, hacc, htruth⟩ := hLocal hSome
  obtain ⟨x, ⟨hxz, hkind⟩, hmin⟩ := acc_exists_minimal
    (P := fun x => (x = z ∨ Earlier A w x z) ∧ (m.concrete x ∨ Contingent A w (exist x)))
    (fun _ _ => Classical.em _) hacc ⟨Or.inl rfl, Or.inr hz⟩
  have hx : holds w (exist x) := hxz.elim (fun h => h.symm ▸ hz.1) (htruth x)
  have prior (y : B) (hy : Earlier A w y x) : Earlier A w y z := by
    rcases hxz with rfl | path
    · exact hy
    · exact Relation.TransGen.trans hy path
  have hnc : ¬ Contingent A w (exist x) := by
    intro hc
    obtain ⟨y, path, hy⟩ := hEarlier x hc
    exact hmin y path ⟨Or.inr (prior y path), hy⟩
  refine ⟨x, hkind.resolve_right hnc, (hCoh w x).1 hx, ?_,
    fun y hy path => hmin y path ⟨Or.inr (prior y path), Or.inl hy⟩⟩
  intro v hv
  by_contra hn
  exact hnc ⟨hx, v, hv, fun h => hn ((hCoh v x).1 h)⟩

theorem necessaryConcrete {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hLocal : LocalDescentAt (arenaOn m holds exist explains) w)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w) :
    NecessaryConcreteAt m w := by
  obtain ⟨x, hc, he, hn, _⟩ :=
    minimalConcrete m holds exist explains w hCoh hLocal hEarlier hSome
  exact ⟨x, hc, he, hn⟩

theorem actualRoot {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hLocal : LocalDescentAt (arenaOn m holds exist explains) w)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (hPath : NecessarySupportHasReasonPath m w exist explains) :
    NecessaryActualRootAt m w := by
  obtain ⟨x, hc, he, hn, hmin⟩ :=
    minimalConcrete m holds exist explains w hCoh hLocal hEarlier hSome
  refine ⟨x, ⟨⟨hc, he⟩, ?_⟩, hn⟩
  intro y hy
  obtain ⟨b, hb, path⟩ := hPath x ⟨hc, he⟩ hn ⟨y, hy⟩
  exact hmin b hb.1 path

open TruthCore.Explanation.LocalDescent.Example
open TruthCore.Explanation.ExistenceAncestry.Control (regress step chain links)
open TruthCore.Explanation.AbstractValueFoundation.Control (Fact)

private def level : Nat ⊕ Nat → Nat
  | .inl n => n + 1
  | .inr _ => 0

/-- Below the selected existence fact every reason has a lower level,
except within the chain of other facts at level zero. -/
private theorem pathLevel {r f : Nat ⊕ Nat} (h : Relation.TransGen (reasons false) r f)
    (hf : level f ≤ 3) : level r = 0 ∨ level r < level f := by
  have unit : ∀ a b, reasons false a b → level b ≤ 3 → level a = 0 ∨ level a < level b := by
    intro a b hab hb
    cases a <;> cases b <;> simp [level, reasons] at *
    omega
  induction h with
  | single h => exact unit _ _ h hf
  | tail h e ih =>
    have he := unit _ _ e hf
    have := ih (by omega)
    omega

private theorem restricted (x : Nat) (hx : x ≤ 2) : Acc (Earlier arena false) x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    refine Acc.intro x fun y hy => ?_
    have h := pathLevel (r := .inl y) (f := .inl x) hy (by simp [level]; omega)
    simp [level] at h
    exact ih y h (by omega)

private theorem fullFailure : ¬ Acc (reasons false) (.inl 2) := by
  intro h
  have h0 : Acc (reasons false) (.inr 0) := h.inv ⟨rfl, rfl, rfl⟩
  exact acc_not_of_inherited (P := fun f => ∃ n, f = Sum.inr n)
    (by rintro _ ⟨n, rfl⟩; exact ⟨.inr (n+1), ⟨rfl, rfl⟩, n+1, rfl⟩)
    h0 ⟨0, rfl⟩

private theorem otherFailure : ¬ Acc (Earlier arena false) 3 := by
  intro h
  exact acc_not_of_inherited (P := fun x => 3 ≤ x)
    (fun x hx => ⟨x+1, .single ⟨rfl, Or.inr ⟨hx, rfl⟩⟩, by omega⟩) h (by decide)

theorem checks : DescentControls := by
  refine ⟨?_, ?_, ?_⟩
  · have hc : Coherent arena := fun _ _ => Iff.rfl
    have hf : Factive arena := by
      intro w r f hr
      have hw : w = false := hr.1
      subst w
      constructor
      · cases r
        · exact Or.inl rfl
        · exact rfl
      · cases f
        · exact Or.inl rfl
        · exact rfl
    have ct (n : Nat) (hn : 2 ≤ n) : Contingent arena false (.inl n) :=
      ⟨Or.inl rfl, true, trivial, fun h =>
        Nat.not_lt_of_ge hn (h.resolve_left (by decide))⟩
    have ha : ContingentExistenceHasAncestor mixed holds .inl reasons false := by
      rintro x ⟨_, v, _, hv⟩
      have hx : 2 ≤ x := Nat.le_of_not_gt fun h => hv (Or.inr h)
      by_cases he : x = 2
      · subst x
        exact ⟨1, .single ⟨rfl, Or.inl ⟨by decide, rfl⟩⟩, Or.inl trivial⟩
      · exact ⟨x+1, .single ⟨rfl, Or.inr ⟨by omega, rfl⟩⟩, Or.inl trivial⟩
    have hp : NecessarySupportHasReasonPath mixed false .inl reasons := by
      rintro x _ _ ⟨y, hy⟩
      obtain ⟨_, rfl, rfl⟩ := hy.2.2
      exact ⟨0, hy, .single ⟨rfl, Or.inl ⟨by decide, rfl⟩⟩⟩
    have hl : LocalDescentAt arena false := fun _ =>
      ⟨2, ct 2 (by decide), restricted 2 (by decide), fun _ _ => Or.inl rfl⟩
    exact ⟨hc, hf, ct 2 (by decide), ha, hp, ⟨rfl, rfl, rfl⟩, restricted 2 (by decide),
      fullFailure, ct 3 (by decide), otherFailure, hl,
      fun h => fullFailure (h.2.apply _),
      actualRoot mixed holds .inl reasons false hc hl ha ⟨2, ct 2 (by decide)⟩ hp⟩
  · obtain ⟨hc, hf, hs, _, ha, _, hn⟩ := ExistenceAncestry.checks.2.2.2.2
    have hp : NecessarySupportHasReasonPath chain false id step := by
      rintro _ _ _ ⟨_, _, _, h⟩
      exact h.elim
    exact ⟨hc, hf, hs, ha, hp,
      fun hl => hn (necessaryConcrete chain causeOnly.holds id step false hc hl ha hs), hn⟩
  · have hc : Coherent unsound := fun _ _ => Iff.rfl
    have hs : Contingent unsound false (.ex false) :=
      ⟨rfl, true, trivial, fun h => Bool.noConfusion h⟩
    have ha : ContingentExistenceHasAncestor absent absentFacts Fact.ex (links false) false := by
      rintro x ⟨hx, _⟩
      have : false = x := hx
      subst x
      exact ⟨true, .single ⟨rfl, rfl, rfl⟩, Or.inl trivial⟩
    have hp : NecessarySupportHasReasonPath absent false .ex (links false) := by
      rintro _ _ _ ⟨_, _, _, h⟩
      exact h.elim
    have hn := AbstractValueFoundation.Control.bare_no_necessary (fun _ => True)
    exact ⟨hc, (ExistenceAncestry.checks.1 false).2.1.2, hs,
      fun h => Bool.noConfusion h, ha, hp,
      fun hl => hn (necessaryConcrete absent absentFacts Fact.ex (links false) false
        hc hl ha ⟨false, hs⟩), hn⟩

end TruthCore.Results.Explanation.LocalDescent
