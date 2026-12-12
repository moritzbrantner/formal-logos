module

public import TruthCore.Results.Logic.CorrectionSubject.Solution

@[expose] public section
namespace TruthCore.Results.Logic.CorrectionSubject.Evidence
open TruthCore.Logic.CorrectionSubject
open TruthCore.Logic.CorrectionSubject.Evidence
open TruthCore.Alternatives.ChineseRoom

private theorem finiteTest {α : Type} (P Q : Program α) (d k : Nat) (hp : Bounds P d k)
    (hq : Bounds Q d k) (test : Matches P Q (d + 1 + k)) : SameProgram P Q := by
  have move (u v : List α) (hu : u.length ≤ d + 1) (hv : v.length ≤ d)
      (same : P.dfa.eval u = P.dfa.eval v) : Q.dfa.eval u = Q.dfa.eval v := by
    apply hq.2
    intro w hw
    have probe (a : List α) (ha : a.length ≤ d + 1) :
        w ∈ P.dfa.acceptsFrom (P.dfa.eval a) ↔ w ∈ Q.dfa.acceptsFrom (Q.dfa.eval a) := by
      rw [← Language.leftQuotient_accepts_apply, ← Language.leftQuotient_accepts_apply]
      exact test (a ++ w) (by rw [List.length_append]; omega)
    rw [← probe u hu, same, probe v (by omega)]
  have short (u : List α) : ∃ v, List.length v ≤ d ∧
      P.dfa.eval u = P.dfa.eval v ∧ Q.dfa.eval u = Q.dfa.eval v := by
    induction u using List.reverseRecOn with
    | nil => exact ⟨[], Nat.zero_le _, rfl, rfl⟩
    | append_singleton u a ih =>
      obtain ⟨v, hv, ep, eq⟩ := ih
      obtain ⟨w, hw, e⟩ := hp.1 (P.dfa.eval (v ++ [a]))
      refine ⟨w, hw, ?_, ?_⟩
      · rw [DFA.eval_append_singleton, ep, ← DFA.eval_append_singleton, e]
      · rw [DFA.eval_append_singleton, eq, ← DFA.eval_append_singleton]
        exact move _ _ (by simp [hv]) hw e.symm
  apply program (reduced hp) (reduced hq)
  unfold SameBehaviour
  ext u
  obtain ⟨v, hv, ep, eq⟩ := short u
  rw [DFA.mem_accepts, DFA.mem_accepts, ep, eq]
  exact test v (by omega)

private theorem canonical {α : Type} (L : Language α) :
    Reduced (⟨_, L.toDFA⟩ : Program α) := by
  have state (u : List α) : (L.toDFA.eval u).val = L.leftQuotient u := by
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u a ih => simp [ih, Language.leftQuotient_append]
  have reach : Function.Surjective L.toDFA.eval := by
    rintro ⟨_, u, rfl⟩
    exact ⟨u, Subtype.ext (state u)⟩
  refine ⟨reach, ?_⟩
  change Function.Injective L.toDFA.acceptsFrom
  intro s t e
  obtain ⟨u, rfl⟩ := reach s
  obtain ⟨v, rfl⟩ := reach t
  rw [← Language.leftQuotient_accepts_apply, ← Language.leftQuotient_accepts_apply,
    Language.accepts_toDFA] at e
  exact Subtype.ext (by rw [state, state, e])

theorem boundary : Boundary := by
  refine ⟨small, @finiteTest, ?_⟩
  intro n
  let L : Language (Option Bool) := {w | w ∈ procedure.dfa.accepts ∧ w.length ≤ n}
  let Q : Program (Option Bool) := ⟨_, L.toDFA⟩
  have eq : Q.dfa.accepts = L := Language.accepts_toDFA _
  have fin : (Set.range L.leftQuotient).Finite := by
    apply (((List.finite_length_le (Option Bool) n).image L.leftQuotient).insert 0).subset
    rintro _ ⟨u, rfl⟩
    by_cases h : u.length ≤ n
    · exact Or.inr ⟨u, h, rfl⟩
    · left
      ext w
      change ((u ++ w) ∈ procedure.dfa.accepts ∧ (u ++ w).length ≤ n) ↔ False
      simp only [List.length_append]
      exact iff_of_false (fun p => h (le_trans (Nat.le_add_right _ _) p.2)) id
  have diff : ¬ SameBehaviour procedure Q := by
    intro same
    let u : List (Option Bool) := List.replicate n none
    have input : u ++ [some false, none] ∈ procedure.dfa.accepts := by
      rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
      rfl
    rw [show procedure.dfa.accepts = L from Eq.trans same eq] at input
    have cap : (u ++ [some false, none]).length ≤ n := input.2
    simp [u] at cap
  refine ⟨Q, fin.to_subtype, canonical L, ?_, diff, fun h => diff (sameProgram_sameBehaviour h)⟩
  intro w hw
  rw [eq]
  exact (and_iff_left hw).symm

end TruthCore.Results.Logic.CorrectionSubject.Evidence
