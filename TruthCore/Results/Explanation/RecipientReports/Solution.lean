module

public import TruthCore.Explanation.RecipientReports
public import TruthCore.Results.Causality.AxiarchicGuidance.Solution
public import TruthCore.Results.Explanation.SignalGuidance.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.RecipientReports

open TruthCore.Explanation.RecipientReports
open TruthCore.Causality.GoodFavouring
open TruthCore.Results.Causality.AxiarchicFoundation
open TruthCore.Results.Causality.AxiarchicGuidance (guidanceOfTracking)
open Finset

/-- Report every episode in two finite sets, in an arbitrary order. -/
private noncomputable def add (a b : Finset Nat) : History :=
  a.toList.map Sum.inl ++ b.toList.map Sum.inr

private theorem after (w : History) (a b : Finset Nat) :
    collect.eval (w ++ add a b) =
      ((collect.eval w).1 ∪ a, (collect.eval w).2 ∪ b) := by
  have left (l : List Nat) (q : Record) :
      collect.evalFrom q (l.map Sum.inl) = (q.1 ∪ l.toFinset, q.2) := by
    induction l generalizing q with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, DFA.evalFrom_cons, ih, List.toFinset_cons]
      change (insert i q.1 ∪ l.toFinset, q.2) = _
      rw [insert_union, union_insert]
  have right (l : List Nat) (q : Record) :
      collect.evalFrom q (l.map Sum.inr) = (q.1, q.2 ∪ l.toFinset) := by
    induction l generalizing q with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, DFA.evalFrom_cons, ih, List.toFinset_cons]
      change (q.1, insert i q.2 ∪ l.toFinset) = _
      rw [insert_union, union_insert]
  unfold DFA.eval add
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, left, right, toList_toFinset, toList_toFinset]

private theorem agreement : Tracks recommend better := by
  intro w x y
  cases x <;> cases y <;> simp [recommend, outcomeFavour, preferOmission, better, weights] <;> omega

theorem assessment : Assessment := by
  have first : better initial false true := by unfold better; decide
  have initialChoice := (agreement _ _ _).mpr first
  let more : History := initial ++ [.inr 1]
  have second : better more true false := by unfold better; decide
  refine ⟨agreement, ?_, ?_, ?_, realizationAllowsSeveralFavourings _, ?_, ?_⟩
  · intro w b
    have h := SignalGuidance.comparison.2.2.1.1
      (TruthCore.Explanation.SignalGuidance.load (false, preferOmission w)) b
    change _ ↔ b = false.xor (preferOmission w) at h
    rw [Bool.false_xor] at h
    exact h
  · apply (guidanceOfTracking _ _ _ _ agreement _ _ _ _).mpr
    refine ⟨by decide, first, more, rfl, ⟨?_, ?_, by decide⟩, second⟩
    · rintro (_ | _) (_ | _) h <;> first | rfl | exact False.elim (h rfl)
    · rintro (_ | _) h <;> first | rfl | exact False.elim (h rfl)
  · have rev : ¬ better more false true := Nat.lt_asymm second
    exact ⟨initial, false, true, ⟨first, initialChoice, more, rfl, rev,
      fun h => rev ((agreement _ _ _).mp h)⟩, .inl id⟩
  · intro C item rel h
    exact favouredIndividuated _ (rel initial) item (h initial)
      (fun x hx => Nat.lt_irrefl _ ((agreement _ _ _).mp hx)) _ _ initialChoice
  intro w
  let s := (collect.eval w).1 ∪ (collect.eval w).2
  obtain ⟨i, hi⟩ := s.exists_notMem
  have ha : (collect.eval w).1 ∪ s = s := union_eq_right.mpr subset_union_left
  have hb : (collect.eval w).2 ∪ s = s := union_eq_right.mpr subset_union_right
  refine ⟨add s s, add s (insert i s), ?_, ?_⟩ <;>
    simp only [better, weights, after, union_insert, ha, hb, card_insert_of_notMem hi] <;> omega

/-- Fill every place but one. The final count tests whether the missing
episode had already been reported. -/
private theorem fill {a s : Finset Nat} {i : Nat} (ha : a ⊆ s) (hi : i ∈ s) :
    (a ∪ s.erase i).card + (if i ∈ a then 0 else 1) = s.card := by
  by_cases hin : i ∈ a
  · have full : a ∪ s.erase i = s := by
      exact Subset.antisymm (union_subset ha (erase_subset _ _)) (by
        intro j hj
        by_cases he : j = i
        · exact mem_union_left _ (he.symm ▸ hin)
        · exact mem_union_right _ (mem_erase.mpr ⟨he, hj⟩))
    simp [full, hin]
  · rw [union_eq_right.mpr (subset_erase.mpr ⟨ha, hin⟩)]
    simpa [hin] using card_erase_add_one hi

private theorem probes (w : History) (s : Finset Nat) (i j : Nat)
    (hi : i ∈ s) (hj : j ∉ s)
    (ha : (collect.eval w).1 ⊆ s) (hb : (collect.eval w).2 ⊆ s) :
    (add (s.erase i) s ∈ collect.accepts.leftQuotient w ↔ i ∉ (collect.eval w).1) ∧
    (add s (insert j (s.erase i)) ∈ collect.accepts.leftQuotient w ↔ i ∈ (collect.eval w).2) := by
  have fresh : j ∉ (collect.eval w).2 ∪ s.erase i :=
    fun h => hj ((union_subset hb (erase_subset _ _)) h)
  simp only [Language.mem_leftQuotient, DFA.mem_accepts, after, union_insert,
    union_eq_right.mpr ha, union_eq_right.mpr hb]
  change (((collect.eval w).1 ∪ s.erase i).card < s.card ↔ _) ∧
    (s.card < (insert j ((collect.eval w).2 ∪ s.erase i)).card ↔ _)
  rw [card_insert_of_notMem fresh]
  have left := fill ha hi
  have right := fill hb hi
  split_ifs at left right <;> grind

theorem retention : Retention := by
  have distinguish (w v : History)
      (h : collect.accepts.leftQuotient w = collect.accepts.leftQuotient v) :
      collect.eval w = collect.eval v := by
    have test (i : Nat) :
        (i ∈ (collect.eval w).1 ↔ i ∈ (collect.eval v).1) ∧
        (i ∈ (collect.eval w).2 ↔ i ∈ (collect.eval v).2) := by
      let s := insert i ((collect.eval w).1 ∪ (collect.eval w).2 ∪
        ((collect.eval v).1 ∪ (collect.eval v).2))
      obtain ⟨j, hj⟩ := s.exists_notMem
      have hw := probes w s i j (mem_insert_self _ _) hj
        (by unfold s; grind) (by unfold s; grind)
      have hv := probes v s i j (mem_insert_self _ _) hj
        (by unfold s; grind) (by unfold s; grind)
      rw [h] at hw
      exact ⟨not_iff_not.mp (hw.1.symm.trans hv.1), hw.2.symm.trans hv.2⟩
    exact Prod.ext (Finset.ext fun i => (test i).1) (Finset.ext fun i => (test i).2)
  refine ⟨fun w v => ⟨distinguish w v, ?_⟩, ?_⟩
  · intro h
    rw [Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply, h]
  intro P h
  change P.dfa.accepts = collect.accepts at h
  have recover (w v : History) (e : P.dfa.eval w = P.dfa.eval v) :
      collect.eval w = collect.eval v := by
    apply distinguish
    rw [← h, Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply, e]
  refine ⟨recover, ?_⟩
  intro i j e
  have same := congrArg Prod.snd (recover [.inr i] [.inr j] e)
  change ({i} : Finset Nat) = {j} at same
  simpa using same

open TruthCore.Alternatives.ChineseRoom (SameBehaviour)

private theorem interpreted (b h : Nat → Nat) (w : History) :
    (interpret b h).dfa.eval w =
      ((collect.eval w).1.image b, (collect.eval w).2.image h) := by
  change (collect.comap (Sum.map b h)).eval w = _
  rw [DFA.eval_comap]
  induction w using List.reverseRecOn with
  | nil => simp [collect]
  | append_singleton w r ih =>
    rw [List.map_append, List.map_singleton, DFA.eval_append_singleton,
      DFA.eval_append_singleton, ih]
    cases r <;> simp [collect]

private theorem counts (b h c k : Nat → Nat) :
    SameBehaviour (interpret b h) (interpret c k) ↔
      ∀ a s : Finset Nat, ((a.image b).card < (s.image h).card ↔
        (a.image c).card < (s.image k).card) := by
  have test (f g : Nat → Nat) (w : History) :
      w ∈ (interpret f g).dfa.accepts ↔
        ((collect.eval w).1.image f).card < ((collect.eval w).2.image g).card := by
    rw [DFA.mem_accepts, interpreted]
    rfl
  constructor
  · intro same a s
    have e := (test b h ([] ++ add a s)).symm.trans
      ((Set.ext_iff.mp same _).trans (test c k _))
    rw [after, DFA.eval_nil] at e
    simpa [collect] using e
  intro same
  apply Set.ext
  intro w
  exact (test b h w).trans ((same _ _).trans (test c k w).symm)

private theorem sameCount {f g : Nat → Nat} (agree : ∀ i j, f i = f j ↔ g i = g j)
    (s : Finset Nat) : (s.image f).card = (s.image g).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [image_insert, image_insert]
    have eq : f i ∈ s.image f ↔ g i ∈ s.image g := by simp only [mem_image, agree]
    by_cases h : f i ∈ s.image f
    · rwa [insert_eq_of_mem h, insert_eq_of_mem (eq.mp h)]
    rw [card_insert_of_notMem h, card_insert_of_notMem (mt eq.mpr h), ih]

private theorem pair (f : Nat → Nat) (i j : Nat) :
    (({i, j} : Finset Nat).image f).card = if f i = f j then 1 else 2 := by
  rw [image_insert, image_singleton]
  split
  · rename_i h
    simp [h]
  · exact card_pair_eq_two_iff.mpr ‹_›

theorem identityTest : IdentityTest := by
  have main (b h c k : Nat → Nat) :
      SameBehaviour (interpret b h) (interpret c k) ↔
        (∀ i j, h i = h j ↔ k i = k j) ∧
        ((∃ i j, h i ≠ h j) → ∀ i j, b i = b j ↔ c i = c j) := by
    rw [counts]
    constructor
    · intro same
      have harms (i j : Nat) : h i = h j ↔ k i = k j := by
        have probe := same {0} {i, j}
        rw [image_singleton, image_singleton, card_singleton, card_singleton, pair, pair] at probe
        split_ifs at probe <;> grind
      refine ⟨harms, ?_⟩
      rintro ⟨x, y, distinct⟩ i j
      have probe := same {i, j} {x, y}
      rw [← sameCount harms, pair b, pair c, pair h] at probe
      split_ifs at probe <;> grind
    rintro ⟨hh, hb⟩ a s
    rw [← sameCount hh]
    by_cases two : ∃ i j, h i ≠ h j
    · rw [sameCount (hb two)]
    have small : (s.image h).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      exact Classical.byContradiction fun e => two ⟨i, j, e⟩
    have zero : (a.image b).card = 0 ↔ (a.image c).card = 0 := by simp
    omega
  refine ⟨main, (main _ _ _ _).mpr ⟨fun _ _ => Iff.rfl, ?_⟩, ?_⟩
  · rintro ⟨i, j, h⟩
    exact (h rfl).elim
  · intro same
    have distinguish := ((main _ _ _ _).mp same).2 ⟨0, 1, by decide⟩ 0 1
    exact Nat.zero_ne_one (distinguish.mpr rfl)

end TruthCore.Results.Explanation.RecipientReports
