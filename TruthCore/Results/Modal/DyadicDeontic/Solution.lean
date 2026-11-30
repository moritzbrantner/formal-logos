module
public import TruthCore.Modal.DyadicDeontic
@[expose] public section
namespace TruthCore.Results.Modal.DyadicDeontic
open TruthCore.Modal TruthCore.Modal.CounterfactualSelection
open TruthCore.Modal.DeonticFutureBoundary TruthCore.Modal.DyadicDeontic

variable {W : Type}

theorem reduction_iff (i : Frame W) (w : W) (C A : Set W) :
    COught (reduction i) w C A ↔ Ought i w (fun v => v ∈ C → v ∈ A) :=
  ⟨fun h _ hv hC => h ⟨hv, hC⟩, fun h _ hv => h _ hv.1 hv.2⟩

theorem reduction_trivial (i : Frame W) (w : W) (A : Set W) :
    COught (reduction i) w Set.univ A ↔ Ought i w (· ∈ A) :=
  ⟨fun h _ hv => h ⟨hv, trivial⟩, fun h _ hv => h _ hv.1⟩

theorem reduction_strengthen (i : Frame W) (w : W) (C A : Set W)
    (h : COught (reduction i) w C A) (D : Set W) : COught (reduction i) w (C ∩ D) A :=
  fun _ hv => h ⟨hv.1, hv.2.1⟩

theorem reduction_ctd (i : Frame W) (w : W) (A B : Set W)
    (h : COught (reduction i) w Set.univ A) : COught (reduction i) w Aᶜ B :=
  fun _ hv => absurd (h ⟨hv.1, trivial⟩) hv.2

theorem vacuous (I : Ideality W) (w : W) (C : Set W) (hS : ¬ HasSelection I.select w C)
    (A : Set W) : COught I w C A ∧ ¬ CPerm I w C A ∧ ¬ COughtDefined I w C A :=
  ⟨fun v hv => (hS ⟨v, hv⟩).elim, fun hp => hp (fun v hv => (hS ⟨v, hv⟩).elim),
    fun h => hS h.1⟩

theorem perm_iff (I : Ideality W) (w : W) (C A : Set W) :
    CPerm I w C A ↔ ∃ v ∈ I.select w C, v ∈ A := by
  constructor
  · intro hp
    apply Classical.byContradiction
    intro hn
    exact hp (fun v hv hA => hn ⟨v, hv, hA⟩)
  · rintro ⟨v, hv, hA⟩ hO
    exact hO hv hA

theorem oic_iff (I : Ideality W) (avail : Frame W) (w : W) (C : Set W) :
    (∀ A : Set W, COught I w C A → Can avail w (· ∈ A)) ↔
      ∃ v ∈ I.select w C, avail.access w v := by
  constructor
  · intro h
    obtain ⟨v, hav, hsel⟩ := h (I.select w C) (fun _ hv => hv)
    exact ⟨v, hsel, hav⟩
  · rintro ⟨v, hsel, hav⟩ A hA
    exact (compatibility (contextFrame I C) avail w).mpr ⟨v, hsel, hav⟩ (· ∈ A)
      (fun u hu => hA hu)

theorem ordering_eq_least {R : Type} [Preorder R] (rank : W → R) (w : W) (C : Set W) :
    (ordering rank).select w C = leastSelection (fun _ => rank) w C := by
  ext v
  constructor
  · rintro ⟨hv, hle⟩
    exact ⟨hv, ⟨v, hv, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hle u hu⟩
  · rintro ⟨hv, -, hlb⟩
    exact ⟨hv, fun u hu => hlb ⟨u, hu, rfl⟩⟩

theorem ordering_success {R : Type} [Preorder R] (rank : W → R) :
    Successful (ordering rank) := fun _ _ _ hv => hv.1

theorem ordering_coherent {R : Type} [Preorder R] (rank : W → R) :
    ChoiceCoherent (ordering rank) := by
  rintro w C D ⟨d, hdsel, hdD⟩ v ⟨⟨hvC, _⟩, hle⟩
  exact ⟨hvC, fun u hu => le_trans (hle d ⟨hdsel.1, hdD⟩) (hdsel.2 u hu)⟩

theorem coherent_sp (I : Ideality W) (w : W) (C D A : Set W) (hc : ChoiceCoherent I)
    (hA : COught I w C A) (hD : CPerm I w C D) : COught I w (C ∩ D) A := by
  obtain ⟨d, hd, hdD⟩ := (perm_iff I w C D).mp hD
  exact fun _ hv => hA (hc w C D ⟨d, hd, hdD⟩ hv)

theorem nat_nonempty (rank : W → ℕ) : NonemptySel (ordering rank) := by
  classical
  rintro w C ⟨c, hc⟩
  have h : ∃ n, ∃ v ∈ C, rank v = n := ⟨rank c, c, hc, rfl⟩
  obtain ⟨v, hv, hrv⟩ := Nat.find_spec h
  refine ⟨v, hv, fun u hu => ?_⟩
  rw [hrv]
  exact Nat.find_min' h ⟨u, hu, rfl⟩

theorem exceptionless_ought (I : Ideality W) (w : W) (C A : Set W) (hC : C.Nonempty)
    (h : Exceptionless I w C A) : COught I w C A := by
  obtain ⟨c, hc⟩ := hC
  have := h Set.univ ⟨c, hc, trivial⟩
  rwa [Set.inter_univ] at this

theorem coreLaws : TruthCore.Modal.DyadicDeontic.CoreLaws :=
  ⟨fun _ => reduction_trivial, fun _ => reduction_iff,
    fun _ i w C A h D _ => reduction_strengthen i w C A h D, fun _ => reduction_ctd,
    fun _ _ _ _ _ _ => CounterfactualSelection.conjunction,
    fun _ _ _ _ _ _ h hAB => weaken_consequent h hAB,
    fun _ _ _ _ _ hS h => excludes_opposite hS h,
    fun _ => vacuous, fun _ => perm_iff, fun _ => oic_iff,
    fun _ _ _ => ordering_eq_least,
    fun _ _ _ rank => ⟨ordering_success rank, ordering_coherent rank⟩,
    fun _ I w C D A hc => coherent_sp I w C D A hc,
    fun _ => nat_nonempty, fun _ => exceptionless_ought⟩

/-- Unfold the finite models and decide by evaluation. -/
macro "fin_eval" : tactic => `(tactic| (
  simp only [FreeChoice, CPerm, COught, Would, ActualDuty, AllThings, ProTanto, ordering, bestIn,
    go, tell, returned, compensated, contrary, benefit, asserts, chis, exceptionStd, altStd,
    chisNorms, retNorms, Bool.false_eq_true, ↓reduceIte,
    Set.subset_def, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_univ, Set.mem_union,
    Set.mem_inter_iff, Set.mem_empty_iff_false, true_and, forall_const]
  decide))

open Classical in
theorem incoherent_mem (C : Set CW) (v : CW) :
    v ∈ incoherent.select chisActual C ↔ v ∈ C ∧
      (if (true, false) ∈ C ∧ (true, true) ∈ C ∧ (false, false) ∉ C ∧ (false, true) ∉ C
        then v = (true, false) else ∀ u ∈ C, chisRank v ≤ chisRank u) := Iff.rfl

theorem incoherent_univ (v : CW) :
    v ∈ incoherent.select chisActual Set.univ ↔ v = (true, true) := by
  rw [incoherent_mem]
  simp only [Set.mem_univ, not_true_eq_false, and_false, ite_false, true_and,
    forall_const]
  constructor
  · intro h
    have := h (true, true)
    revert this
    rcases v with ⟨_ | _, _ | _⟩ <;> decide
  · rintro rfl u
    rcases u with ⟨_ | _, _ | _⟩ <;> decide

theorem incoherent_go (v : CW) :
    v ∈ incoherent.select chisActual (Set.univ ∩ go) ↔ v = (true, false) := by
  rw [incoherent_mem]
  have hc : (true, false) ∈ Set.univ ∩ go ∧ (true, true) ∈ Set.univ ∩ go ∧
      (false, false) ∉ Set.univ ∩ go ∧ (false, true) ∉ Set.univ ∩ go := by fin_eval
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨hc.1, rfl⟩

theorem incoherent_nonempty : NonemptySel incoherent := by
  intro w C hC
  by_cases hc : (true, false) ∈ C ∧ (true, true) ∈ C ∧ (false, false) ∉ C ∧ (false, true) ∉ C
  · exact ⟨(true, false), hc.1, by rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]⟩
  · obtain ⟨v, hv, hle⟩ := nat_nonempty chisRank w C hC
    exact ⟨v, hv, by rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact hle⟩

theorem controls : TruthCore.Modal.DyadicDeontic.Controls := by
  refine ⟨⟨fun _ _ _ hv => hv.1, incoherent_nonempty, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h
    have hsel := h chisActual Set.univ go
      ⟨(true, true), (incoherent_univ _).mpr rfl, rfl⟩ ((incoherent_go _).mpr rfl)
    exact absurd ((incoherent_univ _).mp hsel) (by decide)
  · intro v hv
    rw [(incoherent_univ v).mp hv]
    rfl
  · exact (perm_iff _ _ _ _).mpr ⟨(true, true), (incoherent_univ _).mpr rfl, rfl⟩
  · intro h
    exact absurd (h ((incoherent_go _).mpr rfl)) (by simp [tell])
  all_goals try fin_eval
  · intro W i w g t hS ⟨hg, hgt, hctd, hng⟩
    obtain ⟨v, hv⟩ := hS w
    exact hctd hng v hv (hgt v hv (hg v hv))
  · rintro ⟨v, -, hle⟩
    have := hle (v - 1) trivial
    dsimp only at this
    omega
  · exact (vacuous _ _ _ (by
      rintro ⟨v, -, hle⟩
      have := hle (v - 1) trivial
      dsimp only at this
      omega) ∅).1
  · exact ⟨true, by fin_eval⟩
  · exact ⟨false, by fin_eval⟩
  · exact fun h => h.1

theorem retained_split {W ι : Type} (N : NormProfile W ι) (actual : W) (ret comp : Set W)
    (hA : RetainedApplicability N actual ret comp) :
    AllThings N actual Set.univ ret ∧ ¬ Can N.feasible actual (· ∈ ret) ∧
      ActualDuty N actual comp ∧ Can N.feasible actual (· ∈ comp) ∧
      ¬ ActualDuty N actual ret := by
  obtain ⟨v, hsel, hf⟩ := hA.repairFeasible
  refine ⟨hA.primary, ?_, ?_, ⟨v, hf, hA.repair hsel⟩, ?_⟩
  · rintro ⟨u, hu, hr⟩
    exact hA.lost u hu hr
  · unfold ActualDuty
    rw [hA.settled]
    exact hA.repair
  · intro h
    unfold ActualDuty at h
    rw [hA.settled] at h
    exact hA.success actual retᶜ hsel (h hsel)

theorem retNorms_applicable :
    RetainedApplicability retNorms retActual returned compensated where
  success := ordering_success retRank
  primary := by fin_eval
  repair := by fin_eval
  settled := rfl
  lost v hv hr := by
    change v.1 = false at hv
    change v.1 = true at hr
    rw [hv] at hr
    exact Bool.false_ne_true hr
  repairFeasible := ⟨(false, true), by fin_eval, rfl⟩

theorem retainedApplication : TruthCore.Modal.DyadicDeontic.RetainedApplication := by
  have hp : AllThings retNorms retActual Set.univ returned := retNorms_applicable.primary
  have hn : ¬ ActualDuty retNorms retActual returned :=
    (retained_split _ _ _ _ retNorms_applicable).2.2.2.2
  have hc : ActualDuty retNorms retActual compensated :=
    (retained_split _ _ _ _ retNorms_applicable).2.2.1
  refine ⟨fun _ _ => retained_split, ⟨retNorms_applicable, by fin_eval, by fin_eval,
    by fin_eval⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hp
  · simp [RetainedDuty.PresentInability, readCase, RetainedDuty.crash]
  · intro h
    have := h .originalReturn hp
    simp [readCase, RetainedDuty.crash] at this
  · exact fun _ => hp
  · exact hp
  · simp [RetainedDuty.PresentInability, readCase, RetainedDuty.crash]
  · intro h
    exact hn (h hp)
  · exact hc
  · simp [readCase, RetainedDuty.crash]
  · exact ⟨.later, trivial, rfl⟩

theorem exceptionBoundary : TruthCore.Modal.DyadicDeontic.ExceptionBoundary := by
  have hno : ¬ COught exceptionStd (false, false, false) (contrary ∩ benefit) assertsᶜ := by
    fin_eval
  refine ⟨fun _ i w C A h D => reduction_strengthen i w C A h D,
    fun _ _ _ rank w C D A hA hD => coherent_sp _ w C D A (ordering_coherent rank) hA hD,
    ⟨by fin_eval, hno, by fin_eval, by fin_eval, ?_, nat_nonempty _⟩,
    ⟨by fin_eval, by fin_eval, by fin_eval⟩⟩
  intro h
  exact hno (h benefit ⟨(true, true, true), rfl, rfl⟩)

end TruthCore.Results.Modal.DyadicDeontic
