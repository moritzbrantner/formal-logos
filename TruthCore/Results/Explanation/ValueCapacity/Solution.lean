module

public import TruthCore.Explanation.ValueCapacity
public import TruthCore.Results.Explanation.ValueSelection.Maxima.Solution

@[expose] public section
namespace TruthCore.Results.Explanation.ValueCapacity
open TruthCore.Explanation.ValueCapacity
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)

section Bounds
variable {W B : Type} [DecidableEq B] {k : Nat}
variable (V : ValueAccount W B (Population B k)) (rank : B → Nat)

theorem required (members : Members V) (positive : Positive V)
    (priority : Priority V rank) (b : B) (fits : Fits k rank b)
    (x : Population B k) (hx : Undominated V x) : V.inhabits x b := by
  apply (members x b).mpr
  by_contra absent
  have full : k ≤ x.val.card := le_of_not_gt fun h => hx _ (positive x b absent h)
  have bound := fits (insert b x.val) (by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact le_rfl
    · exact le_of_not_gt fun h => hx _ (priority x a b ha absent h))
  rw [Finset.card_insert_of_notMem absent] at bound
  exact Nat.not_succ_le_self _ (bound.trans full)

/-- If b is present but its upper set overflows, a tied outsider can replace b.
Use this once for the ranking and again for the modal test. -/
theorem substitute (priority : Priority V rank) (x : Population B k)
    (hx : Undominated V x) (b : B) (hb : b ∈ x.val) (overflow : ¬ Fits k rank b) :
    ∃ a, a ∉ x.val ∧ rank b = rank a ∧ b ∉ (replaceOne x b a hb).val := by
  by_contra no
  apply overflow
  intro s hs
  suffices s ⊆ x.val from (Finset.card_le_card this).trans x.property
  intro a ha
  by_contra out
  have tie := le_antisymm (hs a ha)
    (le_of_not_gt fun h => hx _ (priority x b a hb out h))
  have ne : b ≠ a := fun e => out (e ▸ hb)
  exact no ⟨a, out, tie, by simp [replaceOne, ne]⟩

theorem additive (score : ∀ x y, V.better x y ↔ total rank y < total rank x) :
    Positive V ∧ Priority V rank ∧ Neutral V rank := by
  have difference (x : Population B k) (a b : B) (ha : a ∈ x.val) (hb : b ∉ x.val) :
      total rank (replaceOne x a b ha) + rank a = total rank x + rank b := by
    have away : b ∉ x.val.erase a := fun h => hb (Finset.mem_of_mem_erase h)
    unfold total replaceOne
    rw [Finset.sum_insert away, ← Finset.add_sum_erase x.val (fun b => rank b + 1) ha]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro x b hb h
    apply (score _ _).mpr
    unfold total add
    rw [Finset.sum_insert hb]
    omega
  · intro x a b ha hb higher
    apply (score _ _).mpr
    have := difference x a b ha hb
    omega
  · intro x a b ha hb same y
    rw [score, score]
    have := difference x a b ha hb
    omega

open TruthCore.Explanation.ValueOverlap (Gains)

/-- Even before considering replacement, strict improvement from empty to
singleton obstructs Gains as soon as any maximum leaves somebody out. -/
theorem allOfGains (members : Members V) (positive : Positive V) (hk : 0 < k)
    (gain : Gains V) (x : Population B k) (hx : Undominated V x) (b : B) :
    V.inhabits x b := by
  by_contra absent
  let e : Population B k := ⟨∅, Nat.zero_le _⟩
  have step := positive e b (Finset.notMem_empty _) hk
  obtain ⟨y, _, hy⟩ := gain _ x e (by
    intro a
    rw [members, members, members]
    simp [e, add]
    rintro rfl
    exact (members x a).not.mp absent) step
  exact hx y hy

end Bounds

theorem criteria : Criteria := by
  intro W B inst k V rank
  refine ⟨additive V rank, ?_, allOfGains V⟩
  intro law members positive priority w b
  have common := required V rank members positive priority b
  refine ⟨fun neutral => ⟨common, ?_⟩, fun exclusive through exchange => ⟨?_, ?_⟩⟩
  · intro every
    obtain ⟨x, hx⟩ := (law w).1
    have peak := (law w).2 x hx
    have hb := (members x b).mp (every x peak)
    by_contra overflow
    obtain ⟨a, ha, tie, gone⟩ := substitute V rank priority x peak b hb overflow
    exact gone ((members _ b).mp (every _ fun y hy =>
      peak y ((neutral x b a hb ha tie y).mp hy)))
  · intro fits
    exact AbstractValueFoundation.valueNecessitated V law through b (common fits) w
  · rintro ⟨here, always⟩
    obtain ⟨x, hx, belongs⟩ := (through w b).mp here
    have hb := (members x b).mp belongs
    by_contra overflow
    obtain ⟨a, ha, tie, gone⟩ := substitute V rank priority x ((law w).2 x hx) b hb overflow
    obtain ⟨v, acc, hv⟩ := exchange x hx b a hb ha tie
    obtain ⟨y, hy, stays⟩ := (through v b).mp (always v acc)
    rw [exclusive v y _ hy hv] at stays
    exact gone ((members _ b).mp stays)

theorem necessary {W B : Type} [DecidableEq B] {k : Nat}
    (V : ValueAccount W B (Population B k)) (rank : B → Nat) (concrete : B → Prop)
    (grounds : W → B → B → Prop) (w : W)
    (law : PermissiveLaw V) (through : ExistenceThroughRealization V)
    (members : Members V) (positive : Positive V) (priority : Priority V rank)
    (room : Room k rank concrete) :
    NecessaryConcreteAt ⟨V.ontic, concrete, grounds⟩ w := by
  obtain ⟨b, hb, fits⟩ := room
  exact ⟨b, hb, AbstractValueFoundation.valueNecessitated V law through b
    (required V rank members positive priority b fits) w⟩

open TruthCore.Explanation.ValueCapacity.Test

private theorem conditions (score : P → Nat) (missing : Fin 3 → Fin 3)
    (endAt : missing 2 = 2)
    (law : PermissiveLaw (table score missing))
    (positive : Positive (table score missing))
    (peak : Undominated (table score missing) ⟨{0, 2}, by decide⟩) :
    Conditions (table score missing) := by
  let A := table score missing
  have members : Members A := fun _ _ => Iff.rfl
  have exclusive : ExclusiveRealization A := fun _ _ _ hx hy =>
    Subtype.ext (Finset.ext fun b => (hx b).trans (hy b).symm)
  have through : ExistenceThroughRealization A := by
    intro w b
    obtain ⟨x, hx⟩ := (law w).1
    exact ⟨fun h => ⟨x, hx, (hx b).mpr h⟩, fun ⟨_, hy, hb⟩ => (hy b).mp hb⟩
  obtain ⟨x, hx⟩ := (law 2).1
  have absent : 2 ∉ x.val := fun h => (hx 2).mp h endAt.symm
  refine ⟨members, law, exclusive, through, positive, ?_, ?_⟩
  · intro gain
    exact absent (allOfGains A members positive (by decide) gain x ((law 2).2 x hx) 2)
  · intro inv
    have lower := ValueSelection.Maxima.maximaCertificate.2.1 _ _ _ Nat A score
      (fun _ _ => Iff.rfl)
    have unique := (ValueSelection.Maxima.maximaCertificate.2.2.1 _ _ _ A
      lower law exclusive inv).1
    rw [unique 2 x _ hx peak] at absent
    exact absent (by decide)

private theorem bare (score : P → Nat) (h : Conditions (table score id)) :
    BareValueFoundationAt (table score id) (fun _ => True) 2 := by
  refine ⟨h.2.1, h.2.2.2.1, ⟨0, trivial, (by decide : (0 : Fin 3) ≠ 2)⟩, fun b _ hb => ?_⟩
  exact ⟨hb, b, trivial, fun ne => ne rfl⟩

private theorem comparison : Comparison := by
  let F := table (total lead) exceptFirst
  let A := table (total equal) id
  let R := table (total equal) (fun _ => 2)
  let J := table joint id
  have sumF := additive F lead fun _ _ => Iff.rfl
  have sumA := additive A equal fun _ _ => Iff.rfl
  have sumR := additive R equal fun _ _ => Iff.rfl
  have cf : Conditions F := conditions _ _ rfl
    (by unfold PermissiveLaw Undominated table; decide +kernel)
    sumF.1 (by unfold Undominated table; decide +kernel)
  have ca : Conditions A := conditions _ _ rfl
    (by unfold PermissiveLaw Undominated table; decide +kernel)
    sumA.1 (by unfold Undominated table; decide +kernel)
  have cr : Conditions R := conditions _ _ rfl
    (by unfold PermissiveLaw Undominated table; decide +kernel)
    sumR.1 (by unfold Undominated table; decide +kernel)
  have cj : Conditions J := conditions _ _ rfl
    (by unfold PermissiveLaw Undominated table; decide +kernel)
    (by unfold Positive table; decide +kernel)
    (by unfold Undominated table; decide +kernel)
  have fits : Fits 2 lead 0 := by
    intro s hs
    have sub : s ⊆ {0} := by
      intro b hb
      by_contra miss
      have := hs b hb
      simp [lead, Finset.mem_singleton.not.mp miss] at this
    exact (Finset.card_le_card sub).trans (by decide)
  have must := required F lead cf.1 sumF.1 sumF.2.1 0 fits
  have law := cf.2.1
  have through := cf.2.2.2.1
  have tooMany (b : Fin 3) : ¬ Fits 2 equal b :=
    fun h => (by decide : ¬ (Finset.univ : Finset (Fin 3)).card ≤ 2)
      (h Finset.univ fun _ _ => le_rfl)
  have here : R.ontic.ExistsAt 2 0 ∧ TruthCore.German.Kant.CosmologicalInference.NecessaryAt
      R.ontic 2 0 := ⟨(by decide : (0 : Fin 3) ≠ 2), fun _ _ => (by decide : (0 : Fin 3) ≠ 2)⟩
  have exactR := (criteria _ _ 2 R equal).2.1 cr.2.1 cr.1 sumR.1 sumR.2.1 2
  refine ⟨⟨cf, sumF.2.1, ⟨0, trivial, fits⟩, ?_, ⟨law, through, 0, trivial, must⟩,
      (AbstractValueFoundation.valueNecessitated F law through 0 must 2).2, ?_, ?_⟩,
    ⟨ca, ?_, bare _ ca, ?_, ?_⟩, ⟨rfl, rfl, rfl, cr, ?_, ?_, 0, trivial, here⟩,
    ⟨cj, ?_, ?_, bare _ cj⟩⟩
  · unfold Exchanges table
    dsimp [TruthCore.Modal.FiniteHitting.component]
    decide +kernel
  · exact ⟨(by decide : (1 : Fin 3) ≠ 2), 1, trivial, fun h => h rfl⟩
  · exact ⟨(by decide : (2 : Fin 3) ≠ 1), 2, trivial, fun h => h rfl⟩
  · unfold Exchanges table
    dsimp [TruthCore.Modal.FiniteHitting.component]
    decide +kernel
  · change ∀ b : Fin 3, ∃ v, b ≠ id v
    decide
  · rintro ⟨b, _, _, h⟩
    exact h b trivial rfl
  · exact fun exchange => tooMany 0 (((exactR 0).2 cr.2.2.1 cr.2.2.2.1 exchange).mpr here)
  · rintro ⟨_, _, b, _, common⟩
    exact tooMany b (((exactR b).1 sumR.2.2).mpr common)
  · decide +kernel
  · intro priority
    have h := priority ⟨{1,2}, by decide⟩ 1 0 (by decide) (by decide) (by decide)
    exact (by decide : ¬ 3 < 3) h

theorem certificate : Certificate := ⟨criteria, comparison⟩

end TruthCore.Results.Explanation.ValueCapacity
