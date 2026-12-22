module

public import TruthCore.Modal.PointedActuality

@[expose] public section

namespace TruthCore.Results.Modal.PointedActuality
open TruthCore.Modal TruthCore.Modal.PointedActuality

private theorem not_noRival_univ_true : ¬ NoRival univ true := by
  intro h
  exact Bool.false_ne_true (h true rfl false trivial)

/-- Pointed-frame controls for #467: automorphism invariance and nondefinability,
pointed models sharing unpointed data, contrastive standards on one frame, the
fork with its symmetric-twin bridge, and the observer question versus a selection
demand. No root premise is discharged. -/
theorem controls : TruthCore.Modal.PointedActuality.Certificate := by
  refine ⟨fun _ _ _ _ σ a h => not_definable σ a h,
    fun _ e E a b inv sa sb => invariant_not_contrastive e E inv a b sa sb,
    fun _ E frame a => fork_coverage E frame a,
    fun _ E frame a => fork_exclusive E frame a,
    fun _ _ _ _ σ E a inv moved back acc => symmetric_rival_brute σ E inv a moved back acc,
    not_definable twinSwap true (by decide), not_definable twinSwap false (by decide),
    ?_, ⟨rfl, rfl⟩, by decide, fun φ => (holds_iff twinSwap φ true).symm,
    ⟨rfl, rfl⟩, fun _ => Iff.rfl, rfl, Bool.false_ne_true,
    ⟨true, trivial, rfl⟩, ⟨true, trivial, rfl⟩,
    fun h => Bool.false_ne_true (h false), fun h => Bool.false_ne_true (h false),
    ?_, ?_, ⟨false, trivial, by decide, fun h => h.1⟩,
    ⟨false, trivial, by decide, fun h => h.1.2 trivial⟩, ?_,
    fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl, ⟨rfl, fun _ h => h⟩,
    fun h => Bool.false_ne_true h.1, fun _ h => h.1⟩
  · intro choose equiv
    exact no_equivariant_choice twinSwap choose equiv true false
      (by cases choose (univ, twinVal) <;> simp) rfl rfl (by decide)
  · intro h
    exact Bool.false_ne_true ((h true false).2 ⟨rfl, rfl⟩).1
  · refine ⟨not_noRival_univ_true, fun v _ hne => ?_⟩
    cases v
    · exact ⟨⟨rfl, rfl⟩, fun h => Bool.false_ne_true h.1⟩
    · exact absurd rfl hne
  · refine ⟨not_noRival_univ_true, fun v _ hne => ?_⟩
    cases v
    · exact ⟨⟨rfl, Bool.false_ne_true⟩, fun h => h.2 rfl⟩
    · exact absurd rfl hne

end TruthCore.Results.Modal.PointedActuality
