module

public import TruthCore.Modal.FiniteHitting.FiniteCharacter
public import TruthCore.Results.Logic.LimitAdmission.Solution
public import TruthCore.Results.Modal.FiniteHitting.Solution

/-! Conditional mathematics for #484 targets 2 and 3. No modal policy is
asserted: closedness, finite omission and the admissible set stay inputs. -/

@[expose] public section
namespace TruthCore.Results.Modal.FiniteCharacter
open TruthCore.Modal.FiniteHitting
open TruthCore.Modal.FiniteHitting.FiniteCharacter

/-- Target 2, by Mathlib's basic open cylinders of the product topology. -/
theorem closed_iff {I : Type} (S : Set (I → Bool)) : IsClosed S ↔ HasFiniteCharacter S := by
  classical
  constructor
  · intro hS v hv
    obtain ⟨t, u, hu, hsub⟩ := isOpen_pi_iff.mp hS.isOpen_compl v hv
    refine ⟨t.toList, fun w hw => ?_⟩
    by_contra h
    push Not at h
    apply hsub _ hw
    intro a ha
    have ha' : a ∈ t.toList := by simpa using ha
    rw [h a ha']
    exact (hu a (by simpa using ha)).2
  · intro hS
    rw [← isOpen_compl_iff, isOpen_pi_iff]
    intro v hv
    obtain ⟨xs, hxs⟩ := hS v hv
    refine ⟨xs.toFinset, fun a => {v a}, fun a _ => ⟨isOpen_discrete _, rfl⟩, ?_⟩
    intro w hw hwS
    obtain ⟨x, hx, hne⟩ := hxs w hwS
    exact hne (hw x (by simpa using hx))

/-- The ambient product of finite discrete spaces is compact and Hausdorff. -/
theorem closed_iff_compact {I : Type} (S : Set (I → Bool)) : IsClosed S ↔ IsCompact S :=
  ⟨IsClosed.isCompact, IsCompact.isClosed⟩

theorem certificate_iff_hitting {I : Type} (S : Set (I → Bool)) :
    FiniteCertificate S (emptyProfile I) ↔ Hitting (profilePresent S) := by
  constructor
  · rintro ⟨xs, h⟩
    refine ⟨xs, fun v => ?_⟩
    obtain ⟨x, hx, hne⟩ := h v.val v.property
    exact ⟨x, hx, by simpa [profilePresent, emptyProfile] using hne⟩
  · rintro ⟨xs, h⟩
    refine ⟨xs, fun u hu => ?_⟩
    obtain ⟨x, hx, hp⟩ := h ⟨u, hu⟩
    exact ⟨x, hx, by simpa [profilePresent, emptyProfile] using hp⟩

theorem hitting_iff_not_omission {I : Type} (S : Set (I → Bool)) :
    Hitting (profilePresent S) ↔ ¬ FiniteOmission (profilePresent S) := by
  classical
  constructor
  · rintro ⟨xs, h⟩ ho
    obtain ⟨v, hv⟩ := ho xs
    obtain ⟨x, hx, hp⟩ := h v
    exact hv x hx hp
  · intro h
    unfold FiniteOmission at h
    push Not at h
    exact h

/-- Target 3 composed from #561's genuine finite subcover theorem
`compact_hitting`: closedness is compactness here, and an admissible set
omitting the empty profile has every admissible world populated. -/
theorem empty_admission {I : Type} (S : Set (I → Bool)) (hS : IsClosed S)
    (ho : FiniteOmission (profilePresent S)) : emptyProfile I ∈ S := by
  by_contra he
  have hpop : ∀ v : S, ∃ x, profilePresent S x v := by
    intro v
    by_contra h
    push Not at h
    apply he
    have hv : v.val = emptyProfile I := by
      funext x
      simpa [profilePresent, emptyProfile] using h x
    exact hv ▸ v.property
  exact (hitting_iff_not_omission S).mp
    (TruthCore.Results.Modal.FiniteHitting.compact_hitting S
      ((closed_iff_compact S).mp hS) hpop) ho

theorem finite_domain {I : Type} [Finite I] (S : Set (I → Bool)) : HasFiniteCharacter S :=
  (closed_iff S).mp (isClosed_discrete S)

theorem not_finiteCharacter {I : Type} (S : Set (I → Bool))
    (ho : FiniteOmission (profilePresent S)) (he : emptyProfile I ∉ S) :
    ¬ HasFiniteCharacter S :=
  fun hf => he (empty_admission S ((closed_iff S).mpr hf) ho)

theorem controls : Controls := by
  classical
  have tailOmit : FiniteOmission (profilePresent TruthCore.Logic.LimitAdmission.tailWorlds) := by
    obtain ⟨_, _, _, _, hs, _⟩ := TruthCore.Results.Modal.FiniteHitting.tailProfiles
    exact hs.2.2.2.1
  have tailEmpty : emptyProfile ℕ ∉ TruthCore.Logic.LimitAdmission.tailWorlds :=
    TruthCore.Results.Logic.LimitAdmission.false_not_tail
  have tailChar := not_finiteCharacter _ tailOmit tailEmpty
  refine ⟨⟨tailOmit, tailEmpty, fun hc => tailChar ((closed_iff _).mp hc), tailChar⟩,
    ⟨isClosed_singleton, ?_, ?_⟩, ?_⟩
  · intro ho
    obtain ⟨v, hv⟩ := ho [()]
    have h : v.val = fun _ => true := Set.mem_singleton_iff.mp v.property
    exact hv () (by simp) (by simp [profilePresent, h])
  · intro h
    have h' := congrFun (Set.mem_singleton_iff.mp h) ()
    simp [emptyProfile] at h'
  · have someOmit : FiniteOmission (profilePresent {v : ℕ → Bool | ∃ x, v x = true}) := by
      intro xs
      obtain ⟨n, hn⟩ := TruthCore.Results.Logic.LimitAdmission.modalBoundary.2.2.1 xs
      refine ⟨⟨TruthCore.Logic.LimitAdmission.tailProfile n,
        ⟨n, by simp [TruthCore.Logic.LimitAdmission.tailProfile]⟩⟩, fun x hx => ?_⟩
      simp [profilePresent, hn x hx]
    have someEmpty : emptyProfile ℕ ∉ {v : ℕ → Bool | ∃ x, v x = true} := by
      rintro ⟨x, hx⟩
      simp [emptyProfile] at hx
    exact ⟨someOmit, someEmpty, not_finiteCharacter _ someOmit someEmpty⟩

/-- The #486 modal transfer as a special case: any set containing the tail
worlds inherits their finite joint omission. -/
theorem modalTransfer : TruthCore.Logic.LimitAdmission.ModalTransfer := by
  intro W hclosed hW
  apply empty_admission W hclosed
  intro xs
  obtain ⟨n, hn⟩ := TruthCore.Results.Logic.LimitAdmission.modalBoundary.2.2.1 xs
  refine ⟨⟨TruthCore.Logic.LimitAdmission.tailProfile n, hW ⟨n, rfl⟩⟩, fun x hx => ?_⟩
  simp [profilePresent, hn x hx]

theorem checks : TruthCore.Modal.FiniteHitting.FiniteCharacter.Package :=
  ⟨fun _ => closed_iff, fun _ => closed_iff_compact,
    fun _ S => ⟨certificate_iff_hitting S, hitting_iff_not_omission S⟩,
    fun _ => empty_admission, fun _ _ => finite_domain, controls, modalTransfer⟩

end TruthCore.Results.Modal.FiniteCharacter
