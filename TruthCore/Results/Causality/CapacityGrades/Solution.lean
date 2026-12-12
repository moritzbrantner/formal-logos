module

public import TruthCore.Causality.CapacityGrades

@[expose] public section
namespace TruthCore.Results.Causality.CapacityGrades
open TruthCore.Causality.CapacityGrades
open TruthCore.Causality.CapacityGrades.Control
open TruthCore.Causality.DeiFiliusAttributeField (ExcessInBeingIsExcessInAct)
open TruthCore.Causality.ParticipatedEsseScale
open TruthCore.Causality.Round3FourthWay (MoreInExceedsDegree)
open TruthCore.Latin.Aquinas.SummaTheologiae
open PrimaPars.Question3.Article4 (Profile)

private theorem compare {B P R D : Type} [Preorder D] {p : Profile B P R}
    {selected : R → Prop} {level : R → D} {deg : R → B → D}
    (scale : OwnDegreeFromRealizedLevels p selected p.InAct level deg)
    {x y : B} (hx : p.InAct x p.esse) (hy : p.InAct y p.esse)
    (all : ∀ r, p.InAct x r → p.InAct y r) : deg p.esse x ≤ deg p.esse y := by
  apply (scale x hx).mono (scale y hy)
  rintro _ ⟨r, hr, h, eq⟩
  exact ⟨r, hr, all r h, eq⟩

theorem excess {B P R D : Type} [Preorder D] (p : Profile B P R)
    (moreIn : R → B → B → Prop) (selected : R → Prop)
    (level : R → D) (deg : R → B → D)
    (hHas : MoreSuchHasThePerfectionReading p.InAct moreIn)
    (hCompare : MoreInExceedsDegree moreIn deg)
    (hScale : OwnDegreeFromRealizedLevels p selected p.InAct level deg) :
    ExcessInBeingIsExcessInAct p.InAct moreIn p.esse := by
  classical
  intro y x above
  by_contra missing
  have all : ∀ r, p.InAct y r → p.InAct x r := by
    intro r hy
    by_contra hx
    exact missing ⟨r, hy, hx⟩
  have hy := hHas _ _ _ above
  exact not_le_of_gt (hCompare _ _ _ above) (compare hScale hy (all _ hy) all)

theorem transfer : TransferCriterion := by
  classical
  intro B P R D ord p selected level deg being scale thresholds
  constructor
  · intro pre
    refine ⟨fun c x edge => pre c x p.esse edge, ?_, fun c x r e _ => pre c x r e⟩
    rintro total c x r ⟨⟨rfl, edge, hx⟩, _⟩
    exact compare scale hx (pre c x p.esse edge hx) (fun r => pre c x r edge)
  · rintro ⟨actual, adequate, outside⟩ c x r edge hr
    by_cases pick : selected r
    · have hx := being x r hr
      have bound : deg p.esse x ≤ deg p.esse c :=
        adequate (fun _ _ _ => True) c x p.esse ⟨⟨rfl, edge, hx⟩, trivial⟩
      exact thresholds c (actual c x edge hx) r pick
        (le_trans ((scale x hx).1 ⟨r, pick, hr, rfl⟩) bound)
    · exact outside c x r edge pick hr

private theorem scale (h : Bool) :
    OwnDegreeFromRealizedLevels (fine h) (fun _ => True) (fine h).InAct id (degree h) := by
  intro x _
  have eq : realizedLevels (fun _ => True) (fine h).InAct id x =
      {k | detected (ports h x) k} := by
    ext k
    exact ⟨fun ⟨_, _, hk, he⟩ => he ▸ hk, fun hk => ⟨k, trivial, hk, rfl⟩⟩
  rw [eq]
  obtain ⟨_, _, _, _, straight, combined, _⟩ :=
    TruthCore.Results.Causality.ParticipatedEsseScale.channelControl 1 Nat.zero_lt_one
  cases h <;> cases x
  · exact combined
  · exact straight
  · exact straight
  · exact combined

private theorem passes (h x : Bool) (k : Nat) :
    (fine h).InAct x k ↔ k ≤ degree h 0 x := by
  cases h <;> cases x <;>
    simp [fine, detected, ports, route, degree] <;> omega

theorem checks : Checks := by
  have conflict : Conflict := by
    rintro W B T R F c x edge greater ⟨different, pre⟩
    obtain ⟨r, hx, hc⟩ := different x c greater
    exact hc (pre c x r edge hx)
  have both (x b : Bool) : coarse x b := by
    cases x <;> cases b <;> unfold coarse fine basic detected ports route <;> decide
  have has (h : Bool) : MoreSuchHasThePerfectionReading (fine h).InAct (more h) := by
    rintro _ x y ⟨rfl, _⟩
    exact (passes h x 0).mpr (Nat.zero_le _)
  have calibrated (h : Bool) : MoreInExceedsDegree (more h) (degree h) :=
    fun _ _ _ above => above.2
  have diff (h : Bool) : ExcessInBeingIsExcessInAct (fine h).InAct (more h) 0 :=
    excess _ _ _ _ _ (has h) (calibrated h) (scale h)
  have higher : more true 0 true false := ⟨rfl, Nat.lt_succ_self 1⟩
  refine ⟨conflict, fun c _ r _ _ => both c r, ?_, fun h => ⟨has h, calibrated h,
    scale h, fun x _ k _ hk => (passes h x k).mpr hk, diff h⟩,
    ⟨rfl, Nat.lt_succ_self 1⟩, ?_, higher, ?_⟩
  · intro separate
    obtain ⟨b, _, lacks⟩ := separate true false higher
    exact lacks (both false b)
  · rintro _ _ k ⟨rfl, rfl, _⟩ hk
    exact (passes false false k).mpr (le_trans ((passes false true k).mp hk)
      (Nat.le_succ 1))
  · intro pre
    exact conflict (TruthCore.Causality.CartesianAdequacy.gradesOf (fine true).InAct
      (more true) (fine true).CausesIn 0) false true ⟨rfl, rfl, rfl⟩ higher ⟨diff true, pre⟩

theorem tasks : TaskTest := by
  have noSkill : ¬ skills.InAct false (some true) := by
    unfold skills
    decide
  refine ⟨fun _ _ _ => Or.inl rfl, ?_, fun _ _ _ _ => Or.inl rfl,
    fun _ _ _ _ _ => le_rfl, ?_, ?_, ?_⟩
  · intro x _
    constructor
    · rintro _ ⟨_, _, _, rfl⟩
      exact le_rfl
    · intro _ upper
      exact upper ⟨some x, by simp, Or.inr rfl, rfl⟩
  · intro _ _ r _ outside _
    exact Or.inl (Classical.byContradiction outside)
  · intro meet
    exact noSkill (meet false (Or.inl rfl) (some true) (by decide) le_rfl)
  · intro pre
    exact noSkill (pre false true (some true) ⟨rfl, rfl, rfl⟩ (Or.inr rfl))

end TruthCore.Results.Causality.CapacityGrades
