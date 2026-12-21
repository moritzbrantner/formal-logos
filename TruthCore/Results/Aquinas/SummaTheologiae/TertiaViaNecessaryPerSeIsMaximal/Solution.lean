module

public import TruthCore.Case.Catholicism.StageOneConvergence
public import TruthCore.Causality.TermSenseForks3
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question2.Article3QuartaViaAscent

/-!
# Third Way route: from the per se necessary being to a being maximal in being (#372)

Analyst composition, attribution deferred. The *tertia via*'s conclusion
(something is necessary per se) is joined to the existing grades statement that
whatever is exceeded in a perfection has it from a distinct cause, read at
*esse*, and to the two existing cross-vocabulary bridges of
`StageOneConvergence`. The conclusion is MAXIME_1 existence: some being is
maximal in being. No premise is established.
-/

@[expose] public section

namespace TruthCore.Results.Aquinas.SummaTheologiae.TertiaViaNecessaryPerSeIsMaximal
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism (NecessaryBeingHasBeing CauseOfNecessaryBeingCausesItsNecessity
  NecessaryPerSeIsMaximeEns)
open TruthCore.Causality.TermSenseForks (SomeBeingMaximalInBeing)

/-- The *tertia via* reaches a being maximal in being. Let `n` be necessary per
se. It has being (first bridge). If something were more a being than `n`, then
`n`, having being and exceeded in it, would have its being from some cause `c`
other than itself; `c` would then cause `n`'s necessity (second bridge), so `n`
would have a cause of its necessity from elsewhere, against its being necessary
per se. So nothing is more a being than `n`: `n` is maximal in being. Only the
existence conjunct of the *tertia via*'s conclusion is used, and no excluded
middle. -/
theorem tertiaViaSomeBeingMaximalInBeing {Being Time Respect : Type}
    (Possible : (Time → Prop) → Prop) (IsAt : Being → Time → Prop)
    (CausesNecessityOf : Being → Being → Prop)
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (hPerSe : NecessaryPerSeBeingReading Possible IsAt CausesNecessityOf)
    (hExceeded : ExceededPerfectionIsCausedReading InAct MoreIn CausesIn)
    (hHasBeing : NecessaryBeingHasBeing Possible IsAt InAct esse)
    (hCauseNecessity :
      CauseOfNecessaryBeingCausesItsNecessity Possible IsAt CausesIn esse CausesNecessityOf) :
    SomeBeingMaximalInBeing InAct MoreIn esse := by
  obtain ⟨⟨n, hNecessary, hNoCause⟩, _⟩ := hPerSe
  refine ⟨n, hHasBeing n hNecessary, fun y hMore => ?_⟩
  obtain ⟨c, hOther, hCauses⟩ := hExceeded esse n y (hHasBeing n hNecessary) hMore
  exact hNoCause ⟨c, hOther, hCauseNecessity c n hNecessary hCauses⟩

/-- The earlier convergence result does not supply this existence. On the natural
numbers, every being is necessary per se (nothing is possible and nothing causes
necessity), and each is more a being than every smaller one, so the comparative is
irreflexive and asymmetric and every being is exceeded by its successor. The
*tertia via*'s conclusion holds, so does `NecessaryPerSeIsMaximeEns` (vacuously,
since nothing is maximal in being) and the bridge from causing being to causing
necessity (nothing causes being), yet no being is maximal in being. Here the
exceeded-perfection premise fails. A statement about this interpretation only. -/
theorem convergenceWithoutExceededCausedNoMaximal :
    ∃ (Possible : (Unit → Prop) → Prop) (IsAt : Nat → Unit → Prop)
      (CausesNecessityOf : Nat → Nat → Prop) (InAct : Nat → Unit → Prop)
      (MoreIn : Unit → Nat → Nat → Prop) (CausesIn : Nat → Nat → Unit → Prop),
      (∀ x, ¬ MoreIn () x x) ∧ (∀ x y, MoreIn () x y → ¬ MoreIn () y x) ∧
      NecessaryPerSeBeingReading Possible IsAt CausesNecessityOf ∧
      NecessaryPerSeIsMaximeEns Possible IsAt CausesNecessityOf InAct MoreIn () ∧
      NecessaryBeingHasBeing Possible IsAt InAct () ∧
      CauseOfNecessaryBeingCausesItsNecessity Possible IsAt CausesIn () CausesNecessityOf ∧
      ¬ ExceededPerfectionIsCausedReading InAct MoreIn CausesIn ∧
      ¬ SomeBeingMaximalInBeing InAct MoreIn () := by
  have hPerSe : ∀ x : Nat, IsNecessaryPerSe (fun (_ : Unit → Prop) => False)
      (fun (_ : Nat) (_ : Unit) => True) (fun _ _ => False) x :=
    fun _ => ⟨fun h => h, fun ⟨_, _, h⟩ => h⟩
  refine ⟨fun _ => False, fun _ _ => True, fun _ _ => False, fun _ _ => True,
    fun _ y x => x < y, fun _ _ _ => False,
    fun x => Nat.lt_irrefl x, fun _ _ h h' => Nat.lt_asymm h h',
    ⟨⟨0, hPerSe 0⟩, fun x _ => ⟨x, hPerSe x, Or.inl rfl⟩⟩, ?_,
    fun _ _ => trivial, fun _ _ _ h => h, ?_, ?_⟩
  · intro _ _ m hMax
    exact absurd (Nat.lt_succ_self m) (hMax.2 (m + 1))
  · intro h
    obtain ⟨_, _, hc⟩ := h () 0 1 trivial Nat.zero_lt_one
    exact hc
  · rintro ⟨m, _, hTop⟩
    exact hTop (m + 1) (Nat.lt_succ_self m)

end TruthCore.Results.Aquinas.SummaTheologiae.TertiaViaNecessaryPerSeIsMaximal
