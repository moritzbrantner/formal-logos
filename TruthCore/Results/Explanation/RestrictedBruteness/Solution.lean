module

public import TruthCore.Explanation.RestrictedBruteness
public import TruthCore.Results.Explanation.BruteContingencyParity.Solution

/-! Exact component preservation and the global uniqueness boundary. -/

@[expose] public section

namespace TruthCore.Results.Explanation.RestrictedBruteness

open TruthCore.Explanation.RestrictedBruteness
open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Explanation.ExistencePSR (Reason ExistenceFact Sound)
open TruthCore.Explanation.BruteContingencyParity
  (reasonModel NoBruteContingentExistenceAt)

variable {W B T R I : Type}

private theorem reasonAtCopy
    (ex : W → Reason B → ExistenceFact B → Prop) (w : W) (x : B) (i : I) :
    (∃ r, copyExplains ex w r (.fact (x, i))) ↔ ∃ r, ex w r (.fact x) := by
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | intrinsic y => exact ⟨.intrinsic y.1, hr.2⟩
    | circumstance y => exact ⟨.circumstance y.1, hr.2⟩
  · rintro ⟨r, hr⟩
    cases r with
    | intrinsic y => exact ⟨.intrinsic (y, i), rfl, hr⟩
    | circumstance y => exact ⟨.circumstance (y, i), rfl, hr⟩

private theorem distinctCauseAtCopy (F : CausalityFrame W B T R) (x : B) (i : I) :
    (∃ c, c ≠ (x, i) ∧ (copies F I).CausesIn c (x, i) (copies F I).esse) ↔
      ∃ c, c ≠ x ∧ F.CausesIn c x F.esse := by
  constructor
  · rintro ⟨⟨c, j⟩, hne, htag, hc⟩
    refine ⟨c, ?_, hc⟩
    intro h
    exact hne (Prod.ext h htag)
  · rintro ⟨c, hne, hc⟩
    refine ⟨(c, i), ?_, rfl, hc⟩
    intro h
    exact hne (congrArg Prod.fst h)

private theorem bruteAtCopy (F : CausalityFrame W B T R)
    (ex : W → Reason B → ExistenceFact B → Prop) (w : W) (x : B) (i : I) :
    BruteBearer (copies F I) (copyExplains ex) w (x, i) ↔
      BruteBearer F ex w x := by
  constructor
  · rintro ⟨hcont, hcause, hreason⟩
    exact ⟨hcont, fun h => hcause ((distinctCauseAtCopy F x i).mpr h),
      fun h => hreason ((reasonAtCopy ex w x i).mpr h)⟩
  · rintro ⟨hcont, hcause, hreason⟩
    exact ⟨hcont, fun h => hcause ((distinctCauseAtCopy F x i).mp h),
      fun h => hreason ((reasonAtCopy ex w x i).mp h)⟩

private theorem copiedSound (F : CausalityFrame W B T R)
    (ex : W → Reason B → ExistenceFact B → Prop)
    (h : Sound (reasonModel F ex)) :
    Sound (reasonModel (copies F I) (copyExplains ex)) := by
  intro w x r hr
  cases r with
  | intrinsic y => exact h w x.1 (.intrinsic y.1) hr.2
  | circumstance y => exact h w x.1 (.circumstance y.1) hr.2

private theorem psrAtCopy (F : CausalityFrame W B T R)
    (ex : W → Reason B → ExistenceFact B → Prop) (w : W) (i : I) :
    NoBruteContingentExistenceAt (reasonModel (copies F I) (copyExplains ex)) w ↔
      NoBruteContingentExistenceAt (reasonModel F ex) w := by
  constructor
  · intro h x hx
    exact (reasonAtCopy ex w x i).mp (h (x, i) hx)
  · intro h x hx
    exact (reasonAtCopy ex w x.1 x.2).mpr (h x.1 hx)

theorem localPreservation : LocalPreservation := by
  intro W B T R I F ex i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, copiedSound F ex, ?_, ?_⟩
  · simp [ComponentPreserved, copies]
  · intro j k hne w x y t r
    exact ⟨fun h => hne h.1, fun h => hne h.1, fun h => hne h.1,
      fun h => hne h.1, fun h => hne h.1, fun h => hne h.1⟩
  · intro w x
    exact Iff.rfl
  · intro w x
    exact Iff.rfl
  · intro w x r
    cases r <;> exact ⟨And.right, fun h => ⟨rfl, h⟩⟩
  · exact fun w x => reasonAtCopy ex w x i
  · exact fun w => psrAtCopy F ex w i
  · exact fun w x => bruteAtCopy F ex w x i

theorem multiplicityBoundary : MultiplicityBoundary := by
  refine ⟨?_, ?_, ?_⟩
  · intro W B T R F ex w h
    obtain ⟨x, hx⟩ := h
    have hleft := (bruteAtCopy F ex w x false).mpr hx
    have hright := (bruteAtCopy F ex w x true).mpr hx
    have hne : (x, false) ≠ (x, true) := by
      intro heq
      have bad : false = true := congrArg Prod.snd heq
      cases bad
    exact ⟨⟨(x, false), (x, true), hne, hleft, hright⟩,
      fun hone => hne (hone (x, false) (x, true) hleft hright)⟩
  · intro W B T R F w x hex hnec
    refine ⟨(x, false), (x, true), ?_, hex, hex, hnec, hnec⟩
    intro heq
    have bad : false = true := congrArg Prod.snd heq
    cases bad
  · obtain ⟨_, _, _, _, hbrute, _, _⟩ :=
      TruthCore.Results.Explanation.BruteContingencyParity.models.1
    exact hbrute

end TruthCore.Results.Explanation.RestrictedBruteness
