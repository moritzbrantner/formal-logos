module

public import TruthCore.Causality.EmptyMomentEmptyHistory
public import TruthCore.Results.Causality.InertEmptiness.Solution
public import TruthCore.Results.Causality.GroundedBeginnings.Solution

@[expose] public section

namespace TruthCore.Results.Causality.EmptyMomentEmptyHistory
open TruthCore.Causality.EmptyMomentEmptyHistory
open TruthCore.Causality.EmptyMomentEmptyHistory.Control
open TruthCore.Causality.InertEmptiness (EmptinessStaysEmpty ConcreteEmptyAt)
open TruthCore.Causality.InertEmptiness.Control (universal all initialState exNihilo rooted)
open TruthCore.Causality.GroundedBeginnings (BeginningsHaveLastingGround PostAbsenceGroundingWellFounded)
open TruthCore.Causality.GroundedBeginnings.Control (falseGroundsTrue noGrounds)

/-- Scope of inert emptiness: the equivalence with "no concrete-empty moment
before a populated one", the reuse of `EmptyTruthmaker`'s empty and
possibly-empty predicates, and finite controls. Facts about
`initialState` already checked in `InertEmptiness.controls` and
`GroundedBeginnings.controls` are reused. -/
theorem controls : TruthCore.Causality.EmptyMomentEmptyHistory.Control.Certificate := by
  have hIE := TruthCore.Results.Causality.InertEmptiness.controls
  have hGB := TruthCore.Results.Causality.GroundedBeginnings.controls
  refine ⟨?_, ?_, ⟨hIE.2.2.1.2.1, hIE.2.2.1.1, ?_, ?_, ?_, trivial, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩,
    ⟨?_, hIE.2.1.2.2.2.1⟩, ⟨hGB.2.2.2.2.1.1, ?_⟩⟩
  -- (1) inert emptiness is "no empty moment before a populated one"
  · intro W B T _ h Concrete
    constructor
    · rintro hInert v t ⟨x, hx, hxt⟩ s hst hEmpty
      exact hInert v s t hst hEmpty x hx hxt
    · intro hNo v s t hst hEmpty x hx hxt
      exact hNo v t ⟨x, hx, hxt⟩ s hst hEmpty
  -- (2) reuse of EmptyTruthmaker.Empty and EmptyPossible
  · intro W B T h Concrete
    have hE : ∀ v, ConcreteEmptyHistory h Concrete v ↔
        TruthCore.Explanation.EmptyTruthmaker.Empty
          (fun v x => Concrete x ∧ ∃ t, h.IsAt v x t) v := by
      intro v
      constructor
      · rintro hEmpty x ⟨hx, t, hxt⟩
        exact hEmpty t x hx hxt
      · intro hEmpty t x hx hxt
        exact hEmpty x ⟨hx, t, hxt⟩
    refine ⟨hE, fun w => ?_⟩
    constructor
    · rintro ⟨v, hv, hEmpty⟩
      exact ⟨v, hv, (hE v).1 hEmpty⟩
    · rintro ⟨v, hv, hEmpty⟩
      exact ⟨v, hv, (hE v).2 hEmpty⟩
  -- (3) initialState
  · intro t; exact ⟨(), trivial, rfl⟩
  · intro t x _ hx; exact Bool.noConfusion hx
  · exact ⟨false, trivial, fun t x _ hx => Bool.noConfusion hx⟩
  · exact hGB.2.2.2.1.2.2.2 true
  -- (4) initialStateDisjoint
  · intro v x t; exact Iff.rfl
  · intro v s t _ hEmpty x hx hxt
    exact hEmpty x hx hxt
  · rintro ⟨v, hv, hEmpty⟩
    have hv' : true = v := hv
    subst hv'
    exact hEmpty 0 () trivial rfl
  · exact ⟨false, rfl, fun t x _ hx => Bool.noConfusion hx⟩
  -- (5) emptyStartEverywhere
  · intro _ _ _ _; trivial
  · rintro w ⟨v, _, hEmpty⟩
    exact hEmpty 1 () trivial (Nat.le_refl 1)
  · intro hInert
    refine hInert true 0 1 Nat.zero_lt_one ?_ () trivial (Nat.le_refl 1)
    intro x _ hx
    exact Nat.not_succ_le_zero 0 hx
  -- (6) exogenous
  · intro v x s t hx hst hxs hxt
    have hx' : x = true := hx
    subst hx'
    refine ⟨false, ⟨rfl, rfl⟩, Or.inl ⟨hxt.1, Or.inl rfl⟩⟩
  · intro v s
    exact TruthCore.Results.Causality.GroundedBeginnings.wfFalseTrue
      fun y x hr => ⟨hr.2.2.1, hr.2.2.2⟩
  · intro hLasting
    obtain ⟨y, hy, hg, _⟩ := hLasting true true 0 1 rfl Nat.zero_lt_one
      (fun hp => by
        rcases hp.2 with h1 | h1
        · exact Bool.noConfusion h1
        · exact absurd h1 (by decide))
      ⟨rfl, Or.inr rfl⟩
    have hy' : y = true := hy
    rw [hg.1] at hy'
    exact Bool.noConfusion hy'
  · intro x hx hp
    have hx' : x = true := hx
    subst hx'
    rcases hp.2 with h1 | h1
    · exact Bool.noConfusion h1
    · exact absurd h1 (by decide)
  · exact ⟨rfl, Or.inl rfl⟩
  · intro v c t hp; exact hp.1
  · intro hInert
    refine hInert true 0 1 Nat.zero_lt_one ?_ true rfl ⟨rfl, Or.inr rfl⟩
    intro x hx hp
    have hx' : x = true := hx
    subst hx'
    rcases hp.2 with h1 | h1
    · exact Bool.noConfusion h1
    · exact absurd h1 (by decide)
  -- (7) exNihilo: an empty complete history is accessible from `true`
  · refine ⟨false, trivial, fun t x _ hx => ?_⟩
    exact Bool.noConfusion hx.1
  -- (8) rooted without grounds: inert emptiness without lasting concrete grounds
  · intro hLasting
    obtain ⟨_, _, hg, _⟩ := hLasting true true 0 1 trivial Nat.zero_lt_one
      (fun hp => by
        rcases hp with h1 | ⟨_, h1⟩
        · exact Bool.noConfusion h1
        · exact absurd h1 (by decide))
      (Or.inr ⟨rfl, rfl⟩)
    exact hg

end TruthCore.Results.Causality.EmptyMomentEmptyHistory
