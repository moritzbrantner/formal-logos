module

public import TruthCore.Results.Aquinas.DeEnte.AggregateEsseCause.Solution
public import TruthCore.Causality.SourceScopedAscent

/-! Weak-premise sibling of the totality-cause maximum principle (#1517, #1519):
causal ascent restricted to identity bearers (`IdentityCauseAscent`). -/

@[expose] public section

namespace TruthCore.Results.Aquinas.DeEnte.AggregateEsseCauseIdentityAscent

open TruthCore.Latin.Aquinas.DeEnte
open TruthCore.Latin.Aquinas.DeEnte.ClosedEsseSource
open TruthCore.Latin.Aquinas.DeEnte.AggregateEsseCause
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4
open TruthCore.Latin.Aquinas.SummaTheologiae (MaximumInBeingCausesAllBeingsReading)
open TruthCore.Causality.SourceScopedAscent (IdentityCauseAscent)
open TruthCore.Results.Aquinas.DeEnte.AggregateEsseCause (receivedOf')
open TruthCore.Logic (ExcludedMiddle)

variable {B P R : Type}

/-- Weak-premise sibling (#1517) of `AggregateEsseCause.maximalCausesOfCommon`: the
ascent hypothesis is `IdentityCauseAscent` (8176a284), the restriction of
`CauseOfBeingIsMoreInBeing` (cffad050) to actual causes whose esse is their essence.
The original applies the ascent only to the common uncaused cause `e` and a
maximum `m`; `e` and `m` are actual and `identity` gives `e`'s esse–essence
identity, so the proof is the original one with those three arguments added.
Original docstring: The common uncaused cause, distinct-esse coverage, identity uniqueness,
causal ascent at esse and excluded middle give the fixed-esse maximum
principle consumed by the GOD_4 existence bundle. Unlike
`MaximalFromEsseSource.maximalCauses`, no CCR, population or esse-cause
composition premise is used: the common cause already causes every received
bearer, and uniqueness shows every other actual bearer is received. -/
theorem maximalCausesOfCommonFromIdentityAscent (p : Profile B P R) (MoreIn : R → B → B → Prop)
    (hCommon : CommonUncausedCauseOfReceived p)
    (hOther : DistinctEsseHasOtherActualCause p)
    (hOne : AtMostOneEsseIsEssence p)
    (hAscent : IdentityCauseAscent p MoreIn)
    (hEM : ExcludedMiddle) :
    MaximumInBeingCausesAllBeingsReading p.InAct MoreIn p.CausesIn p.esse := by
  -- An uncaused actual bearer has esse equal to essence.
  have identity : ∀ x, p.InAct x p.esse → (∀ c, ¬ ActualEsseCause p c x) →
      p.esseOf x = p.essenceOf x := by
    intro x hx hu
    rcases hEM (p.esseOf x = p.essenceOf x) with h | h
    · exact h
    · obtain ⟨c, hcx, hc, hcause⟩ := hOther x ⟨hx, h⟩
      exact (hu c ⟨hcx, hc, hx, hcause⟩).elim
  intro m hm x hxm hx
  rcases hEM (∃ y, ReceivedActual p y) with hRec | hNone
  · obtain ⟨e, he, hu, hall⟩ := hCommon hRec
    -- Every actual bearer other than e is received.
    have hRecv : ∀ y, p.InAct y p.esse → y ≠ e → ReceivedActual p y := by
      intro y hy hye
      refine ⟨hy, fun hyu => hye ?_⟩
      exact hOne y e hy he (identity y hy hyu) (identity e he hu)
    have hme : m = e := by
      rcases hEM (m = e) with h | hne
      · exact h
      · exact (hm.2 e (hAscent e m he hm.1 (identity e he hu) (fun h => hne h.symm)
          (hall m (hRecv m hm.1 hne)).2.2.2)).elim
    subst hme
    exact (hall x (hRecv x hx hxm)).2.2.2
  · -- Nothing is received, so every actual bearer is an identity bearer.
    have unc : ∀ y, p.InAct y p.esse → ∀ c, ¬ ActualEsseCause p c y :=
      fun y hy c hc => hNone ⟨y, receivedOf' p hc⟩
    exact (hxm (hOne x m hx hm.1 (identity x hx (unc x hx))
      (identity m hm.1 (unc m hm.1)))).elim

end TruthCore.Results.Aquinas.DeEnte.AggregateEsseCauseIdentityAscent
