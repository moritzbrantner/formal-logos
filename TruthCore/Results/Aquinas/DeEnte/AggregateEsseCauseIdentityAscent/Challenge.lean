import TruthCore.Results.Aquinas.DeEnte.AggregateEsseCause.Solution
import TruthCore.Causality.SourceScopedAscent

/-! Weak-premise sibling of the totality-cause maximum principle (#1517, #1519):
causal ascent restricted to identity bearers (`IdentityCauseAscent`). -/

namespace TruthCore.Results.Aquinas.DeEnte.AggregateEsseCauseIdentityAscent

open TruthCore.Latin.Aquinas.DeEnte
open TruthCore.Latin.Aquinas.DeEnte.ClosedEsseSource
open TruthCore.Latin.Aquinas.DeEnte.AggregateEsseCause
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4
open TruthCore.Latin.Aquinas.SummaTheologiae (MaximumInBeingCausesAllBeingsReading)
open TruthCore.Causality.SourceScopedAscent (IdentityCauseAscent)
open TruthCore.Results.Aquinas.DeEnte.AggregateEsseCause (receivedOf')
open TruthCore.Logic (ExcludedMiddle)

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
  sorry

end TruthCore.Results.Aquinas.DeEnte.AggregateEsseCauseIdentityAscent

