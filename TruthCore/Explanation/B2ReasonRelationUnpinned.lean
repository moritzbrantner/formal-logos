module

public import TruthCore.Results.Explanation.BruteContingencyParity.Solution
public import TruthCore.Results.Explanation.ExternalExistenceReason.Solution

/-!
# The reason relation of the B2 reason routes is unpinned in Lean (#2232)

Analyst boundary lemmas, attribution deferred. The two reason routes to B2
(`ContingentHasDistinctEsseCause`), results 7bf9cb77
(`BruteContingencyParity.esseCauseFromExistenceReasons`) and 093cc339
(`ExternalExistenceReason.distinctCause`), take the #312 reason relation
`ex` as a free parameter. With `ex` existentially closed, each premise bundle
holds exactly when B2 holds, and this stays so when the #312 soundness
condition (`ExistencePSR.Sound`: only existence facts true at the world are
explained) is added to the bundle. The witness reads "a reason why `x` exists
at `v`" as "a distinct cause of `x`'s esse, with `x` existing at `v`".

These lemmas are not `restates_conclusion` certificates (#2190). The marker
needs the witness to be an intended model of the parameter's recorded meaning.
Here the parameter is the substantive middle term of the route ("a reason
by another, distinct from `x`"), and the witness `B := C` defines it as B2's
own predicate: a token is admitted exactly when its source is a distinct
esse-cause. That makes the open bridges BX1 and BX2 (statements 6c6191dc,
0e44041e; argument a8823bd2 records a rival with non-causal reasons for
contingent existence as denying them) true by definition. So the witness is
licensed by B2, not by the reason relation's recorded meaning, and under that
meaning the premises still add the bridges.
It is the syllogism collapse that docs/corpus-model.md ("Results that restate
their conclusion") excludes, as for 7464d5a7 (`defectsRepresentationIff`).
The records on the reason relation are permissive context only: DEF d513fb8a
lets `Model.explains` stipulate which tokens explain which existence facts
and leaves the relation of reasons to causes open; 608a262d ("a reason token
need not be a cause") and BX2 ("does not say that every cause is a reason")
likewise forbid nothing here.

What the lemmas do show: Lean fixes nothing about `ex` beyond its type, and
the #312 soundness condition does not fix it either. So the routes' formal
derivations add content only relative to the intended reading of "reason". A
route's warrant for B2 is the warrant for the local existence PSR (608a262d)
and the bridges BX1/BX2 (or the availability premise 6bac95a7 and BX2) under
that reading. No Lean constraint separates the intended relation from distinct
esse-causation.
-/

@[expose] public section

namespace TruthCore.Explanation.B2ReasonRelationUnpinned

open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Causality.FirstMoverNecessity (ContingentHasDistinctEsseCause)
open TruthCore.Explanation.ExistencePSR (Reason ExistenceFact Sound)
open TruthCore.Explanation.BruteContingencyParity
open TruthCore.Explanation.FoundationalExistenceApplications (SomeExternalReasonAvailable)

variable {W B T R : Type}

/-- The collapsing reason relation: at `v`, a circumstance `y` is a reason why
`x` exists exactly when `x` exists at `v`, `y ≠ x` and `y` causes `x`'s esse.
There are no intrinsic reasons. -/
def causalEx (F : CausalityFrame W B T R) : W → Reason B → ExistenceFact B → Prop
  | v, .circumstance y, .fact x => F.history.ontic.ExistsAt v x ∧ y ≠ x ∧ F.CausesIn y x F.esse
  | _, .intrinsic _, _ => False

/-- The collapsing relation meets the #312 soundness condition. -/
theorem causalEx_sound (F : CausalityFrame W B T R) : Sound (reasonModel F (causalEx F)) := by
  intro v x r hr
  cases r with
  | intrinsic z => exact hr.elim
  | circumstance y => exact hr.1

/-- Under B2 the collapsing relation satisfies the local existence PSR. -/
theorem causalEx_psr (F : CausalityFrame W B T R) (w : W)
    (hB : ContingentHasDistinctEsseCause F w) :
    NoBruteContingentExistenceAt (reasonModel F (causalEx F)) w := by
  intro x hx
  obtain ⟨c, hne, hc⟩ := hB x hx
  exact ⟨.circumstance c, hx.1, hne, hc⟩

/-- The collapsing relation satisfies BX2 by construction. -/
theorem causalEx_bx2 (F : CausalityFrame W B T R) (w : W) :
    ExistenceReasonSourceCausesEsse F (reasonModel F (causalEx F)) w := by
  intro x r _ hr _
  cases r with
  | intrinsic z => exact hr.elim
  | circumstance y => exact hr.2.2

/-- 7bf9cb77: with the reason relation existentially closed, the bundle (local
existence PSR, BX1, BX2), even with #312 soundness added, holds exactly when B2
holds. The forward direction is the registered theorem. -/
theorem b2_iff (F : CausalityFrame W B T R) (w : W) :
    (∃ ex : W → Reason B → ExistenceFact B → Prop,
      Sound (reasonModel F ex) ∧
      NoBruteContingentExistenceAt (reasonModel F ex) w ∧
      ContingentExistenceNotSelfExplained (reasonModel F ex) w ∧
      ExistenceReasonSourceCausesEsse F (reasonModel F ex) w) ↔
    ContingentHasDistinctEsseCause F w := by
  constructor
  · rintro ⟨ex, _, h1, h2, h3⟩
    exact TruthCore.Results.Explanation.BruteContingencyParity.esseCauseFromExistenceReasons
      F ex w h1 h2 h3
  · intro hB
    refine ⟨causalEx F, causalEx_sound F, causalEx_psr F w hB, ?_, causalEx_bx2 F w⟩
    intro x r _ hr
    cases r with
    | intrinsic z => exact hr.elim
    | circumstance y => exact hr.2.1

/-- 093cc339: the same with the availability premise in place of BX1. -/
theorem external_iff (F : CausalityFrame W B T R) (w : W) :
    (∃ ex : W → Reason B → ExistenceFact B → Prop,
      Sound (reasonModel F ex) ∧
      NoBruteContingentExistenceAt (reasonModel F ex) w ∧
      SomeExternalReasonAvailable (reasonModel F ex) w ∧
      ExistenceReasonSourceCausesEsse F (reasonModel F ex) w) ↔
    ContingentHasDistinctEsseCause F w := by
  constructor
  · rintro ⟨ex, _, h1, h2, h3⟩
    exact TruthCore.Results.Explanation.ExternalExistenceReason.distinctCause F ex w h1 h2 h3
  · intro hB
    refine ⟨causalEx F, causalEx_sound F, causalEx_psr F w hB, ?_, causalEx_bx2 F w⟩
    intro x _ ⟨r, hr⟩
    refine ⟨r, hr, ?_⟩
    cases r with
    | intrinsic z => exact hr.elim
    | circumstance y => exact hr.2.1

end TruthCore.Explanation.B2ReasonRelationUnpinned
