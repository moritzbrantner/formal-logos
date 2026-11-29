module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.WellFounded
public import TruthCore.Modal.CounterfactualSelection
public import TruthCore.Modal.RetainedDuty

/-! Finite conditional-deontic core for #2060 (analyst formulation; attribution
deferred). Dyadic obligation `COught I w C A`, read O(A | C), holds when every
C-world selected as most ideal by the supplied standard `I` at `w` is an A-world.

The truth clause is the extensional clause of `CounterfactualSelection.Would`,
reused, not restated; what differs is the selector. `Ideality` is a separate
structure, so a closeness selector serves as an ideality standard only through
an explicit construction, never by type alone, and a rank in `ordering` is an
ideality grade (lower is more ideal), not similarity to
the evaluation world. Nothing here says which standard, if any, is the moral one.

Conventions are explicit parameters, never silent: the vacuous clause for
empty selection (`COught`) against the existential-import variant
(`COughtDefined`); nonempty selection for nonempty contexts (`Nonempty`); and
conflict-freedom, which follows from nonemptiness rather than being imposed.

Two profiles are compared: a bare selection function (`Ideality` with only the
listed conditions) and an ordering profile (`ordering rank`, best C-worlds under
a supplied rank). The monadic standard reduction O(A | C) := O(C → A) over one
ideal frame is `reduction`; it reuses `accessibleSelection`.

Separate normative notions (`NormProfile`): source-relative pro tanto
favouring, all-things-considered conditional obligation, a primitive authority
flag for the all-things-considered standard, and actual duty, which is the
all-things-considered obligation in the evaluation world's settled circumstances.
No field is defined from another, and no detachment rule links contexts. -/

@[expose] public section

namespace TruthCore.Modal.DyadicDeontic

open CounterfactualSelection DeonticFutureBoundary

universe u

/-- Ideality standard: for each evaluation world and context, the context-worlds
that are most ideal by one supplied normative standard. Primitive input; not
closeness, not feasibility, not what actually happens. -/
structure Ideality (W : Type u) where
  select : Selector W

variable {W : Type u}

/-- CONDITIONAL_OBLIGATION_1, O(A | C), vacuous convention: every selected ideal
C-world is an A-world. With nothing selected it holds of every A. -/
def COught (I : Ideality W) (w : W) (C A : Set W) : Prop := Would I.select w C A

/-- CONDITIONAL_OBLIGATION_2, existential-import convention: some ideal C-world is
selected and every selected one is an A-world. Undefined-as-false on empty selection. -/
def COughtDefined (I : Ideality W) (w : W) (C A : Set W) : Prop :=
  HasSelection I.select w C ∧ COught I w C A

/-- CONDITIONAL_PERMISSION_1, dual weak permission P(A | C) := ¬ O(¬A | C). -/
def CPerm (I : Ideality W) (w : W) (C A : Set W) : Prop := ¬ COught I w C Aᶜ

/-- CONDITIONAL_PERMISSION_2, free-choice permission for "A or B": each disjunct
separately permitted.
A separate notion, not the dual permission of the disjunction. -/
def FreeChoice (I : Ideality W) (w : W) (C A B : Set W) : Prop :=
  CPerm I w C A ∧ CPerm I w C B

/-- CONDITIONAL_OBLIGATION_7, exceptionless: it survives every further circumstance
consistent with the context. Strictly stronger than `COught` (controls). -/
def Exceptionless (I : Ideality W) (w : W) (C A : Set W) : Prop :=
  ∀ D : Set W, (C ∩ D).Nonempty → COught I w (C ∩ D) A

/-- Success convention: selected C-worlds are C-worlds. -/
def Successful (I : Ideality W) : Prop := Success I.select

/-- Nonempty convention: every nonempty context has some selected ideal world. -/
def NonemptySel (I : Ideality W) : Prop :=
  ∀ w C, (C : Set W).Nonempty → HasSelection I.select w C

/-- Choice coherence of the ordering profile (Åqvist's Sp shape): if some ideal
C-world is a D-world, ideal (C ∩ D)-worlds are ideal C-worlds. -/
def ChoiceCoherent (I : Ideality W) : Prop :=
  ∀ w (C D : Set W), (I.select w C ∩ D).Nonempty → I.select w (C ∩ D) ⊆ I.select w C

/-- Best C-worlds under an ideality rank (lower is more ideal). -/
def bestIn {R : Type*} [Preorder R] (rank : W → R) (C : Set W) : Set W :=
  {v | v ∈ C ∧ ∀ u ∈ C, rank v ≤ rank u}

/-- Ordering profile: a world-independent ideality rank. -/
def ordering {R : Type*} [Preorder R] (rank : W → R) : Ideality W :=
  ⟨fun _ C => bestIn rank C⟩

/-- Standard monadic reduction over one ideal frame: O(A | C) := O(C → A). -/
def reduction (ideal : Frame W) : Ideality W := ⟨accessibleSelection ideal⟩

/-- The frame of ideal C-worlds, so the monadic `Ought`/`Can` laws apply. -/
def contextFrame (I : Ideality W) (C : Set W) : Frame W :=
  ⟨fun w v => v ∈ I.select w C⟩

/-- Separate normative notions over one carrier. `source i` is the standard of
one pro tanto consideration; `atc` the all-things-considered standard;
`authoritative` a primitive flag that the atc standard binds (no theorem infers
it from a ranking); `circumstances w` the settled circumstances at `w`;
`feasible` the agent's available continuations. No field constrains another. -/
structure NormProfile (W : Type u) (ι : Type) where
  source : ι → Ideality W
  atc : Ideality W
  authoritative : Prop
  circumstances : W → Set W
  feasible : Frame W

/-- CONDITIONAL_OBLIGATION_3, pro tanto: some consideration's own standard favours A
in context C. -/
def ProTanto {ι : Type} (N : NormProfile W ι) (w : W) (C A : Set W) : Prop :=
  ∃ i, COught (N.source i) w C A

/-- CONDITIONAL_OBLIGATION_4: all-things-considered conditional obligation O(A | C). -/
def AllThings {ι : Type} (N : NormProfile W ι) (w : W) (C A : Set W) : Prop :=
  COught N.atc w C A

/-- CONDITIONAL_OBLIGATION_5: atc obligation together with the authority flag. -/
def Binding {ι : Type} (N : NormProfile W ι) (w : W) (C A : Set W) : Prop :=
  N.authoritative ∧ AllThings N w C A

/-- CONDITIONAL_OBLIGATION_6, actual duty: atc obligation in the settled circumstances
at `w`. -/
def ActualDuty {ι : Type} (N : NormProfile W ι) (w : W) (A : Set W) : Prop :=
  AllThings N w (N.circumstances w) A

/-! ## Finite Chisholm model: go (to help) and tell (that one comes). -/

/-- Worlds: (go, tell). -/
abbrev CW := Bool × Bool
def go : Set CW := {v | v.1 = true}
def tell : Set CW := {v | v.2 = true}

/-- Ideality grade: going and telling best; not going and not telling next. -/
def chisRank : CW → ℕ
  | (true, true) => 0
  | (false, false) => 1
  | (false, true) => 2
  | (true, false) => 3

def chis : Ideality CW := ordering chisRank
/-- The actual world: no going, but telling. -/
def chisActual : CW := (false, true)

open Classical in
/-- A successful, nonempty but choice-incoherent bare selection function: it
selects (go, tell) overall but (go, ¬tell) among go-worlds. -/
noncomputable def incoherent : Ideality CW :=
  ⟨fun _ C v => v ∈ C ∧
    (if (true, false) ∈ C ∧ (true, true) ∈ C ∧ (false, false) ∉ C ∧ (false, true) ∉ C
      then v = (true, false)
      else ∀ u ∈ C, chisRank v ≤ chisRank u)⟩

/-! ## Separation of normative notions on the Chisholm carrier. -/

/-- Two pro tanto considerations: one favours going, one favours staying. -/
def stayRank : CW → ℕ
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 3

def chisNorms : NormProfile CW Bool where
  source b := if b then chis else ordering stayRank
  atc := chis
  authoritative := False
  circumstances _ := goᶜ
  feasible := ⟨fun _ _ => True⟩

/-! ## Retained-duty hard case: returned original, compensated. -/

/-- Worlds: (returned, compensated). -/
abbrev RW := Bool × Bool
def returned : Set RW := {v | v.1 = true}
def compensated : Set RW := {v | v.2 = true}

/-- Return of the original best; compensation only as repair after non-return. -/
def retRank : RW → ℕ
  | (true, false) => 0
  | (true, true) => 1
  | (false, true) => 2
  | (false, false) => 3

/-- After the crash, return is settled as not happening and infeasible;
compensation remains feasible. The actual world: neither return nor compensation. -/
def retNorms : NormProfile RW Unit where
  source _ := ordering retRank
  atc := ordering retRank
  authoritative := False
  circumstances _ := returnedᶜ
  feasible := ⟨fun _ v => v.1 = false⟩
def retActual : RW := (false, false)

/-- Explicit applicability conditions for reading the destroyed-original case
(#1035 `RetainedDuty.crash`) in a dyadic profile. Each is a separate input. -/
structure RetainedApplicability {ι : Type} (N : NormProfile W ι) (actual : W)
    (ret comp : Set W) : Prop where
  /-- The atc standard selects only context-worlds. -/
  success : Successful N.atc
  /-- Primary duty in the unrestricted context: O(return | ⊤). -/
  primary : AllThings N actual Set.univ ret
  /-- Contrary-to-duty repair: O(compensate | ¬return). -/
  repair : AllThings N actual retᶜ comp
  /-- The settled circumstances are exactly non-return. -/
  settled : N.circumstances actual = retᶜ
  /-- Return is not among the feasible continuations. -/
  lost : ∀ v, N.feasible.access actual v → v ∉ ret
  /-- Some ideal non-return world is feasible. -/
  repairFeasible : ∃ v ∈ N.atc.select actual retᶜ, N.feasible.access actual v

/-- Read the case's stage-indexed `duty` from a dyadic profile. Before the
crash both readings use the unrestricted context. After it, `ideal = true` keeps
the unrestricted-context atc reading (CONDITIONAL_OBLIGATION_4) and `ideal = false` uses
actual duty in the settled circumstances (CONDITIONAL_OBLIGATION_6). The two are distinct
senses; neither redefines `RetainedDuty.Case.duty`, which stays primitive there.
Under `ideal = true` the before and after duties are the identical proposition
(same world, unrestricted context), so `Retention` holds by construction: the
CONDITIONAL_OBLIGATION_4 reading cannot register the loss event, and its
persistence is stipulated, not derived. Ability here is the case's stage-indexed
`able` (#1035), not the profile's `feasible` continuation frame. -/
def readCase (ideal : Bool) : RetainedDuty.Case where
  duty t a := match t, a with
    | .before, .originalReturn => AllThings retNorms retActual Set.univ returned
    | .after, .originalReturn =>
        if ideal then AllThings retNorms retActual Set.univ returned
        else ActualDuty retNorms retActual returned
    | .after, .compensation =>
        if ideal then AllThings retNorms retActual Set.univ compensated
        else ActualDuty retNorms retActual compensated
    | _, _ => False
  able := RetainedDuty.crash.able
  fulfilled := RetainedDuty.crash.fulfilled
  responsible := RetainedDuty.crash.responsible

/-! ## Exception test for the contrary-assertion norm. -/

/-- Worlds: (contrary assent, beneficial further end, asserts). -/
abbrev VW := Bool × Bool × Bool
def contrary : Set VW := {v | v.1 = true}
def benefit : Set VW := {v | v.2.1 = true}
def asserts : Set VW := {v | v.2.2 = true}

/-- A defeasible standard: among contrary-assent worlds, not asserting is best,
but among contrary-assent worlds with a beneficial end, asserting is best. -/
def exceptionRank : VW → ℕ
  | (true, false, false) => 1
  | (true, true, true) => 2
  | (true, true, false) => 3
  | (true, false, true) => 5
  | (false, _, _) => 0

def exceptionStd : Ideality VW := ordering exceptionRank

/-- Non-necessity witness for Sp: not asserting is best among contrary-assent
worlds and also among contrary-assent worlds with a beneficial end, although
no best contrary-assent world has the beneficial end. -/
def altRank : VW → ℕ
  | (true, false, false) => 1
  | (true, true, false) => 2
  | (true, true, true) => 3
  | (true, false, true) => 5
  | (false, _, _) => 0

def altStd : Ideality VW := ordering altRank

/-! ## Certificates. -/

/-- General laws of the core, each quantified over every carrier. -/
def CoreLaws : Prop :=
  -- ordinary obligation is the trivial-context special case of the reduction
  (∀ (W : Type) (i : Frame W) w (A : Set W),
    COught (reduction i) w Set.univ A ↔ Ought i w (· ∈ A)) ∧
  -- the reduction is strict implication under the ideal frame
  (∀ (W : Type) (i : Frame W) w (C A : Set W),
    COught (reduction i) w C A ↔ Ought i w (fun v => v ∈ C → v ∈ A)) ∧
  -- the reduction validates strengthening, hence every norm is exceptionless
  (∀ (W : Type) (i : Frame W) w (C A : Set W),
    COught (reduction i) w C A → Exceptionless (reduction i) w C A) ∧
  -- and it trivialises contrary-to-duty obligations
  (∀ (W : Type) (i : Frame W) w (A B : Set W),
    COught (reduction i) w Set.univ A → COught (reduction i) w Aᶜ B) ∧
  -- fixed-context conjunction and consequent weakening
  (∀ (W : Type) (I : Ideality W) w (C A B : Set W),
    COught I w C (A ∩ B) ↔ COught I w C A ∧ COught I w C B) ∧
  (∀ (W : Type) (I : Ideality W) w (C A B : Set W),
    COught I w C A → A ⊆ B → COught I w C B) ∧
  -- no conflict at a context with nonempty selection
  (∀ (W : Type) (I : Ideality W) w (C A : Set W),
    HasSelection I.select w C → COught I w C A → ¬ COught I w C Aᶜ) ∧
  -- empty selection: every obligation, no permission, no defined obligation
  (∀ (W : Type) (I : Ideality W) w (C : Set W), ¬ HasSelection I.select w C →
    ∀ A, COught I w C A ∧ ¬ CPerm I w C A ∧ ¬ COughtDefined I w C A) ∧
  -- dual permission is some selected A-world
  (∀ (W : Type) (I : Ideality W) w (C A : Set W),
    CPerm I w C A ↔ ∃ v ∈ I.select w C, v ∈ A) ∧
  -- conditional ought-implies-can exactly at ideal/feasible overlap
  (∀ (W : Type) (I : Ideality W) (avail : Frame W) w (C : Set W),
    (∀ A : Set W, COught I w C A → Can avail w (· ∈ A)) ↔
      ∃ v ∈ I.select w C, avail.access w v) ∧
  -- the ordering profile: same order-theoretic clause as least selection
  (∀ (W : Type) (R : Type) [Preorder R] (rank : W → R) w (C : Set W),
    (ordering rank).select w C = leastSelection (fun _ => rank) w C) ∧
  -- it is successful and choice coherent, for every preorder
  (∀ (W : Type) (R : Type) [Preorder R] (rank : W → R),
    Successful (ordering rank) ∧ ChoiceCoherent (ordering rank)) ∧
  -- choice coherence gives restricted strengthening (Sp)
  (∀ (W : Type) (I : Ideality W) w (C D A : Set W), ChoiceCoherent I →
    COught I w C A → CPerm I w C D → COught I w (C ∩ D) A) ∧
  -- natural-number ranks satisfy the limit assumption
  (∀ (W : Type) (rank : W → ℕ), NonemptySel (ordering rank)) ∧
  -- exceptionless implies plain obligation at a nonempty context
  (∀ (W : Type) (I : Ideality W) w (C A : Set W), C.Nonempty →
    Exceptionless I w C A → COught I w C A)

/-- Finite controls: profile comparison, strengthening, Chisholm, permission and
free choice, limit failure, and separation of the normative notions. -/
def Controls : Prop :=
  -- ordering profile vs bare selection: both successful and nonempty here,
  -- only the ordering is choice coherent; Sp fails for the bare selection
  (Successful incoherent ∧ NonemptySel incoherent ∧ ¬ ChoiceCoherent incoherent ∧
    COught incoherent chisActual Set.univ tell ∧ CPerm incoherent chisActual Set.univ go ∧
    ¬ COught incoherent chisActual (Set.univ ∩ go) tell) ∧
  -- strengthening the antecedent fails in the ordering profile
  (COught chis chisActual Set.univ tell ∧ ¬ COught chis chisActual (Set.univ ∩ goᶜ) tell) ∧
  -- Chisholm: consistent dyadic model, nondegenerate at both contexts
  (COught chis chisActual Set.univ go ∧ COught chis chisActual go tell ∧
    COught chis chisActual goᶜ tellᶜ ∧ chisActual ∉ go ∧
    ¬ COught chis chisActual Set.univ ∅ ∧ ¬ COught chis chisActual goᶜ ∅ ∧
    ¬ COught chis chisActual goᶜ tell) ∧
  -- Chisholm: the monadic rendering with factual detachment has no serial model
  (∀ (W : Type) (i : Frame W) (w : W) (g t : W → Prop), Serial i →
    ¬ (Ought i w g ∧ Ought i w (fun v => g v → t v) ∧
      (¬ g w → Ought i w (fun v => ¬ t v)) ∧ ¬ g w)) ∧
  -- Ross weakening holds; dual permission of a disjunction is not free choice
  (COught chis chisActual Set.univ (go ∪ goᶜ ∩ tellᶜ) ∧
    CPerm chis chisActual Set.univ (tell ∪ goᶜ) ∧
    ¬ FreeChoice chis chisActual Set.univ tell goᶜ) ∧
  -- an integer rank fails the limit assumption: vacuous obligation of ∅
  (¬ HasSelection (ordering (fun z : ℤ => z)).select 0 Set.univ ∧
    COught (ordering (fun z : ℤ => z)) 0 Set.univ ∅) ∧
  -- pro tanto conflict without atc conflict; atc without authority; no
  -- detachment of the unrestricted-context ought into the actual circumstances
  (ProTanto chisNorms chisActual Set.univ go ∧ ProTanto chisNorms chisActual Set.univ goᶜ ∧
    AllThings chisNorms chisActual Set.univ go ∧
    ¬ AllThings chisNorms chisActual Set.univ goᶜ ∧
    ¬ Binding chisNorms chisActual Set.univ go ∧
    AllThings chisNorms chisActual Set.univ tell ∧
    ActualDuty chisNorms chisActual tellᶜ ∧ ¬ ActualDuty chisNorms chisActual tell)

/-- Retained-duty application: under the explicit applicability conditions the
unrestricted-context duty to return persists without ought-implies-can, while
actual duty is compensation and is feasible. The witness profile meets the
conditions, its actual world fulfils neither ideal, and the two `readCase`
readings reproduce the #1035 tension for each single sense. In the general
clause the first two conjuncts restate the conditions `primary` and `lost`;
derived are actual duty to compensate (by `settled`), feasible compensation (by
`repairFeasible`) and no actual duty to return (by `success` and
`repairFeasible`). The CONDITIONAL_OBLIGATION_4 to _6 step at the settled
circumstances is the derived bridge of this clause. -/
def RetainedApplication : Prop :=
  (∀ (W : Type) (ι : Type) (N : NormProfile W ι) (actual : W) (ret comp : Set W),
    RetainedApplicability N actual ret comp →
      AllThings N actual Set.univ ret ∧ ¬ Can N.feasible actual (· ∈ ret) ∧
      ActualDuty N actual comp ∧ Can N.feasible actual (· ∈ comp) ∧
      ¬ ActualDuty N actual ret) ∧
  (RetainedApplicability retNorms retActual returned compensated ∧
    retActual ∉ returned ∧ retActual ∉ compensated ∧
    ¬ AllThings retNorms retActual Set.univ compensated) ∧
  (RetainedDuty.PresentDuty (readCase true) ∧ RetainedDuty.PresentInability (readCase true) ∧
    ¬ RetainedDuty.PresentOIC (readCase true) ∧ RetainedDuty.Retention (readCase true)) ∧
  (RetainedDuty.InitialDuty (readCase false) ∧ RetainedDuty.PresentInability (readCase false) ∧
    ¬ RetainedDuty.Retention (readCase false) ∧
    (readCase false).duty .after .compensation ∧
    ¬ (readCase false).able .after .compensation ∧
    RetainedDuty.FutureCan (readCase false) .after .compensation)

/-- Exception boundary for a contrary-assertion prohibition O(¬assert | contrary):
the reduction makes it exceptionless; the ordering profile does not. In the
ordering profile, an ideal contrary-world with the beneficial end is SUFFICIENT
for the prohibition to extend to the beneficial-end context (Sp, by choice
coherence), and NOT NECESSARY: `altStd` extends it with no ideal contrary-world
having the end, because it ranks not asserting best among beneficial-end
contrary-worlds as well. The weakest dyadic reading of robustness against a
beneficial further end is O(¬assert | contrary ∩ benefit); exceptionlessness
is a sufficient strengthening of it. `exceptionStd` falsifies even the weak
reading while keeping the bare prohibition. -/
def ExceptionBoundary : Prop :=
  (∀ (W : Type) (i : Frame W) w (C A : Set W),
    COught (reduction i) w C A → ∀ D, COught (reduction i) w (C ∩ D) A) ∧
  (∀ (W : Type) (R : Type) [Preorder R] (rank : W → R) w (C D A : Set W),
    COught (ordering rank) w C A → CPerm (ordering rank) w C D →
      COught (ordering rank) w (C ∩ D) A) ∧
  (COught exceptionStd (false, false, false) contrary assertsᶜ ∧
    ¬ COught exceptionStd (false, false, false) (contrary ∩ benefit) assertsᶜ ∧
    CPerm exceptionStd (false, false, false) (contrary ∩ benefit) asserts ∧
    ¬ CPerm exceptionStd (false, false, false) contrary benefit ∧
    ¬ Exceptionless exceptionStd (false, false, false) contrary assertsᶜ ∧
    NonemptySel exceptionStd) ∧
  (COught altStd (false, false, false) contrary assertsᶜ ∧
    COught altStd (false, false, false) (contrary ∩ benefit) assertsᶜ ∧
    ¬ CPerm altStd (false, false, false) contrary benefit)

end TruthCore.Modal.DyadicDeontic
