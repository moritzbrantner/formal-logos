module

public import Mathlib.Order.Minimal
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import TruthCore.Explanation.PSRStrength
public import TruthCore.Results.Logic.EpistemicAccuracy.Solution

/-!
# Weight-free Pareto dominance of accounts and inquiry policies (#2315, slice 1)

Analyst formulation; attribution deferred. An account or policy is compared by
a fixed profile of independently interpretable criteria, ordered by an existing
Mathlib preorder (pointwise for `ι → α`, product and `OrderDual` for mixed
directions). `b` *strictly dominates* `a` when `a ≤ b` and not `b ≤ a`: at least
as good on every criterion and not merely as good. No numerical weights, no
universal score and no existence of a best or undominated option is assumed.

The layer separates:

* strict dominance from greatest/best and from undominated (Mathlib `Maximal`),
  with incomparable maximal profiles and an infinite chain with no maximal member;
* warranted explanatory coverage over the existing #755 `Arena` from raw reason
  tokens: a posited reason counts only if it is true, satisfies a supplied
  warrant predicate and, for a contingent explanandum, is not its modal copy
  (the `ReasonIndependent` guard);
* uniform, common-coordinate and some-assessment improvement under uncertainty
  about the assessment, with countermodels to the invalid upgrades;
* abstention: accepting one uncertain proposition is incomparable with
  withholding on expected true and false assertions, while reallocating one
  acceptance to a more probable proposition dominates;
* the weight-free consequence for strictly monotone rankings and its failure for
  merely monotone ones.

Dominance is a comparison of profiles, not truth, rival defeat or an epistemic
reason. `DominanceReasonBridge` names the open passage from dominance to a
comparative reason. No theorem here assumes it. `bridgeBoundary` only shows that
`PreferReason` is a free parameter: the bridge fails for an emptied relation and
holds trivially for the dominance relation itself.

Dominance-order facts that are one-step Mathlib consequences (`orderLaws`,
`strictlyDominates_pi_iff`, `rank_lt_of_dominates`, `dominated_choice_conflicts`)
are transcriptions of Mathlib. The substantive content is the matched-extension
theorem, the assertion identities and the controls.
-/

@[expose] public section

namespace TruthCore.Logic.ParetoDominance

/-! ## Strict dominance on a fixed criteria order -/

section Order

variable {P : Type} [Preorder P]

/-- `b` strictly dominates `a` on the fixed criteria order: `b` is at least as
good as `a`, and `a` is not at least as good as `b`. Equal profiles never
dominate each other, even for distinct underlying accounts. -/
def StrictlyDominates (b a : P) : Prop := a ≤ b ∧ ¬ b ≤ a

/-- Strict dominance is Mathlib's strict order of the preorder. -/
theorem strictlyDominates_iff_lt {a b : P} : StrictlyDominates b a ↔ a < b :=
  lt_iff_le_not_ge.symm

/-- Irreflexivity, asymmetry and transitivity, inherited from `<`. -/
def OrderLaws (P : Type) [Preorder P] : Prop :=
  (∀ a : P, ¬ StrictlyDominates a a) ∧
  (∀ a b : P, StrictlyDominates b a → ¬ StrictlyDominates a b) ∧
  (∀ a b c : P, StrictlyDominates b a → StrictlyDominates c b → StrictlyDominates c a)

theorem orderLaws : OrderLaws P := by
  refine ⟨fun a h => ?_, fun a b h h' => ?_, fun a b c h h' => ?_⟩
  · exact lt_irrefl a (strictlyDominates_iff_lt.mp h)
  · exact lt_asymm (strictlyDominates_iff_lt.mp h) (strictlyDominates_iff_lt.mp h')
  · exact strictlyDominates_iff_lt.mpr
      (lt_trans (strictlyDominates_iff_lt.mp h) (strictlyDominates_iff_lt.mp h'))

/-- A ranking into any preorder that strictly respects the criteria order. -/
def StrictRanking {β : Type} [Preorder β] (f : P → β) : Prop := StrictMono f

/-- Weight-free consequence: every strictly monotone ranking puts a strict
dominator above what it dominates. -/
theorem rank_lt_of_dominates {β : Type} [Preorder β] {f : P → β}
    (hf : StrictRanking f) {a b : P} (h : StrictlyDominates b a) : f a < f b :=
  hf (strictlyDominates_iff_lt.mp h)

/-- Choosing a dominated available option as top-ranked conflicts with an
admitted strictly monotone ranking. Nothing here requires any ranking. -/
theorem dominated_choice_conflicts {β : Type} [Preorder β] {f : P → β}
    (hf : StrictRanking f) (Avail : Set P) {a b : P} (hb : b ∈ Avail)
    (hTop : ∀ c ∈ Avail, f c ≤ f a) (h : StrictlyDominates b a) : False :=
  not_le_of_gt (rank_lt_of_dominates hf h) (hTop b hb)

end Order

/-- Pointwise criteria: strict dominance is weak improvement on every
criterion together with a strict improvement on one (Mathlib `Pi.lt_def`). -/
theorem strictlyDominates_pi_iff {ι : Type} {α : ι → Type} [∀ i, Preorder (α i)]
    {a b : ∀ i, α i} :
    StrictlyDominates b a ↔ (∀ i, a i ≤ b i) ∧ ∃ i, a i < b i :=
  strictlyDominates_iff_lt.trans Pi.lt_def

/-! ## Finite and infinite order controls -/

/-- Two criteria, natural-number scores. -/
abbrev Profile2 := Fin 2 → ℕ

/-- Better on the first criterion only. -/
def first : Profile2 := ![1, 0]
/-- Better on the second criterion only. -/
def second : Profile2 := ![0, 1]

/-- The two-option feasible set. -/
def pair : Set Profile2 := {first, second}

/-- The infinite feasible chain `n ↦ (n, n)`. -/
def chain : Set Profile2 := Set.range fun n : ℕ => fun _ => n

/-- Undominated is not best: two incomparable maximal profiles, no greatest one;
an infinite chain has no maximal member, so a Pareto frontier need not exist; a
merely monotone (constant) ranking ties a strictly dominating pair. -/
def OrderControls : Prop :=
  Maximal (· ∈ pair) first ∧ Maximal (· ∈ pair) second ∧
    ¬ StrictlyDominates first second ∧ ¬ StrictlyDominates second first ∧
    (¬ ∃ g, IsGreatest pair g) ∧
    (∀ p, ¬ Maximal (· ∈ chain) p) ∧
    (Monotone (fun _ : Profile2 => (0 : ℕ)) ∧
      StrictlyDominates (fun _ => 1 : Profile2) (fun _ => 0) ∧
      (fun _ : Profile2 => (0 : ℕ)) (fun _ => 1) = (fun _ : Profile2 => (0 : ℕ)) (fun _ => 0))

theorem orderControls : OrderControls := by
  have hfs : ¬ first ≤ second := fun h => by simpa [first, second] using h 0
  have hsf : ¬ second ≤ first := fun h => by simpa [first, second] using h 1
  have maxFirst : Maximal (· ∈ pair) first := by
    refine ⟨Or.inl rfl, fun y hy hle => ?_⟩
    rcases hy with rfl | rfl
    · exact le_rfl
    · exact (hfs hle).elim
  have maxSecond : Maximal (· ∈ pair) second := by
    refine ⟨Or.inr rfl, fun y hy hle => ?_⟩
    rcases hy with rfl | rfl
    · exact (hsf hle).elim
    · exact le_rfl
  refine ⟨maxFirst, maxSecond, fun h => hsf h.1, fun h => hfs h.1, ?_, ?_, ?_⟩
  · rintro ⟨g, hg, hup⟩
    rcases hg with rfl | rfl
    · exact hsf (hup (Or.inr rfl))
    · exact hfs (hup (Or.inl rfl))
  · rintro p ⟨⟨n, rfl⟩, hmax⟩
    have hle : (fun _ : Fin 2 => n) ≤ fun _ => n + 1 := fun _ => Nat.le_succ n
    exact Nat.not_succ_le_self n (hmax ⟨n + 1, rfl⟩ hle 0)
  · exact ⟨fun _ _ _ => le_rfl, ⟨fun _ => Nat.zero_le 1, fun h => Nat.not_succ_le_zero 0 (h 0)⟩, rfl⟩

/-! ## Uncertainty over assessments -/

section Assessment

variable {S X ι : Type} {α : Type} [Preorder α]

/-- Strict dominance under every admissible assessment. -/
def StrictInEvery (Adm : Set S) (prof : S → X → ι → α) (b a : X) : Prop :=
  ∀ s ∈ Adm, StrictlyDominates (prof s b) (prof s a)

/-- Weak improvement under every assessment, with ONE criterion strictly
improved under every assessment. -/
def CommonStrictCoordinate (Adm : Set S) (prof : S → X → ι → α) (b a : X) : Prop :=
  (∀ s ∈ Adm, prof s a ≤ prof s b) ∧ ∃ i, ∀ s ∈ Adm, prof s a i < prof s b i

/-- Weak improvement under every assessment and strict dominance under some. -/
def WeakUniformSomeStrict (Adm : Set S) (prof : S → X → ι → α) (b a : X) : Prop :=
  (∀ s ∈ Adm, prof s a ≤ prof s b) ∧ ∃ s ∈ Adm, StrictlyDominates (prof s b) (prof s a)

/-- `a` is certified dominated: some feasible option dominates it under every
admissible assessment. -/
def CertifiedDominated (Adm : Set S) (prof : S → X → ι → α) (Feas : Set X) (a : X) : Prop :=
  ∃ b ∈ Feas, StrictInEvery Adm prof b a

/-- `a` is certified undominated: under no admissible assessment does any
feasible option dominate it. -/
def CertifiedUndominated (Adm : Set S) (prof : S → X → ι → α) (Feas : Set X) (a : X) : Prop :=
  ∀ s ∈ Adm, ∀ b ∈ Feas, ¬ StrictlyDominates (prof s b) (prof s a)

theorem strictInEvery_of_common {Adm : Set S} {prof : S → X → ι → α} {a b : X}
    (h : CommonStrictCoordinate Adm prof b a) : StrictInEvery Adm prof b a :=
  fun s hs => strictlyDominates_pi_iff.mpr ⟨h.1 s hs, h.2.choose, h.2.choose_spec s hs⟩

theorem someStrict_of_strictInEvery {Adm : Set S} {prof : S → X → ι → α} {a b : X}
    (hne : Adm.Nonempty) (h : StrictInEvery Adm prof b a) :
    WeakUniformSomeStrict Adm prof b a :=
  ⟨fun s hs => (h s hs).1, hne.choose, hne.choose_spec, h _ hne.choose_spec⟩

end Assessment

/-- Two assessments of two options on two criteria. Option `true` improves
criterion 0 under assessment `false` and criterion 1 under assessment `true`. -/
def splitProf (s x : Bool) : Fin 2 → ℕ :=
  if x then (if s then ![0, 1] else ![1, 0]) else ![0, 0]

/-- Option `true` is weakly better under both assessments but strictly better
only under assessment `false`. -/
def halfProf (s x : Bool) : Fin 2 → ℕ :=
  if x && !s then ![1, 0] else ![0, 0]

/-- Under each assessment a different option dominates `0`. -/
def rotProf (s : Bool) (x : Fin 3) : Fin 1 → ℕ :=
  ![if x = 0 then 0 else if (x = 1) = s then 1 else 0]

/-- Upgrades that fail: some-assessment strictness does not give strictness in
every assessment; strictness in every assessment does not give one common strict
criterion; with no admissible assessment an option vacuously dominates itself
(one instance); and an option can be neither certified dominated (dominated under
every assessment by one feasible option) nor certified undominated (dominated by
no feasible option under any assessment). -/
def AssessmentControls : Prop :=
  (WeakUniformSomeStrict Set.univ halfProf true false ∧
    ¬ StrictInEvery Set.univ halfProf true false) ∧
  (StrictInEvery Set.univ splitProf true false ∧
    ¬ CommonStrictCoordinate Set.univ splitProf true false) ∧
  (StrictInEvery (∅ : Set Bool) splitProf false false) ∧
  (¬ CertifiedDominated Set.univ rotProf Set.univ 0 ∧
    ¬ CertifiedUndominated Set.univ rotProf Set.univ 0)

theorem assessmentControls : AssessmentControls := by
  simp only [AssessmentControls, WeakUniformSomeStrict, StrictInEvery, CommonStrictCoordinate,
    CertifiedDominated, CertifiedUndominated, strictlyDominates_pi_iff, Pi.le_def,
    Set.mem_univ, Set.mem_empty_iff_false, true_and, forall_const, false_imp_iff]
  decide

/-! ## Warranted explanatory coverage over the #755 arena -/

section Coverage

open TruthCore.Explanation.PSRStrength (Arena Access Contingent)

variable {W B F : Type}

/-- `r` is a modal copy of `f` at `a`: true at exactly the same accessible
worlds. A copy redescribes its explanandum; it is not counted as coverage. -/
def CopyOf (A : Arena W B F) (a : W) (r f : F) : Prop :=
  ∀ v, Access A a v → (A.holds v r ↔ A.holds v f)

/-- Account `T` (its posited reason facts) warrantedly explains `q` at `a`: some
posit is true, satisfies `Warranted`, is admitted by the arena as a reason for
`q`, and, if `q` is contingent, is not a modal copy of `q` (the guard of
`PSRStrength.ReasonIndependent`). `Warranted` is a supplied primitive standard of
explanatory warrant, not derived here: raw tokens are excluded only insofar as it
excludes them. -/
def WarrantedExplains (A : Arena W B F) (a : W) (Warranted : F → Prop)
    (T : Set F) (q : F) : Prop :=
  ∃ r ∈ T, Warranted r ∧ A.holds a r ∧ A.explains a r q ∧
    (Contingent A a q → ¬ CopyOf A a r q)

/-- The fixed explananda `Q` that `T` warrantedly explains. -/
def coverage (A : Arena W B F) (a : W) (Warranted : F → Prop) (Q T : Set F) : Set F :=
  {q | q ∈ Q ∧ WarrantedExplains A a Warranted T q}

/-- Live unresolved questions raised by `T`: contingent posits that `T` does not
warrantedly explain, by the same standard as coverage. Only contingent posits
count; necessary posits raise no question here, which is a stipulated stopping
rule, not a judgment that stopping there is acceptable (#746). -/
def unresolved (A : Arena W B F) (a : W) (Warranted : F → Prop) (T : Set F) : Set F :=
  {r | r ∈ T ∧ Contingent A a r ∧ ¬ WarrantedExplains A a Warranted T r}

/-- Posits of `T` lacking the supplied independent support, matched as the same
facts of the arena (identity of facts, not raw premise counts). `Supported` is
separate from the explanatory `Warranted`; an unassessed posit counts as
unsupported here. -/
def unsupported (Supported : F → Prop) (T : Set F) : Set F := {r | r ∈ T ∧ ¬ Supported r}

/-- The three-criterion profile: more coverage, fewer live unresolved questions,
fewer unsupported posits. Reliability, consistency and empirical fit are not
encoded: they are omitted, not held fixed. A false posit adds no coverage, raises
no question and, if supported, is not penalized, so the issue's eligibility
condition is not encoded. -/
def accountProfile (A : Arena W B F) (a : W) (Warranted Supported : F → Prop) (Q T : Set F) :
    Set F × (Set F)ᵒᵈ × (Set F)ᵒᵈ :=
  (coverage A a Warranted Q T, OrderDual.toDual (unresolved A a Warranted T),
    OrderDual.toDual (unsupported Supported T))

/-- Matched extension: if `U` keeps `T`'s posits, adds only supported posits that it
does not leave unresolved, and warrantedly explains a further explanandum, then
`U` strictly dominates `T`. -/
theorem extension_dominates {A : Arena W B F} {a : W} {Warranted Supported : F → Prop}
    {Q T U : Set F} (hsub : T ⊆ U)
    (hNewSupported : ∀ r ∈ U, r ∉ T → Supported r)
    (hNewResolved : ∀ r ∈ U, r ∉ T → r ∉ unresolved A a Warranted U)
    (hGain : ∃ q ∈ coverage A a Warranted Q U, q ∉ coverage A a Warranted Q T) :
    StrictlyDominates (accountProfile A a Warranted Supported Q U)
      (accountProfile A a Warranted Supported Q T) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun hle => ?_⟩
  · rintro q ⟨hq, r, hr, hw⟩
    exact ⟨hq, r, hsub hr, hw⟩
  · show unresolved A a Warranted U ⊆ unresolved A a Warranted T
    rintro r ⟨hrU, hc, hnone⟩
    by_cases hrT : r ∈ T
    · exact ⟨hrT, hc, fun ⟨r', hr', he⟩ => hnone ⟨r', hsub hr', he⟩⟩
    · exact (hNewResolved r hrU hrT ⟨hrU, hc, hnone⟩).elim
  · show unsupported Supported U ⊆ unsupported Supported T
    rintro r ⟨hrU, hw⟩
    by_cases hrT : r ∈ T
    · exact ⟨hrT, hw⟩
    · exact (hw (hNewSupported r hrU hrT)).elim
  · obtain ⟨q, hqU, hqT⟩ := hGain
    exact hqT (hle.1 hqU)

/-- The profile order, criterion by criterion. -/
theorem profile_le_iff {A : Arena W B F} {a : W} {Warranted Supported : F → Prop}
    {Q T U : Set F} :
    accountProfile A a Warranted Supported Q T ≤ accountProfile A a Warranted Supported Q U ↔
      coverage A a Warranted Q T ⊆ coverage A a Warranted Q U ∧
        unresolved A a Warranted U ⊆ unresolved A a Warranted T ∧
          unsupported Supported U ⊆ unsupported Supported T :=
  Iff.rfl

/-- Equal profiles, criterion by criterion. -/
theorem profile_eq_iff {A : Arena W B F} {a : W} {Warranted Supported : F → Prop}
    {Q T U : Set F} :
    accountProfile A a Warranted Supported Q T = accountProfile A a Warranted Supported Q U ↔
      coverage A a Warranted Q T = coverage A a Warranted Q U ∧
        unresolved A a Warranted T = unresolved A a Warranted U ∧
          unsupported Supported T = unsupported Supported U := by
  simp [accountProfile, Prod.ext_iff]

end Coverage

/-! ## A finite explanatory arena with the five controls -/

namespace Arena7

open TruthCore.Explanation.PSRStrength (Arena)

/-- Explananda `q`, `q2`; necessary warranted reasons `n`, `n'` for `q`; a
contingent copy `c` of `q` labelled warranted; a contingent warranted reason `u`
for `q2`; an idle unwarranted necessary posit `z`; and a necessary token `t`
admitted as a reason for every contingent truth but not warranted (a finite
token in the style of #750's `tokenExpand`, added alongside the other reasons).
Every fact is true at the actual world `0`, so no posit is false here and the
gap where false posits go unpenalized is never exercised. -/
inductive Item | q | q2 | n | n' | c | u | z | t
  deriving DecidableEq

open Item

instance : Fintype Item :=
  ⟨{q, q2, n, n', c, u, z, t}, fun x => by cases x <;> decide⟩

/-- World `0` is actual. At the alternatives only the necessary facts `n`, `n'`,
`z`, `t` hold, together with `q2` at world `1` and `u` at world `2`, so `u` is a
contingent reason for `q2` that is not its modal copy, while `c` (true only at
`0`) is a copy of `q`. -/
def holdsB : Fin 3 → Item → Bool
  | 0, _ => true
  | 1, f => f == n || f == n' || f == z || f == t || f == q2
  | 2, f => f == n || f == n' || f == z || f == t || f == u

/-- Admitted reasons, all at the actual world. -/
def explainsB : Fin 3 → Item → Item → Bool
  | 0, r, f => (r == n && f == q) || (r == n' && f == q) || (r == c && f == q) ||
      (r == u && f == q2) || (r == t && (f == q || f == q2 || f == c || f == u))
  | _, _, _ => false

def arena : Arena (Fin 3) Empty Item where
  ontic := ⟨⟨fun _ _ => True⟩, fun _ e => e.elim, fun _ e _ => e.elim⟩
  holds v f := holdsB v f = true
  exist := fun e => e.elim
  explains v r f := explainsB v r f = true
  conjunct := fun _ _ => False

def warranted : Item → Prop := fun f => f ≠ z ∧ f ≠ t

/-- Independent support, here assigned like warrant. -/
def supported : Item → Prop := fun f => f ≠ z ∧ f ≠ t

def Q : Set Item := {q, q2}

/-- The profile of an account in this arena. -/
abbrev prof (T : Set Item) := accountProfile arena 0 warranted supported Q T

end Arena7

open Arena7 Arena7.Item in
/-- Empty theory dominated by one warranted reason; an admitted but unwarranted
token gains no coverage and is dominated (through `unsupported`); a warranted
modal copy gains no coverage and is dominated (through `unresolved`, since it is
contingent and nothing warrantedly explains it); an idle unsupported posit is
dominated; a broader account that raises a new unresolved question is
incomparable; two distinct accounts perform equally and neither dominates. -/
def CoverageControls : Prop :=
  StrictlyDominates (prof {n}) (prof ∅) ∧
  (coverage arena 0 warranted Q {t} = ∅ ∧ StrictlyDominates (prof {n}) (prof {n, t})) ∧
  (coverage arena 0 warranted Q {c} = ∅ ∧ StrictlyDominates (prof {n}) (prof {n, c})) ∧
  StrictlyDominates (prof {n}) (prof {n, z}) ∧
  (¬ prof {n} ≤ prof {n, u} ∧ ¬ prof {n, u} ≤ prof {n}) ∧
  ((({n} : Set Item) ≠ {n'}) ∧ prof {n} = prof {n'} ∧ ¬ StrictlyDominates (prof {n}) (prof {n'}))

set_option synthInstance.maxSize 4096 in
open Arena7 Arena7.Item TruthCore.Explanation.PSRStrength in
theorem coverageControls : CoverageControls := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals try simp only [StrictlyDominates, prof, profile_le_iff, profile_eq_iff]
  all_goals simp only [coverage, unresolved, unsupported, WarrantedExplains, CopyOf, Contingent, Access,
    arena, warranted, supported, Q, Set.subset_def, Set.ext_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_empty_iff_false, ne_eq]
  all_goals decide

/-! ## Abstention and reallocation of acceptances -/

section Assertion

variable {ι : Type} [DecidableEq ι]

/-- Expected number of true assertions when accepting exactly `S`, with
independently assessed probabilities `p`. -/
def expectedTrue (p : ι → ℝ) (S : Finset ι) : ℝ := ∑ i ∈ S, p i

/-- Expected number of false assertions when accepting exactly `S`. -/
def expectedFalse (p : ι → ℝ) (S : Finset ι) : ℝ := ∑ i ∈ S, (1 - p i)

/-- More expected true assertions and fewer expected false ones are better. -/
def assertionProfile (p : ι → ℝ) (S : Finset ι) : ℝ × ℝᵒᵈ :=
  (expectedTrue p S, OrderDual.toDual (expectedFalse p S))

/-- Accepting one more proposition of probability strictly between 0 and 1 is
incomparable with withholding it: both expected counts rise. -/
theorem accept_incomparable (p : ι → ℝ) (S : Finset ι) {i : ι} (hi : i ∉ S)
    (h0 : 0 < p i) (h1 : p i < 1) :
    ¬ assertionProfile p (insert i S) ≤ assertionProfile p S ∧
      ¬ assertionProfile p S ≤ assertionProfile p (insert i S) := by
  have hT : expectedTrue p (insert i S) = p i + expectedTrue p S := Finset.sum_insert hi
  have hF : expectedFalse p (insert i S) = (1 - p i) + expectedFalse p S := Finset.sum_insert hi
  constructor
  · intro h
    have := h.1
    simp only [assertionProfile] at this
    linarith
  · intro h
    have := h.2
    simp only [assertionProfile, OrderDual.toDual_le_toDual] at this
    linarith

/-- Reallocating one acceptance from `i` to a more probable `j` raises expected
true assertions and lowers expected false ones by the same difference, so it
strictly dominates. This compares policies over one shared question set. -/
theorem reallocate_dominates (p : ι → ℝ) (S : Finset ι) {i j : ι} (hi : i ∈ S)
    (hj : j ∉ S) (hlt : p i < p j) :
    StrictlyDominates (assertionProfile p (insert j (S.erase i))) (assertionProfile p S) := by
  have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
  have hT : expectedTrue p (insert j (S.erase i)) = expectedTrue p S + (p j - p i) := by
    unfold expectedTrue
    rw [Finset.sum_insert hj', ← Finset.add_sum_erase S p hi]
    ring
  have hF : expectedFalse p (insert j (S.erase i)) = expectedFalse p S - (p j - p i) := by
    unfold expectedFalse
    rw [Finset.sum_insert hj', ← Finset.add_sum_erase S (fun k => 1 - p k) hi]
    ring
  refine strictlyDominates_iff_lt.mpr (Prod.lt_iff.mpr (Or.inl ⟨?_, ?_⟩))
  · show expectedTrue p S < expectedTrue p (insert j (S.erase i))
    linarith
  · show expectedFalse p (insert j (S.erase i)) ≤ expectedFalse p S
    linarith

end Assertion

open TruthCore.Logic.EpistemicAccuracy in
/-- Robust expected-accuracy comparison (not statewise dominance): for every
probability assessment `q ≥ 7/10`, in particular every `q` in `[7/10, 9/10]`,
credence `4/5` has lower expected squared error than `1/2`, by
`(3/5)q - 39/100 ≥ 3/100`. Reuses the verified regret identity
(`EpistemicAccuracy.regret`). It neither proves the assessment nor mandates
full belief. -/
theorem robust_credence (q : ℝ) (hlo : 7/10 ≤ q) :
    error q (1/2) - error q (4/5) = 3/5 * q - 39/100 ∧
      3/100 ≤ error q (1/2) - error q (4/5) := by
  have h1 := TruthCore.Results.Logic.EpistemicAccuracy.regret q (1/2)
  have h2 := TruthCore.Results.Logic.EpistemicAccuracy.regret q (4/5)
  have hd : error q (1/2) - error q (4/5) = 3/5 * q - 39/100 := by nlinarith
  exact ⟨hd, by linarith⟩

/-- Abstention controls and the robust credence comparison. -/
def AssertionControls : Prop :=
  (¬ assertionProfile (fun _ : Unit => (1/2 : ℝ)) {()} ≤
      assertionProfile (fun _ : Unit => (1/2 : ℝ)) (∅ : Finset Unit) ∧
    ¬ assertionProfile (fun _ : Unit => (1/2 : ℝ)) (∅ : Finset Unit) ≤
      assertionProfile (fun _ : Unit => (1/2 : ℝ)) {()}) ∧
  StrictlyDominates (assertionProfile ![(1/2 : ℝ), 9/10] ({1} : Finset (Fin 2)))
    (assertionProfile ![(1/2 : ℝ), 9/10] ({0} : Finset (Fin 2))) ∧
  (∀ q : ℝ, 7/10 ≤ q → q ≤ 9/10 →
    TruthCore.Logic.EpistemicAccuracy.error q (4/5) <
      TruthCore.Logic.EpistemicAccuracy.error q (1/2))

/-! ## The open bridge to a comparative epistemic reason -/

/-- OPEN bridge, assumed by no theorem: strict dominance among available options
gives a pro tanto comparative reason to prefer the dominator. `PreferReason b a`
is a supplied primitive comparative relation between options; its mapping to an
epistemic reason, and to F6's agent-content `Reason a p`, is part of the open
bridge. -/
def DominanceReasonBridge {X P : Type} [Preorder P] (prof : X → P) (Avail : Set X)
    (PreferReason : X → X → Prop) : Prop :=
  ∀ a ∈ Avail, ∀ b ∈ Avail, StrictlyDominates (prof b) (prof a) → PreferReason b a

open Arena7 Arena7.Item in
/-- `PreferReason` is a free parameter of the bridge. In the finite arena `{n}`
dominates `∅`, so the bridge fails for the emptied relation (a degenerate
witness, not evidence against the bridge) and holds trivially when
`PreferReason` is defined as dominance itself, which would make the bridge true
by definition. Its warrant is the open question. -/
def BridgeBoundary : Prop :=
  StrictlyDominates (prof {n}) (prof ∅) ∧
  ¬ DominanceReasonBridge prof Set.univ (fun _ _ => False) ∧
  DominanceReasonBridge prof Set.univ (fun b a => StrictlyDominates (prof b) (prof a))

theorem assertionControls : AssertionControls := by
  refine ⟨accept_incomparable _ ∅ (Finset.notMem_empty ()) (by norm_num) (by norm_num), ?_,
    fun q hlo _ => by linarith [(robust_credence q hlo).2]⟩
  have h := reallocate_dominates ![(1/2 : ℝ), 9/10] {0} (i := 0) (j := 1)
    (Finset.mem_singleton_self 0) (by decide) (by norm_num)
  simpa using h

open Arena7 Arena7.Item in
theorem bridgeBoundary : BridgeBoundary :=
  ⟨coverageControls.1, fun h => h ∅ trivial {n} trivial coverageControls.1,
    fun _ _ _ _ h => h⟩

open TruthCore.Explanation.PSRStrength (Arena) in
/-- The general laws of the slice, stated for every type, order and arena. -/
def GeneralLaws : Prop :=
  (∀ (P : Type) [Preorder P], OrderLaws P) ∧
  (∀ (ι : Type) (α : ι → Type) [∀ i, Preorder (α i)] (a b : ∀ i, α i),
    StrictlyDominates b a ↔ (∀ i, a i ≤ b i) ∧ ∃ i, a i < b i) ∧
  (∀ (P β : Type) [Preorder P] [Preorder β] (f : P → β) (Avail : Set P) (a b : P),
    StrictRanking f → b ∈ Avail → StrictlyDominates b a →
      f a < f b ∧ ¬ ∀ c ∈ Avail, f c ≤ f a) ∧
  (∀ (S X ι α : Type) [Preorder α] (Adm : Set S) (prof : S → X → ι → α) (a b : X),
    (CommonStrictCoordinate Adm prof b a → StrictInEvery Adm prof b a) ∧
    (Adm.Nonempty → StrictInEvery Adm prof b a → WeakUniformSomeStrict Adm prof b a)) ∧
  (∀ (W B F : Type) (A : Arena W B F) (a : W) (Warranted Supported : F → Prop)
      (Q T U : Set F),
    T ⊆ U → (∀ r ∈ U, r ∉ T → Supported r) →
    (∀ r ∈ U, r ∉ T → r ∉ unresolved A a Warranted U) →
    (∃ q ∈ coverage A a Warranted Q U, q ∉ coverage A a Warranted Q T) →
    StrictlyDominates (accountProfile A a Warranted Supported Q U)
      (accountProfile A a Warranted Supported Q T)) ∧
  (∀ (ι : Type) [DecidableEq ι] (p : ι → ℝ) (S : Finset ι) (i j : ι),
    (i ∉ S → 0 < p i → p i < 1 →
      ¬ assertionProfile p (insert i S) ≤ assertionProfile p S ∧
        ¬ assertionProfile p S ≤ assertionProfile p (insert i S)) ∧
    (i ∈ S → j ∉ S → p i < p j →
      StrictlyDominates (assertionProfile p (insert j (S.erase i))) (assertionProfile p S))) ∧
  (∀ q : ℝ, 7/10 ≤ q →
    TruthCore.Logic.EpistemicAccuracy.error q (1/2) -
        TruthCore.Logic.EpistemicAccuracy.error q (4/5) = 3/5 * q - 39/100 ∧
      3/100 ≤ TruthCore.Logic.EpistemicAccuracy.error q (1/2) -
        TruthCore.Logic.EpistemicAccuracy.error q (4/5))

theorem generalLaws : GeneralLaws := by
  refine ⟨fun P _ => orderLaws, fun ι α _ a b => strictlyDominates_pi_iff,
    fun P β _ _ f Avail a b hf hb h =>
      ⟨rank_lt_of_dominates hf h, fun hTop => dominated_choice_conflicts hf Avail hb hTop h⟩,
    fun S X ι α _ Adm prof a b => ⟨strictInEvery_of_common, someStrict_of_strictInEvery⟩,
    fun W B F A a Warranted Supported Q T U => extension_dominates,
    fun ι _ p S i j => ⟨accept_incomparable p S, reallocate_dominates p S⟩,
    robust_credence⟩

/-- The first #2315 slice: general laws, order controls, assessment-uncertainty
controls, matched-extension coverage and its five controls, abstention and
reallocation with the robust credence comparison, and the bridge boundary. -/
def Certificate : Prop :=
  GeneralLaws ∧ OrderControls ∧ AssessmentControls ∧
  CoverageControls ∧ AssertionControls ∧ BridgeBoundary

end TruthCore.Logic.ParetoDominance
