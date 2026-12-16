module

public import Mathlib.Order.WellFounded
public import Mathlib.Order.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin

/-!
# Coherence of the method of investigation

Analyst formulation. This module tests the rules of `docs/method.md` (draft of
2026-12-13) as mathematics: which of its claims about verdicts follow, and
which fail as written. It issues no verdict on any philosophical question.

An answer's **results** are one value per check, `∀ i, β i`. The checks `ι`
are linearly ordered (the order of the list). Each check's values `β i` carry
a partial order, larger is better: for checks 1 to 4 it is `fail < pass`; for
checks 5 and 6 it is the profile order of `ParetoDominance`, in which two
answers can be incomparable.

`Prefers a b`: at the first check where the results differ, `a` does strictly
better. This is the rule "stop at the first difference".

What is proved:

* `prefers_irrefl`, `prefers_trans`, `prefers_asymm`: preference is a strict
  order, so no cycle of verdicts can arise.
* `prefers_total`: if every check's values are linearly ordered, two answers
  are either separated or have the same result on every check.
* `exists_unrejected`, `exists_top`: every finite, nonempty set of answers has
  an answer that no other is preferred to. Acceptance is reachable: the
  comparison needs no previously established premise.
* `Old.nothing_established`: under the earlier closure rule (established only
  by an argument from established premises), with nothing on the floor and no
  premise-free argument, nothing is ever established.
* `prefers_of_prefersOn`, `not_reversed_by_later_checks`,
  `later_checks_only_break_ties`: adding checks after the existing ones never
  reverses a verdict and decides only what the earlier checks left tied.
* `reorder_can_reverse`: reordering the checks can reverse a verdict.
* `prefers_under_every_order`, `no_price_stable`: a verdict with no price
  holds under every order of the checks.
* `decided_stable`: a verdict decided at a check, with every earlier check
  tested on both answers, survives every result of the untested checks.
* `untested_loser_cannot_reverse`: an untested earlier check on the losing
  answer cannot reverse the verdict, **provided the winner passes that check**.
  `untested_can_reverse_without_pass`: without that proviso it can.
* `bridge_free_failure_decides`: a failure that needs no bridge decides for
  every reader, whatever is granted about the earlier failures, **provided the
  preferred answer passes every check up to it**.
  `bridge_free_failure_needs_passes`: without that proviso the verdict can
  reverse for a reader who rejects the bridges. The theorem is for pass or
  fail results, so for checks 1 to 4; it has no notion of a bridge, and a
  reader is any assignment of results to the rejected answer's other checks.
  `bridged_failure_can_hide_a_price`: a verdict with no recorded price can
  have one for that reader. The three theorems use `Classical.choice`, as
  `prefers_total` does.

Two defects of the draft are witnessed:

* `asWritten_cycle`: if "they differ" is read as "one does better", so that
  incomparable results at check 5 pass on to check 6, three answers can be
  preferred in a cycle. `Prefers` avoids this by stopping at an incomparable
  check (`incomparable_is_not_a_tie`); such a pair is neither preferred nor
  tied on all checks, an outcome the draft's table of verdicts lacked.
* the proviso above.

Not formalised here: the queue rules, levels and editions, which are
bookkeeping, and the rule that a verdict never relies on itself, which is a
constraint on records.
-/

@[expose] public section

namespace TruthCore.Logic.MethodCoherence

/-! ## Preference -/

section Preference

variable {ι : Type} [LinearOrder ι] {β : ι → Type} [∀ i, PartialOrder (β i)]

/-- `a` is preferred to `b`, decided at check `k`: all earlier results are the
same and `a` does strictly better at `k`. -/
def DecidedAt (k : ι) (a b : ∀ i, β i) : Prop :=
  (∀ j, j < k → a j = b j) ∧ b k < a k

/-- `a` is preferred to `b`: decided at some check. -/
def Prefers (a b : ∀ i, β i) : Prop := ∃ k, DecidedAt k a b

/-- No answer is preferred to itself. -/
theorem prefers_irrefl (a : ∀ i, β i) : ¬ Prefers a a := fun ⟨_, _, h⟩ => lt_irrefl _ h

/-- Preference is transitive. -/
theorem prefers_trans {a b c : ∀ i, β i} (hab : Prefers a b) (hbc : Prefers b c) :
    Prefers a c := by
  obtain ⟨k, hk, hkl⟩ := hab
  obtain ⟨m, hm, hml⟩ := hbc
  rcases lt_trichotomy k m with h | h | h
  · exact ⟨k, fun j hj => (hk j hj).trans (hm j (hj.trans h)), (hm k h) ▸ hkl⟩
  · subst h
    exact ⟨k, fun j hj => (hk j hj).trans (hm j hj), hml.trans hkl⟩
  · exact ⟨m, fun j hj => (hk j (hj.trans h)).trans (hm j hj), (hk m h).symm ▸ hml⟩

/-- Preference never runs both ways. -/
theorem prefers_asymm {a b : ∀ i, β i} (hab : Prefers a b) : ¬ Prefers b a :=
  fun hba => prefers_irrefl a (prefers_trans hab hba)

end Preference

/-! ## Totality and reachability -/

section Total

variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] {β : ι → Type}

/-- With linearly ordered values at every check, two answers are separated or
agree on every check. This is the draft's "total order". -/
theorem prefers_total [∀ i, LinearOrder (β i)] (a b : ∀ i, β i) :
    Prefers a b ∨ a = b ∨ Prefers b a := by
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  · have hne : {i | a i ≠ b i}.Nonempty := by
      by_contra h
      exact hab (funext fun i => by
        by_contra hi
        exact h ⟨i, hi⟩)
    let k := wellFounded_lt.min {i | a i ≠ b i} hne
    have hk : a k ≠ b k := wellFounded_lt.min_mem _ hne
    have hlt : ∀ j, j < k → a j = b j := fun j hj => by
      by_contra hj'
      exact wellFounded_lt.not_lt_min _ (show j ∈ {i | a i ≠ b i} from hj') hj
    rcases lt_or_gt_of_ne hk with h | h
    · exact Or.inr (Or.inr ⟨k, fun j hj => (hlt j hj).symm, h⟩)
    · exact Or.inl ⟨k, hlt, h⟩

omit [WellFoundedLT ι] in
/-- Reachability: among finitely many answers, at least one has no answer
preferred to it. The comparison uses nothing established beforehand. -/
theorem exists_unrejected [∀ i, PartialOrder (β i)] {X : Type} (res : X → ∀ i, β i)
    (S : Finset X) (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, ¬ Prefers (res b) (res a) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS (by simp)
  | insert x T _ ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨m, hmT, hm⟩ := ih hT
      by_cases hxm : Prefers (res x) (res m)
      · refine ⟨x, Finset.mem_insert_self _ _, fun b hb hbx => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbT
        · exact prefers_irrefl _ hbx
        · exact hm b hbT (prefers_trans hbx hxm)
      · refine ⟨m, Finset.mem_insert_of_mem hmT, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbT
        · exact hxm
        · exact hm b hbT
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      refine ⟨x, Finset.mem_insert_self _ _, fun b hb hbx => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbT
      · exact prefers_irrefl _ hbx
      · simp at hbT

/-- With linearly ordered values, some answer is preferred to, or agrees on
every check with, each other answer: every question ends accepted or tied. -/
theorem exists_top [∀ i, LinearOrder (β i)] {X : Type} (res : X → ∀ i, β i)
    (S : Finset X) (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, Prefers (res a) (res b) ∨ res a = res b := by
  obtain ⟨a, haS, ha⟩ := exists_unrejected res S hS
  refine ⟨a, haS, fun b hb => ?_⟩
  rcases prefers_total (res a) (res b) with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h (ha b hb)

end Total

/-! ## The earlier closure rule -/

namespace Old

/-- An argument: premises and a conclusion. A refutation of every rival from
established premises is an argument in this sense. -/
structure Rule (P : Type) where
  premises : Set P
  conclusion : P

/-- The earlier rule: a proposition is established if it is on the floor or
concluded by an argument all of whose premises are established. -/
inductive Established {P : Type} (floor : Set P) (rules : Set (Rule P)) : P → Prop
  | floor {p : P} : p ∈ floor → Established floor rules p
  | derive (r : Rule P) : r ∈ rules → (∀ q ∈ r.premises, Established floor rules q) →
      Established floor rules r.conclusion

/-- With an empty floor and no premise-free argument, nothing is established. -/
theorem nothing_established {P : Type} {rules : Set (Rule P)}
    (hne : ∀ r ∈ rules, r.premises.Nonempty) (p : P) : ¬ Established ∅ rules p := by
  intro h
  induction h with
  | floor hp => exact hp
  | derive r hr _ ih =>
    obtain ⟨q, hq⟩ := hne r hr
    exact ih q hq

end Old

/-! ## Tightening -/

section Tightening

variable {ι : Type} [LinearOrder ι] {β : ι → Type} [∀ i, PartialOrder (β i)]

/-- Preference using only the checks in `P`. -/
def PrefersOn (P : ι → Prop) (a b : ∀ i, β i) : Prop :=
  ∃ k, P k ∧ (∀ j, j < k → a j = b j) ∧ b k < a k

/-- `P` is an initial part of the list: every check before one of its checks
belongs to it. The checks outside `P` are the ones added at the end. -/
def Initial (P : ι → Prop) : Prop := ∀ i j, P i → j < i → P j

/-- A verdict reached on the earlier checks stands when checks are added. -/
theorem prefers_of_prefersOn {P : ι → Prop} {a b : ∀ i, β i} (h : PrefersOn P a b) :
    Prefers a b := by
  obtain ⟨k, _, hk⟩ := h
  exact ⟨k, hk⟩

/-- Added checks never reverse a verdict. -/
theorem not_reversed_by_later_checks {P : ι → Prop} {a b : ∀ i, β i}
    (h : PrefersOn P a b) : ¬ Prefers b a :=
  prefers_asymm (prefers_of_prefersOn h)

/-- Added checks decide only what the earlier checks left tied. -/
theorem later_checks_only_break_ties {P : ι → Prop} (hP : Initial P) {a b : ∀ i, β i}
    (h : Prefers a b) (hn : ¬ PrefersOn P a b) : ∀ i, P i → a i = b i := by
  obtain ⟨k, hk, hkl⟩ := h
  have hPk : ¬ P k := fun hPk => hn ⟨k, hPk, hk, hkl⟩
  intro i hi
  rcases lt_or_ge i k with h | h
  · exact hk i h
  · rcases eq_or_lt_of_le h with h | h
    · exact absurd (h ▸ hi) hPk
    · exact absurd (hP i k hi h) hPk

end Tightening

section Reorder

variable {ι α : Type} [LinearOrder ι] [PartialOrder α]

/-- At least as good on every check and strictly better on one. -/
def Dominates (a b : ι → α) : Prop := (∀ i, b i ≤ a i) ∧ ∃ i, b i < a i

/-- A dominating answer is preferred under every order of the checks. -/
theorem prefers_under_every_order [WellFoundedLT ι] {a b : ι → α} (h : Dominates a b)
    (σ : Equiv.Perm ι) : Prefers (fun i => a (σ i)) (fun i => b (σ i)) := by
  obtain ⟨hle, i, hi⟩ := h
  have hne : {j | b (σ j) < a (σ j)}.Nonempty := ⟨σ.symm i, by simpa using hi⟩
  let k := wellFounded_lt.min {j | b (σ j) < a (σ j)} hne
  refine ⟨k, fun j hj => ?_, wellFounded_lt.min_mem _ hne⟩
  have hnot : ¬ b (σ j) < a (σ j) := fun hlt =>
    wellFounded_lt.not_lt_min _ (show j ∈ {j | b (σ j) < a (σ j)} from hlt) hj
  exact (eq_of_le_of_not_lt (hle (σ j)) hnot).symm

/-- The price of a verdict decided at `k` is every later check that favours
the loser. With no price (the winner is at least as good at every later
check), the winner dominates, so the verdict holds under every order. -/
theorem no_price_stable [WellFoundedLT ι] {a b : ι → α} {k : ι} (hk : DecidedAt k a b)
    (hprice : ∀ j, k < j → b j ≤ a j) (σ : Equiv.Perm ι) :
    Prefers (fun i => a (σ i)) (fun i => b (σ i)) := by
  refine prefers_under_every_order ⟨fun i => ?_, k, hk.2⟩ σ
  rcases lt_trichotomy i k with h | h | h
  · exact (hk.1 i h).ge
  · exact h ▸ hk.2.le
  · exact hprice i h

/-- Reordering can reverse a verdict: with two pass/fail checks, an answer that
fails only the second is preferred to one that fails only the first, and the
preference reverses when the checks are swapped. -/
theorem reorder_can_reverse :
    ∃ a b : Fin 2 → Bool, Prefers a b ∧
      Prefers (fun i => b (Equiv.swap 0 1 i)) (fun i => a (Equiv.swap 0 1 i)) := by
  refine ⟨![true, false], ![false, true], ⟨0, ?_, by decide⟩, ⟨0, ?_, by decide⟩⟩
  · intro j hj; exact absurd hj (by decide +revert)
  · intro j hj; exact absurd hj (by decide +revert)

end Reorder

/-! ## Untested checks -/

section Untested

variable {ι : Type} [LinearOrder ι] {β : ι → Type} [∀ i, PartialOrder (β i)]

/-- `a` agrees with what has been tested so far: `known i = none` is an
untested check. -/
def Completes (known : ∀ i, Option (β i)) (a : ∀ i, β i) : Prop :=
  ∀ i v, known i = some v → a i = v

/-- If every check before `k` is tested on both answers with the same result,
and at `k` one does better, the verdict holds however the untested later
checks turn out. -/
theorem decided_stable {ka kb : ∀ i, Option (β i)} {k : ι}
    (hbefore : ∀ j, j < k → ∃ v, ka j = some v ∧ kb j = some v)
    {x y : β k} (hx : ka k = some x) (hy : kb k = some y) (hxy : y < x)
    {a b : ∀ i, β i} (ha : Completes ka a) (hb : Completes kb b) : DecidedAt k a b := by
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨v, hav, hbv⟩ := hbefore j hj
    rw [ha j v hav, hb j v hbv]
  · rw [ha k x hx, hb k y hy]
    exact hxy

end Untested

section UntestedPassFail

variable {ι : Type} [LinearOrder ι]

/-- An untested earlier check `j` on the losing answer cannot reverse the
verdict, provided the winner passes `j`: if the loser fails `j` it loses
there, and if it passes it loses at `k` as before. -/
theorem untested_loser_cannot_reverse {a b : ι → Bool} {j k : ι} (hjk : j < k)
    (hsame : ∀ i, i < k → i ≠ j → a i = b i) (haj : a j = true) (hk : b k < a k) :
    Prefers a b := by
  cases hbj : b j with
  | true =>
    refine ⟨k, fun i hi => ?_, hk⟩
    by_cases hij : i = j
    · rw [hij, haj, hbj]
    · exact hsame i hi hij
  | false =>
    refine ⟨j, fun i hi => hsame i (hi.trans hjk) hi.ne, ?_⟩
    rw [haj, hbj]
    exact Bool.false_lt_true

/-- Without the proviso the claim fails: if the winner fails the earlier
check and the loser has not been tested on it, a pass reverses the verdict. -/
theorem untested_can_reverse_without_pass :
    ∃ a b b' : Fin 2 → Bool, a 0 = false ∧ b 1 = b' 1 ∧
      Prefers a b ∧ Prefers b' a := by
  refine ⟨![false, true], ![false, false], ![true, false], rfl, rfl,
    ⟨1, ?_, by decide⟩, ⟨0, ?_, by decide⟩⟩
  · intro j hj
    fin_cases j
    · rfl
    · exact absurd hj (by decide)
  · intro j hj; exact absurd hj (by decide +revert)

end UntestedPassFail

/-! ## Failures that need bridges -/

section Bridges

variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι]

/-- A failure that needs no bridge decides for every reader. If the preferred answer passes
every check up to `k` and the other answer fails `k`, the other answer is rejected whatever
its results at the earlier checks are. A reader who does not grant the bridges of an earlier
failure reads that check as passed; this theorem holds for every such reading, since it puts
no condition on the earlier results of the rejected answer. -/
theorem bridge_free_failure_decides {a b : ι → Bool} {k : ι}
    (ha : ∀ i, i ≤ k → a i = true) (hb : b k = false) : Prefers a b := by
  obtain ⟨j, hj, hmin⟩ := wellFounded_lt.has_min {i | b i = false} ⟨k, hb⟩
  have hjk : j ≤ k := not_lt.mp fun h => hmin k hb h
  refine ⟨j, fun i hi => ?_, ?_⟩
  · have hbi : b i = true := by
      cases hbi : b i with
      | true => rfl
      | false => exact absurd hi (hmin i hbi)
    rw [ha i (hi.le.trans hjk), hbi]
  · rw [ha j hjk, hj]
    exact Bool.false_lt_true

/-- The proviso is needed. Here `a` is preferred to `b` at the first check, where `b` fails;
`a` fails the second check and `b` fails the third. A reader who does not grant the bridges
of the first failure reads `b` as `b'`, and for that reader `b'` is preferred to `a`. -/
theorem bridge_free_failure_needs_passes :
    ∃ a b b' : Fin 3 → Bool, b 2 = false ∧ b' 2 = false ∧ a 2 = true ∧
      (∀ i, i ≠ 0 → b i = b' i) ∧ Prefers a b ∧ Prefers b' a := by
  refine ⟨![true, false, true], ![false, true, false], ![true, true, false], rfl, rfl, rfl,
    by decide, ⟨0, fun j hj => absurd hj (by decide +revert), by decide⟩, ⟨1, ?_, by decide⟩⟩
  intro j hj
  fin_cases j
  · rfl
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

/-- A recorded verdict with no price can have a price for a reader who grants no bridge.
`pa` is preferred to `pb` at the first check and no later check favours `pb`, so the recorded
price is none; `pb` also fails the third check, and `pa` passes the first three. A reader who
does not grant the bridges of `pb`'s failures at the first and fourth check reads `pb` as
`pb'`, which passes wherever `pb` passes. For that reader `pa` is still preferred, and the fourth check favours `pb'`. -/
theorem bridged_failure_can_hide_a_price :
    ∃ pa pb pb' : Fin 4 → Bool, DecidedAt 0 pa pb ∧ (∀ i, 0 < i → ¬ pa i < pb i) ∧
      (∀ i, i ≤ 2 → pa i = true) ∧ pb 2 = false ∧ pb' 2 = false ∧
      (∀ i, pb i = true → pb' i = true) ∧ Prefers pa pb' ∧ pa 3 < pb' 3 := by
  refine ⟨![true, true, true, false], ![false, true, false, false], ![true, true, false, true],
    ⟨fun j hj => absurd hj (by decide +revert), by decide⟩, by decide, by decide, rfl, rfl,
    by decide, ⟨2, by decide, by decide⟩, by decide⟩

end Bridges

/-! ## Incomparable results -/

section Incomparable

variable {ι : Type} [LinearOrder ι] {β : ι → Type} [∀ i, PartialOrder (β i)]

/-- The draft read loosely: pass over every check at which neither answer does
better, and prefer the one that does better at the first check where one
does. Incomparable results count as "no difference". -/
def PrefersAsWritten (a b : ∀ i, β i) : Prop :=
  ∃ k, (∀ j, j < k → ¬ a j < b j ∧ ¬ b j < a j) ∧ b k < a k

/-- Under `Prefers`, two answers whose first differing results are
incomparable are not separated in either direction. -/
theorem incomparable_is_not_a_tie {a b : ∀ i, β i} {k : ι}
    (hbefore : ∀ j, j < k → a j = b j) (h1 : ¬ a k ≤ b k) (h2 : ¬ b k ≤ a k) :
    ¬ Prefers a b ∧ ¬ Prefers b a ∧ a ≠ b := by
  refine ⟨fun ⟨m, hm, hml⟩ => ?_, fun ⟨m, hm, hml⟩ => ?_, fun h => h1 (h ▸ le_rfl)⟩
  · rcases lt_trichotomy m k with h | h | h
    · rw [hbefore m h] at hml; exact lt_irrefl _ hml
    · subst h; exact h2 hml.le
    · exact h1 (hm k h).le
  · rcases lt_trichotomy m k with h | h | h
    · rw [hbefore m h] at hml; exact lt_irrefl _ hml
    · subst h; exact h1 hml.le
    · exact h2 (hm k h).le

/-- Results for the cycle: the first check is scored by the set of things
explained (ordered by inclusion), the second is pass/fail-like and encoded in
the same type. -/
def cycA : Fin 2 → Finset (Fin 3) := ![{0}, {0, 1}]
/-- See `cycA`. -/
def cycB : Fin 2 → Finset (Fin 3) := ![{2}, {0}]
/-- See `cycA`. -/
def cycC : Fin 2 → Finset (Fin 3) := ![{0, 1}, ∅]

/-- The loose reading admits a cycle. At the first check `cycC` explains
strictly more than `cycA`, while `cycB` is incomparable with both; at the
second check `cycA` beats `cycB` and `cycB` beats `cycC`. -/
theorem asWritten_cycle :
    PrefersAsWritten cycC cycA ∧ PrefersAsWritten cycA cycB ∧ PrefersAsWritten cycB cycC := by
  refine ⟨⟨0, ?_, by decide⟩, ⟨1, ?_, by decide⟩, ⟨1, ?_, by decide⟩⟩
  · intro j hj; exact absurd hj (by decide +revert)
  · intro j hj
    fin_cases j
    · decide
    · exact absurd hj (by decide)
  · intro j hj
    fin_cases j
    · decide
    · exact absurd hj (by decide)

/-- Under `Prefers` the same three answers yield one verdict and no cycle. -/
theorem cycle_repaired :
    Prefers cycC cycA ∧ ¬ Prefers cycA cycB ∧ ¬ Prefers cycB cycA ∧
      ¬ Prefers cycB cycC ∧ ¬ Prefers cycC cycB := by
  have hAB := incomparable_is_not_a_tie (a := cycA) (b := cycB) (k := 0)
    (fun j hj => absurd hj (by decide +revert)) (by decide) (by decide)
  have hBC := incomparable_is_not_a_tie (a := cycB) (b := cycC) (k := 0)
    (fun j hj => absurd hj (by decide +revert)) (by decide) (by decide)
  refine ⟨⟨0, fun j hj => absurd hj (by decide +revert), by decide⟩,
    hAB.1, hAB.2.1, hBC.1, hBC.2.1⟩

end Incomparable

end TruthCore.Logic.MethodCoherence
