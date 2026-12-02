module

public import TruthCore.Logic.ParetoDominance
public import TruthCore.Explanation.StoppingPoints

/-!
# Pareto dominance of foundations under several stopping rules (#2315, slice 2)

Analyst formulation; attribution deferred. Slice 1 (`ParetoDominance`) scored an
account's live unresolved questions by one stipulated stopping rule: only
contingent posits raise a question. Owner decision #2315.Q1 (option A): compare
the #750/#746 foundations under several declared stopping rules side by side and
claim dominance only where every rule agrees.

A *stopping rule* says which posits of an account raise no live question. It is
indexed by the account, so that an account's own stated criterion fits. The
three declared rules are:

1. `contingentOnly`: only contingent posits raise questions (slice 1;
   `profileBy_contingentOnly` shows the profiles coincide);
2. `intrinsicOnly Intrinsic`: every posit raises a question unless it satisfies
   a supplied predicate `Intrinsic` of being intrinsically explained;
3. `ownCriterion crit`: each account `T` states a stopping criterion
   `crit T`, and a posit of `T` raises no question when it meets that
   criterion (each account judged by its own lights). In the arena below the
   criteria are checked against the arena itself (#746's `NecessaryFact` and
   `Terminal`), so an account can fail its own criterion.

`Intrinsic` is a supplied input. Whether any posit is in fact
intrinsically explained is exactly the #750 question; it is not decided here.
`DominatesUnderAll` is strict dominance under every rule of a family. The
theorems:

* `extension_dominatesBy`: the slice-1 matched extension under any rule whose
  verdict on the old posits does not get worse in the extension; the first two
  rules satisfy that automatically (`stopMonotone_contingentOnly`,
  `stopMonotone_intrinsicOnly`);
* `ownCriterion_notMonotone`: rule 3 can fail that condition, because an
  extension may state a different criterion.

The finite `Foundations` arena compares a necessary personal foundation, a
necessary impersonal one, a brute contingent one and declining to explain, for
one contingent explanandum. The arena has no predicate for personal agency, so
nothing here separates the personal from the impersonal foundation. Dominance
remains a comparison of profiles, not truth, rival defeat or an epistemic
reason (the bridge `DominanceReasonBridge` stays open).
-/

@[expose] public section

namespace TruthCore.Logic.StoppingRuleDominance

open TruthCore.Logic.ParetoDominance
open TruthCore.Explanation.PSRStrength (Arena Access Contingent)

variable {W B F : Type}

/-- A stopping rule: `stop T r` says posit `r` of account `T` raises no live
question. -/
abbrev StopRule (F : Type) := Set F → F → Prop

/-- Rule 1: only contingent posits raise questions. -/
def contingentOnly (A : Arena W B F) (a : W) : StopRule F := fun _ r => ¬ Contingent A a r

/-- Rule 2: every posit raises a question unless it is intrinsically explained
(a supplied predicate). -/
def intrinsicOnly (Intrinsic : F → Prop) : StopRule F := fun _ r => Intrinsic r

/-- Rule 3: each account `T` stops at those of its posits that meet the stopping
criterion `crit T` it states. -/
def ownCriterion (crit : Set F → F → Prop) : StopRule F := fun T r => r ∈ T ∧ crit T r

/-- Live unresolved questions of `T` under a stopping rule: posits that the rule
does not stop and `T` does not warrantedly explain (slice 1's standard). -/
def unresolvedBy (A : Arena W B F) (a : W) (Warranted : F → Prop) (stop : StopRule F)
    (T : Set F) : Set F :=
  {r | r ∈ T ∧ ¬ stop T r ∧ ¬ WarrantedExplains A a Warranted T r}

/-- The slice-1 three-criterion profile with the unresolved criterion read by a rule. -/
def profileBy (A : Arena W B F) (a : W) (Warranted Supported : F → Prop) (stop : StopRule F)
    (Q T : Set F) : Set F × (Set F)ᵒᵈ × (Set F)ᵒᵈ :=
  (coverage A a Warranted Q T, OrderDual.toDual (unresolvedBy A a Warranted stop T),
    OrderDual.toDual (unsupported Supported T))

/-- Strict dominance under every rule of a family. -/
def DominatesUnderAll (A : Arena W B F) (a : W) (Warranted Supported : F → Prop)
    (rules : Set (StopRule F)) (Q U T : Set F) : Prop :=
  ∀ stop ∈ rules, StrictlyDominates (profileBy A a Warranted Supported stop Q U)
    (profileBy A a Warranted Supported stop Q T)

/-- An extension does not make the rule's verdict on an old posit worse. -/
def StopMonotone (stop : StopRule F) : Prop :=
  ∀ T U : Set F, T ⊆ U → ∀ r ∈ T, stop T r → stop U r

/-- Slice 1's profile is the profile under rule 1. -/
theorem profileBy_contingentOnly (A : Arena W B F) (a : W) (Warranted Supported : F → Prop)
    (Q T : Set F) :
    profileBy A a Warranted Supported (contingentOnly A a) Q T =
      accountProfile A a Warranted Supported Q T := by
  simp only [profileBy, accountProfile, unresolvedBy, unresolved, contingentOnly, not_not]

theorem stopMonotone_contingentOnly (A : Arena W B F) (a : W) :
    StopMonotone (contingentOnly A a) := fun _ _ _ _ _ h => h

theorem stopMonotone_intrinsicOnly (Intrinsic : F → Prop) :
    StopMonotone (intrinsicOnly Intrinsic) := fun _ _ _ _ _ h => h

/-- Rule 3 need not be monotone: an account stating "everything stops" is
extended by one stating "nothing stops". -/
theorem ownCriterion_notMonotone :
    ¬ ∀ crit : Set Bool → Bool → Prop, StopMonotone (ownCriterion crit) := by
  intro h
  have := h (fun T _ => T = {true}) {true} Set.univ (Set.subset_univ _) true rfl ⟨rfl, rfl⟩
  have hne : (Set.univ : Set Bool) ≠ {true} := fun e =>
    Bool.noConfusion (Set.mem_singleton_iff.mp (e ▸ Set.mem_univ false))
  exact hne this.2

/-- Matched extension under one stopping rule: if `U` keeps `T`'s posits, adds only
supported posits the rule leaves without a question in `U`, covers a further
explanandum, and the rule's verdict on old posits does not get worse, `U`
strictly dominates `T` under that rule. -/
theorem extension_dominatesBy {A : Arena W B F} {a : W} {Warranted Supported : F → Prop}
    {stop : StopRule F} {Q T U : Set F} (hmono : StopMonotone stop) (hsub : T ⊆ U)
    (hNewSupported : ∀ r ∈ U, r ∉ T → Supported r)
    (hNewResolved : ∀ r ∈ U, r ∉ T → r ∉ unresolvedBy A a Warranted stop U)
    (hGain : ∃ q ∈ coverage A a Warranted Q U, q ∉ coverage A a Warranted Q T) :
    StrictlyDominates (profileBy A a Warranted Supported stop Q U)
      (profileBy A a Warranted Supported stop Q T) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun hle => ?_⟩
  · rintro q ⟨hq, r, hr, hw⟩
    exact ⟨hq, r, hsub hr, hw⟩
  · show unresolvedBy A a Warranted stop U ⊆ unresolvedBy A a Warranted stop T
    rintro r ⟨hrU, hns, hnone⟩
    by_cases hrT : r ∈ T
    · exact ⟨hrT, fun hs => hns (hmono T U hsub r hrT hs),
        fun ⟨r', hr', he⟩ => hnone ⟨r', hsub hr', he⟩⟩
    · exact (hNewResolved r hrU hrT ⟨hrU, hns, hnone⟩).elim
  · show unsupported Supported U ⊆ unsupported Supported T
    rintro r ⟨hrU, hw⟩
    by_cases hrT : r ∈ T
    · exact ⟨hrT, hw⟩
    · exact (hw (hNewSupported r hrU hrT)).elim
  · obtain ⟨q, hqU, hqT⟩ := hGain
    exact hqT (hle.1 hqU)

/-! ## Foundations for one contingent explanandum -/

namespace Foundations

/-- `q` is a contingent explanandum (the actual obtaining of a condition); `np`
and `ni` are necessary foundations labelled personal and impersonal (the arena
cannot tell them apart); `b` is a brute contingent foundation that is not a
modal copy of `q`. Each foundation is an admitted reason for `q` at the actual
world `0`. -/
inductive Item | q | np | ni | b
  deriving DecidableEq

open Item

instance : Fintype Item := ⟨{q, np, ni, b}, fun x => by cases x <;> decide⟩

/-- `q` holds only at `0`; `b` at `0` and `1`; `np`, `ni` everywhere. -/
def holdsB : Fin 3 → Item → Bool
  | 0, _ => true
  | 1, f => f == np || f == ni || f == b
  | 2, f => f == np || f == ni

def explainsB : Fin 3 → Item → Item → Bool
  | 0, r, f => f == q && (r == np || r == ni || r == b)
  | _, _, _ => false

def arena : Arena (Fin 3) Empty Item where
  ontic := ⟨⟨fun _ _ => True⟩, fun _ e => e.elim, fun _ e _ => e.elim⟩
  holds v f := holdsB v f = true
  exist := fun e => e.elim
  explains v r f := explainsB v r f = true
  conjunct := fun _ _ => False

/-- Every posit counts as warranted and independently supported, so only the
stopping rule separates the accounts. -/
def anyFact : Item → Prop := fun _ => True

def Q : Set Item := {q}

/-- Rule 2 with no posit intrinsically explained, and with both necessary
foundations intrinsically explained (both supplied, neither established). -/
def noIntrinsic : Item → Prop := fun _ => False
def necessaryIntrinsic : Item → Prop := fun f => f = np ∨ f = ni

open TruthCore.Explanation.StoppingPoints (NecessaryFact Terminal) in
/-- The criterion each account states, checked in the arena: an account positing
a necessary foundation says necessary facts stop; the brute account says
terminal facts (true, with no reason but possibly themselves) stop; declining
states none. -/
def statedCriterion (T : Set Item) (r : Item) : Prop :=
  ((np ∈ T ∨ ni ∈ T) ∧ NecessaryFact arena 0 r) ∨
    (¬ (np ∈ T ∨ ni ∈ T) ∧ b ∈ T ∧ Terminal arena 0 r)

open TruthCore.Explanation.StoppingPoints (NecessaryFact) in
/-- A mismatched criterion: every account judged by the necessary foundations'
criterion. -/
def necessaryCriterion (_ : Set Item) (r : Item) : Prop := NecessaryFact arena 0 r

abbrev prof (stop : StopRule Item) (T : Set Item) := profileBy arena 0 anyFact anyFact stop Q T

def rule1 : StopRule Item := contingentOnly arena 0
def rule2none : StopRule Item := intrinsicOnly noIntrinsic
def rule2nec : StopRule Item := intrinsicOnly necessaryIntrinsic
def rule3 : StopRule Item := ownCriterion statedCriterion
def rule3mismatch : StopRule Item := ownCriterion necessaryCriterion

/-- The declared family with rule 2 read as "necessary foundations are
intrinsically explained", and the same family with no intrinsic explanation. -/
def familyNec : Set (StopRule Item) := {rule1, rule2nec, rule3}
def familyNone : Set (StopRule Item) := {rule1, rule2none, rule3}

end Foundations

open Foundations Foundations.Item in
/-- The side-by-side comparison in the `Foundations` arena:

* rule 1: each necessary foundation strictly dominates the brute one and
  declining; the brute foundation and declining are incomparable;
* rule 2 with no intrinsic explanation: a necessary and the brute foundation
  are incomparable, and so are a necessary foundation and declining;
* rule 2 with the necessary foundations intrinsically explained: each strictly
  dominates the brute one and declining;
* rule 3: each foundation meets its own stated criterion, so all three have
  equal profiles and each strictly dominates declining; judged by the
  necessary foundations' criterion instead, the brute foundation raises a
  question (the criterion is not idle);
* in this arena rule 2 with the necessary foundations intrinsically explained
  stops exactly what rule 1 stops;
* the personal and impersonal foundations have equal profiles under rules 1, 3
  and rule 2 with intrinsic explanation, and are symmetrically incomparable
  under rule 2 without it (each leaves its own posit open);
* the brute foundation and declining are incomparable under rule 2 in both
  readings;
* so, of the two rule-2 readings computed, a necessary foundation dominates
  declining under all three rules only in the one counting it intrinsically
  explained, and dominates the brute foundation under all three rules in
  neither. -/
def Comparison : Prop :=
  (StrictlyDominates (prof rule1 {np}) (prof rule1 {b}) ∧
    StrictlyDominates (prof rule1 {np}) (prof rule1 ∅) ∧
    ¬ prof rule1 {b} ≤ prof rule1 ∅ ∧ ¬ prof rule1 ∅ ≤ prof rule1 {b}) ∧
  (¬ prof rule2none {np} ≤ prof rule2none {b} ∧ ¬ prof rule2none {b} ≤ prof rule2none {np} ∧
    ¬ prof rule2none {np} ≤ prof rule2none ∅ ∧ ¬ prof rule2none ∅ ≤ prof rule2none {np}) ∧
  (StrictlyDominates (prof rule2nec {np}) (prof rule2nec {b}) ∧
    StrictlyDominates (prof rule2nec {np}) (prof rule2nec ∅)) ∧
  (prof rule3 {np} = prof rule3 {b} ∧ prof rule3 {ni} = prof rule3 {b} ∧
    StrictlyDominates (prof rule3 {np}) (prof rule3 ∅) ∧
    StrictlyDominates (prof rule3 {b}) (prof rule3 ∅) ∧
    StrictlyDominates (prof rule3mismatch {np}) (prof rule3mismatch {b})) ∧
  (∀ T r, rule2nec T r ↔ rule1 T r) ∧
  (¬ prof rule2none {b} ≤ prof rule2none ∅ ∧ ¬ prof rule2none ∅ ≤ prof rule2none {b} ∧
    ¬ prof rule2nec {b} ≤ prof rule2nec ∅ ∧ ¬ prof rule2nec ∅ ≤ prof rule2nec {b}) ∧
  (prof rule1 {np} = prof rule1 {ni} ∧ prof rule2nec {np} = prof rule2nec {ni} ∧
    prof rule3 {np} = prof rule3 {ni} ∧
    ¬ prof rule2none {np} ≤ prof rule2none {ni} ∧ ¬ prof rule2none {ni} ≤ prof rule2none {np}) ∧
  (DominatesUnderAll arena 0 anyFact anyFact familyNec Q {np} ∅ ∧
    ¬ DominatesUnderAll arena 0 anyFact anyFact familyNone Q {np} ∅ ∧
    ¬ DominatesUnderAll arena 0 anyFact anyFact familyNec Q {np} {b} ∧
    ¬ DominatesUnderAll arena 0 anyFact anyFact familyNone Q {np} {b})

/-- The general laws of the slice and the side-by-side comparison. -/
def Certificate : Prop :=
  (∀ (W B F : Type) (A : Arena W B F) (a : W) (Warranted Supported : F → Prop) (Q T : Set F),
    profileBy A a Warranted Supported (contingentOnly A a) Q T =
      accountProfile A a Warranted Supported Q T) ∧
  (∀ (W B F : Type) (A : Arena W B F) (a : W), StopMonotone (contingentOnly A a)) ∧
  (∀ (F : Type) (Intrinsic : F → Prop), StopMonotone (intrinsicOnly Intrinsic)) ∧
  (∀ (W B F : Type) (A : Arena W B F) (a : W) (Warranted Supported : F → Prop)
      (stop : StopRule F) (Q T U : Set F),
    StopMonotone stop → T ⊆ U → (∀ r ∈ U, r ∉ T → Supported r) →
    (∀ r ∈ U, r ∉ T → r ∉ unresolvedBy A a Warranted stop U) →
    (∃ q ∈ coverage A a Warranted Q U, q ∉ coverage A a Warranted Q T) →
    StrictlyDominates (profileBy A a Warranted Supported stop Q U)
      (profileBy A a Warranted Supported stop Q T)) ∧
  (¬ ∀ crit : Set Bool → Bool → Prop, StopMonotone (ownCriterion crit)) ∧
  Comparison

end TruthCore.Logic.StoppingRuleDominance
