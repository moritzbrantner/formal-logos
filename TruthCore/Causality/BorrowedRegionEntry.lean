module

public import TruthCore.Causality.ProductiveDeletion
public import TruthCore.Results.Causality.DerivativeJointPower.Solution

/-! # Independent entries into a borrowing region (#2316)

Analyst formulation, attribution deferred. General statements about the
existing joint `Supply` calculus, reused from #734 (`Supply`, `Trap`) and the
#1724 deletion cut (`ProductiveDeletion.withoutInputs`, `SuppliedStep`).

Fix records `h`, initial inputs `I` and a selected region `D`. The cut
`withoutInputs h D` removes every record that consumes a member of `D` and
keeps the same initial inputs; it does not remove records that produce a
member of `D`. It is a restriction of the account's records, not a world in
which a member of `D` fails to obtain.

* `supplyOrEntry`: a supplied target is either supplied in the cut, or some
  member of `D` is supplied in the cut and reaches the target along a finite
  path of originally supported steps (the first-entry lemma).
* `noSupplyOfNoEntry`: if no member of `D` is supplied in the cut, no member
  of `D` is supplied at all. `noEntryOfTrap` shows that every borrowing trap
  (#734) has no entry, so `trap_obstruction` is the special case of a trap;
  `NoEntryControl` shows that a region with no entry need not be a trap.
* `ForwardClosed` and `supply_iff_cutSeeded`: when every record consuming a
  member of `D` produces a member of `D`, original supply is exactly supply by
  the removed records seeded with the cut-supplied facts. This decomposes the
  same account; it does not make the seeds primitive.

No well-foundedness of the record graph and no finiteness are assumed. No
record is thereby productive, actual or adequate.
-/

@[expose] public section

namespace TruthCore.Causality.BorrowedRegionEntry

open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Causality.DerivativeJointPower (Supply Trap)
open TruthCore.Causality.ParticularActuality (restrict)
open TruthCore.Causality.ProductiveDeletion (withoutInputs SuppliedStep)

variable {E G : Type}

/-- `d` is an independent entry into `D`: a member of `D` supplied from the
same initial inputs by records that consume no member of `D`. -/
def Entry (h : Groups E G) (I : E → Prop) (D : Set E) (d : E) : Prop :=
  d ∈ D ∧ Supply (withoutInputs h D) I d

/-- No member of `D` is an independent entry. -/
def NoEntry (h : Groups E G) (I : E → Prop) (D : Set E) : Prop :=
  ∀ d ∈ D, ¬ Supply (withoutInputs h D) I d

/-- Every record consuming a member of `D` produces a member of `D`. -/
def ForwardClosed (h : Groups E G) (D : Set E) : Prop :=
  ∀ g, h.admitted g → (∃ u ∈ h.contributors g, u ∈ D) → h.effect g ∈ D

/-- The records removed by the cut: those consuming some member of `D`. -/
def withInputs (h : Groups E G) (D : Set E) : Groups E G :=
  restrict h (fun g => ∃ u ∈ h.contributors g, u ∈ D)

/-- Supply in a restriction of the records is original supply. -/
theorem supply_of_restrict {h : Groups E G} {keep : G → Prop} {I : E → Prop} {e : E}
    (hs : Supply (restrict h keep) I e) : Supply h I e := by
  induction hs with
  | intrinsic e hi => exact Supply.intrinsic e hi
  | joint g hg _ ih => exact Supply.joint g hg.1 ih

/-- First-entry lemma. Either the target survives the cut, or a member of `D`
survives it and reaches the target by a finite path of originally supported
steps (every co-contributor of each step is originally supplied). -/
theorem supplyOrEntry (h : Groups E G) (I : E → Prop) (D : Set E) {t : E}
    (hs : Supply h I t) :
    Supply (withoutInputs h D) I t ∨
      ∃ d, Entry h I D d ∧ Relation.TransGen (SuppliedStep h I) d t := by
  classical
  induction hs with
  | intrinsic e hi => exact Or.inl (Supply.intrinsic e hi)
  | joint g hg hm ih =>
    have step : ∀ e ∈ h.contributors g, SuppliedStep h I e (h.effect g) :=
      fun e he => ⟨g, hg, rfl, he, hm⟩
    by_cases all : ∀ e ∈ h.contributors g, Supply (withoutInputs h D) I e
    · by_cases avoid : ∀ e ∈ h.contributors g, e ∉ D
      · exact Or.inl (Supply.joint (h := withoutInputs h D) g ⟨hg, avoid⟩ all)
      · push Not at avoid
        obtain ⟨e, he, hd⟩ := avoid
        exact Or.inr ⟨e, ⟨hd, all e he⟩, Relation.TransGen.single (step e he)⟩
    · push Not at all
      obtain ⟨e, he, hLost⟩ := all
      rcases ih e he with hc | ⟨d, hd, hp⟩
      · exact (hLost hc).elim
      · exact Or.inr ⟨d, hd, hp.tail (step e he)⟩

/-- A supplied member of `D` has an independent entry on a finite supported
path to it (possibly itself). -/
theorem entryOfSupply (h : Groups E G) (I : E → Prop) (D : Set E) {t : E}
    (ht : t ∈ D) (hs : Supply h I t) :
    ∃ d, Entry h I D d ∧ Relation.ReflTransGen (SuppliedStep h I) d t := by
  rcases supplyOrEntry h I D hs with hc | ⟨d, hd, hp⟩
  · exact ⟨t, ⟨ht, hc⟩, Relation.ReflTransGen.refl⟩
  · exact ⟨d, hd, hp.to_reflTransGen⟩

/-- With no independent entry, no member of `D` is supplied. -/
theorem noSupplyOfNoEntry (h : Groups E G) (I : E → Prop) (D : Set E)
    (hNo : NoEntry h I D) : ∀ t ∈ D, ¬ Supply h I t := by
  intro t ht hs
  obtain ⟨d, ⟨hd, hc⟩, -⟩ := entryOfSupply h I D ht hs
  exact hNo d hd hc

/-- A borrowing trap has no independent entry: every record producing one of
its members consumes one, so the cut keeps no record producing a member. -/
theorem noEntryOfTrap (h : Groups E G) (I : E → Prop) (D : Set E)
    (ht : Trap h I D) : NoEntry h I D := by
  intro d hd hs
  cases hs with
  | intrinsic _ hi => exact ht.1 d hd hi
  | joint g hg _ =>
    obtain ⟨u, hu, huD⟩ := ht.2 g hg.1 hd
    exact hg.2 u hu huD

/-- In a forward-closed region, everything supplied outside it survives the cut. -/
theorem cutSupplyOutside (h : Groups E G) (I : E → Prop) (D : Set E)
    (hf : ForwardClosed h D) {t : E} (hs : Supply h I t) (ht : t ∉ D) :
    Supply (withoutInputs h D) I t := by
  induction hs with
  | intrinsic e hi => exact Supply.intrinsic e hi
  | joint g hg _ ih =>
    have avoid : ∀ u ∈ h.contributors g, u ∉ D :=
      fun u hu huD => ht (hf g hg ⟨u, hu, huD⟩)
    exact Supply.joint (h := withoutInputs h D) g ⟨hg, avoid⟩
      (fun u hu => ih u hu (avoid u hu))

/-- Exact decomposition of a forward-closed region: original supply is supply
by the removed records alone, seeded with what the cut supplies. -/
theorem supply_iff_cutSeeded (h : Groups E G) (I : E → Prop) (D : Set E)
    (hf : ForwardClosed h D) (t : E) :
    Supply h I t ↔ Supply (withInputs h D) (Supply (withoutInputs h D) I) t := by
  classical
  constructor
  · intro hs
    induction hs with
    | intrinsic e hi => exact Supply.intrinsic e (Supply.intrinsic e hi)
    | joint g hg hm ih =>
      by_cases consumes : ∃ u ∈ h.contributors g, u ∈ D
      · exact Supply.joint (h := withInputs h D) g ⟨hg, consumes⟩ ih
      · push Not at consumes
        exact Supply.intrinsic _ (Supply.joint (h := withoutInputs h D) g ⟨hg, consumes⟩
          (fun u hu => cutSupplyOutside h I D hf (hm u hu) (consumes u hu)))
  · intro hs
    induction hs with
    | intrinsic e hi => exact supply_of_restrict hi
    | joint g hg _ ih => exact Supply.joint g hg.1 ih

namespace Control

/-- Two events: `true` is the selected region's only member, `false` an input
that nothing supplies. One record produces `true` from `false`. -/
def unsuppliedExit : Groups Bool Unit where
  contributors := fun _ => {false}
  enablers := fun _ => ∅
  effect := fun _ => true
  admitted := fun _ => True

/-- The region `{true}` is not a trap (its only record escapes it), yet it has
no independent entry, because the escaping record's input is unsupplied. So
for a fixed region, no-entry is a strictly weaker sufficient condition for
non-supply than the trap condition. -/
def NoEntryControl : Prop :=
  ¬ Trap unsuppliedExit (fun _ => False) {true} ∧
    NoEntry unsuppliedExit (fun _ => False) {true}

end Control

end TruthCore.Causality.BorrowedRegionEntry
