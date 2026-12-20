module

public import TruthCore.Explanation.ValueSelection.Maxima
public import TruthCore.Explanation.ObjectiveProbability
public import TruthCore.Mereology.Fission1397

/-!
# Selection from additional information (#2145, X1)

Analyst formulations. The selector returns a candidate given a datum. Each
symmetry of the ranking has a supplied permutation of the data. A particular
datum may change even if the distribution of data stays the same. Neither a
group action nor a causal reading of the data is assumed. The ranking does
not include membership. See `docs/notes/selection-inputs.md`.
-/

@[expose] public section

namespace TruthCore.Explanation.ValueSelection.Inputs

open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ValueSelection.Maxima
open TruthCore.Explanation.ObjectiveProbability (uniformLaw flipSecond Invariant)
open TruthCore.Mereology.Fission1397 (Equivariant)
open TruthCore.Modal.STIT (BranchingFrame Cstit)
open TruthCore.Causality.SelectionScope

/-- OPEN. A total selector commutes with the supplied recodings and at least
one input unchanged by all of them selects a maximal candidate. This need
not be the input actually supplied, or even one supplied at any world. -/
def FixedInput {W B X D : Type} (V : ValueAccount W B X)
    (move : (V.better ≃r V.better) → Equiv.Perm D) (pick : D → X) : Prop :=
  (∀ σ, Equivariant (move σ) σ pick) ∧
  ∃ d, Undominated V (pick d) ∧ ∀ σ, move σ d = d

namespace Pair

open TruthCore.Causality.GoodFavouring.Model (better rational goodGeneral)

/-- A code and a signal agree for c and differ for d. The signal has no
assigned candidate without the code. All four combinations occur. -/
abbrev Datum := Bool × Bool

def read (d : Datum) : Outcome := if d.1 = d.2 then .c else .d

/-- Every input is a world. The world-relative existence table is specified
separately, on the two individuals from the earlier example. -/
def table : ValueAccount Datum Bool Outcome where
  ontic := ⟨⟨fun _ _ => True⟩, fun w b => w.1.xor w.2 = b, fun _ _ _ => False⟩
  better := better .actual
  realized w x := x = read w
  inhabits := Example.members

/-- Flipping the signal exchanges the winners. A permutation affecting only
losers leaves both input coordinates alone. -/
def recode (σ : table.better ≃r table.better) : Equiv.Perm Datum :=
  if σ .c = .d then flipSecond else Equiv.refl _

/-- A mask indicates which coordinates are given. All histories agree on
the rule, ranking and distribution. The choice cells use only the indicated
inputs. No agent or process producing those inputs is modelled. -/
def frame : BranchingFrame Unit Datum (Bool × Bool) where
  traverses _ _ := True
  choice _ mask := Setoid.ker fun h => (mask.1 && h.val.1, mask.2 && h.val.2)

def out (h : frame.Through ()) := read h.val

/-- Both tied winners are possible at every cell given neither coordinate
or just one. Giving both fixes the outcome. Different full inputs can give
the same outcome, and no constant level singles out the full input. -/
def Cells : Prop :=
  ∀ h : frame.Through (),
    (∀ mask, mask ≠ (true, true) →
      ∀ x, x ∈ CellRange mask h out ↔ Undominated table x) ∧
    SelectsActual (true, true) h out ∧
    (∃ k, out k = out h ∧ ¬ InCell (true, true) h k) ∧
    (∀ a, InvariantExplanans frame () a → ¬ Cstit a h (InCell (true, true) h))

def Controls : Prop :=
  (table.better = rational .actual ∧ table.better = goodGeneral .actual) ∧
  EqualLowerSets table ∧ ExclusiveRealization table ∧
  BareValueFoundationAt table (fun _ => True) (false, false) ∧
  ¬ InvariantRealization table ∧
  (∀ σ, Equivariant (recode σ) σ read) ∧
  Invariant (Set.range recode) (uniformLaw Datum) ∧
  (∀ x, x ∈ ((uniformLaw Datum).map read).support ↔ Undominated table x) ∧
  (∀ σ : table.better ≃r table.better, ∀ x,
    ((uniformLaw Datum).map read) (σ x) = ((uniformLaw Datum).map read) x) ∧
  Cells

end Pair

/-- The probability statement concerns the distribution before observing a
datum. The movement statement concerns each datum selecting an eligible
candidate, under bare X1 and equality of lower sets. The last two controls
exhibit fixed and moving inputs on different rankings. -/
def InputCertificate : Prop :=
  (∀ (D X : Type) (μ : PMF D) (t : Equiv.Perm D) (σ : Equiv.Perm X) (pick : D → X),
    (∀ d, μ (t d) = μ d) → Equivariant t σ pick →
    ∀ x, (μ.map pick) (σ x) = (μ.map pick) x) ∧
  (∀ (W B X D : Type) (V : ValueAccount W B X) (concrete : B → Prop) (w : W)
    (move : (V.better ≃r V.better) → Equiv.Perm D) (pick : D → X),
    EqualLowerSets V → BareValueFoundationAt V concrete w →
    (∀ σ, Equivariant (move σ) σ pick) →
    ∀ d, Undominated V (pick d) →
      ∃ σ : V.better ≃r V.better, σ (pick d) ≠ pick d ∧ move σ d ≠ d) ∧
  (let V := Example.constantC (TruthCore.Causality.GoodFavouring.Model.better .cBetter)
   EqualLowerSets V ∧ PermissiveLaw V ∧ FixedInput V (fun _ => Equiv.refl Unit) (fun _ => .c)) ∧
  Pair.Controls

end TruthCore.Explanation.ValueSelection.Inputs
