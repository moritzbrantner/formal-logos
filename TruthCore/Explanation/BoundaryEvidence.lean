module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import TruthCore.Explanation.JointExistence
public import TruthCore.Logic.JustificationIntrospection

/-!
# Can a finite inspection distinguish a source from a positive boundary?

Analyst tests for #143. Attribution deferred. The accounting unit is
stipulated. Its application to existence is open. See
docs/notes/boundary-evidence.md.
-/

@[expose] public section

namespace TruthCore.Explanation.BoundaryEvidence

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ContributionDescent
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.JointExistence (SourceStops)
open TruthCore.Explanation.LocalDescent (Earlier)
open TruthCore.Explanation.PSRStrength
open TruthCore.Logic.JustificationIntrospection (Knows)
open TruthCore.Modal (Frame)

/-- One finite set of accounts in the application. Each is assigned to
a bearer. Count internal transfers from i to j, an upper allowance for
other receipts and available stock, and a lower bound on separate output.
Use one unit throughout. No completeness or conservation is built in. -/
structure Panel (I B : Type) where
  bearer : I → B
  send : I → I → ℕ
  allowance : I → ℕ
  output : I → ℕ

variable {W B F I : Type} [Fintype I]

/-- OPEN. A positive internal transfer tracks an eligible path of reasons
for the bearers' existence facts. Other paths may exist. -/
def Mapped (A : Arena W B F) (w : W) (c : B → Prop) (p : Panel I B) : Prop :=
  ∀ i j, 0 < p.send i j → (graph A w c).edge (p.bearer i) (p.bearer j)

/-- OPEN. Unless the existence fact is a permitted input, the output and
onward transfers together are covered by receipts and the allowance. -/
def Covered (A : Arena W B F) (stop : F → Prop) (p : Panel I B) : Prop :=
  ∀ i, ¬ stop (A.exist (p.bearer i)) →
    p.output i + (∑ j, p.send i j) ≤ p.allowance i + ∑ j, p.send j i

/-- OPEN. Compare the totals. Each positive output belongs to a contingent
target with true earlier existence facts. -/
def ExcessAt (A : Arena W B F) (w : W) (p : Panel I B) : Prop :=
  (∑ i, p.allowance i) < (∑ i, p.output i) ∧
  ∀ i, 0 < p.output i → Contingent A w (A.exist (p.bearer i)) ∧
    ∀ y, Earlier A w y (p.bearer i) → A.holds w (A.exist y)

/-- Epistemic alternatives index whole accounts. Worlds internal to an
account are the worlds used for contingency. -/
def Evidence (A : Arena W B F) (w : W) (c : B → Prop) (stop : F → Prop)
    (p : Panel I B) : Prop :=
  Mapped A w c p ∧ Covered A stop p ∧ SourceStops A w c stop ∧ ExcessAt A w p

/-- Conditioning on the full evidence gives knowledge in the frame sense.
Conversely, if assignments can be chosen after accepting determination,
a two-account panel can be manufactured under the displayed background. -/
def Assessment : Prop :=
  (∀ (V W B F I : Type) [Fintype I] (E : Frame V) (a : V)
      (A : V → Arena W B F) (w : V → W) (c : V → B → Prop)
      (stop : V → F → Prop) (p : V → Panel I B),
    TruthCore.Modal.Reflexive E →
    Knows E (fun v => Evidence (A v) (w v) (c v) (stop v) (p v)) a →
    Knows E (fun v => DeterminationAt (A v) (w v) (c v)) a ∧
      DeterminationAt (A a) (w a) (c a)) ∧
  (∀ (W B F : Type) (m : Profile W B) (holds : W → F → Prop)
      (exist : B → F) (explains : W → F → F → Prop) (w : W),
    let A := arenaOn m holds exist explains
    Coherent A → SomeContingentExistenceAt A w →
    ContingentExistenceHasAncestor m holds exist explains w →
    (∀ y z, Earlier A w y z → holds w (exist y)) →
    (DeterminationAt A w m.concrete ↔
      ∃ (stop : F → Prop) (p : Panel Bool B), Evidence A w m.concrete stop p))

namespace Model

/-- A feed transfers one unit to the meter, which delivers one. -/
def pair (x z : B) (a : ℕ) : Panel Bool B where
  bearer i := if i then z else x
  send i j := if !i && j then 1 else 0
  allowance i := if i then 0 else a
  output i := if i then 1 else 0

inductive Case | sourced | boundary | addition
  deriving DecidableEq

def facts : Case → Arena Bool Nat Nat
  | .sourced => ContributionDescent.Model.arena
  | _ => Control.regress

def input : Case → Nat → Prop
  | .sourced => (· = 0)
  | .boundary => fun _ => False
  | .addition => (· = 3)

def panel : Case → Panel Bool Nat
  | .sourced => pair 0 2 0
  | .boundary => pair 3 2 1
  | .addition => pair 3 2 0

def verdict (v : Case) := DeterminationAt (facts v) false (fun _ => True)
def restricted (v : Case) := SourceStops (facts v) false (fun _ => True) (input v)

/-- Observe the internal transfer and output by role. Optionally require
agreement on the allowance or on whether the input policy is restricted
to sources. Identities behind the roles are not reported. -/
def view (meter policy : Bool) : Frame Case where
  access v u := (panel v).send = (panel u).send ∧ (panel v).output = (panel u).output ∧
    (meter = true → (panel v).allowance = (panel u).allowance) ∧
    (policy = true → (restricted v ↔ restricted u))

def Tests : Prop :=
  (∀ v, Mapped (facts v) false (fun _ => True) (panel v) ∧
    Covered (facts v) (input v) (panel v)) ∧
  (∀ v, restricted v ↔ v ≠ .addition) ∧
  (∀ v, ExcessAt (facts v) false (panel v) ↔ v ≠ .boundary) ∧
  (∀ v, verdict v ↔ v = .sourced) ∧
  (∀ meter policy, TruthCore.Modal.Reflexive (view meter policy) ∧
    (Knows (view meter policy) verdict .sourced ↔ meter = true ∧ policy = true))

end Model
end TruthCore.Explanation.BoundaryEvidence
