module

public import TruthCore.Causality.JointSuppliers
public import TruthCore.Explanation.BorrowedExercise

/-! Power for contributing to one recipient's esse. The network at x
contains the suppliers' exercises and the lending records for those
exercises. The delivery of x's esse is a separate test. Analyst formulation. -/

@[expose] public section
namespace TruthCore.Causality.GivenPower
open TruthCore.Causality.JointSuppliers
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.JointGroups (Exercise)
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Explanation.BorrowedExercise
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)

variable {B P R E G S : Type} (p : Profile B P R)

def Shared (x : Node p) : Prop :=
  ∃ y z, (graph p).edge y x ∧ (graph p).edge z x ∧ y ≠ z

abbrev Networks (E G S : Type) := Node p → Exercise (Node p) E G S
abbrev Powers (E S : Type) := Node p → S → E → Prop

variable (m : Networks p E G S) (cap : Powers p E S)

/-- Each supplier of a shared recipient has an actual exercise with
inductive supply from actual exercises of retained powers. -/
def Supplied : Prop :=
  ∀ x, Shared p x → ∀ y, (graph p).edge y x →
    ∃ e, (m x).bearer e = y ∧ (m x).occurs (m x).actual e ∧
      Supply (lentGroups (m x)) (OwnActive (m x) (cap x)) e

/-- At most one bearer per shared recipient, allowing several events. -/
def OneBearer : Prop :=
  ∀ x, Shared p x → ∀ e f, OwnActive (m x) (cap x) e → OwnActive (m x) (cap x) f →
    (m x).bearer e = (m x).bearer f

/-- In each actual lending record for a borrowed power, at least one
contributor causes the holder's own esse. No claim about enablers. -/
def LenderCause : Prop :=
  ∀ x, Shared p x → ∀ g, Lender (m x) (m x).actual g →
    Borrowed (m x) (cap x) ((m x).groups.effect g) →
    ∃ c ∈ (m x).groups.contributors g,
      (graph p).edge ((m x).bearer c) ((m x).bearer ((m x).groups.effect g))

/-- The selected exercise power remains available in all allowed rows
when the exercise has an actual lender. -/
def Stable : Prop :=
  ∀ x, Shared p x → ∀ g, Lender (m x) (m x).actual g →
    Essential (m x) (cap x) ((m x).groups.effect g)

/-- Where none of this actual record's contributors causes the holder's
own esse, some allowed row removes all lending for this exercise. -/
def Withdrawal : Prop :=
  ∀ x, Shared p x → ∀ g, Lender (m x) (m x).actual g →
    (∀ c ∈ (m x).groups.contributors g,
      ¬ (graph p).edge ((m x).bearer c) ((m x).bearer ((m x).groups.effect g))) →
    ∃ s, (m x).allowed s ∧ ¬ Lent (m x) s ((m x).groups.effect g)

namespace Control
open TruthCore.Causality.MaximumCausation.Control (plural)
open TruthCore.Causality.JointSuppliers.Control (a b r)
open TruthCore.Causality.RootPositiveIntellectWillControl (profile)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)

inductive Event | direct | loan | use
abbrev Row := Set (Node plural) × Bool

/-- The first coordinate is exactly the old row of contributions to r.
The second controls a different exercise by a, lending to b for its
contribution. The loan can occur while b is idle. -/
def network (fixedLoan : Bool) : Networks plural Event Unit Row := fun _ =>
  { groups := { contributors := fun _ => {.loan}
                enablers := fun _ => ∅
                effect := fun _ => .use
                admitted := fun _ => True }
    bearer := fun e => match e with | .use => b | _ => a
    occurs := fun s e => match e with
      | .direct => a ∈ s.1
      | .loan => s.2 = true
      | .use => b ∈ s.1
    allowed := fun s => (b ∈ s.1 → s.2 = true) ∧ (fixedLoan = true → s.2 = true)
    actual := (Set.univ, true)
    exercised := fun _ => True }

def conditionalPower : Powers plural Event Row :=
  fun _ s e => match e with | .use => s.2 = true | _ => True

/-- Every old exercise row extends to the new scenarios. The projection
agrees at both actual contributors, including rows where delivery fails. -/
def Matches (fixedLoan : Bool) : Prop :=
  let m := network fixedLoan r
  let t := trial plural (unrestricted plural) (every plural) r
  m.coherent ∧ PowerRequired m (conditionalPower r) ∧
  Instrument m (conditionalPower r) .use ∧
  (∀ s, m.allowed (s, true)) ∧
  (∀ s, m.allowed s → (m.occurs s .direct ↔ t.occurs s.1 (some a)) ∧
    (m.occurs s .use ↔ t.occurs s.1 (some b)) ∧
    (m.occurs s .use → m.occurs s .loan)) ∧
  ∃ s, m.allowed s ∧ conditionalPower r s .use ∧ ¬ m.occurs s .use

def Tests : Prop :=
  JointSuppliers.Control.Tests ∧
  (∀ k, Matches k ∧ Supplied plural (network k) conditionalPower ∧
    OneBearer plural (network k) conditionalPower ∧
    ¬ LenderCause plural (network k) conditionalPower) ∧
  (Withdrawal plural (network false) ∧ ¬ Stable plural (network false) conditionalPower) ∧
  (Stable plural (network true) conditionalPower ∧ ¬ Withdrawal plural (network true)) ∧
  (Secondary (network false r) capAll .use ∧
    Supplied plural (network false) (fun _ => capAll) ∧
    Stable plural (network false) (fun _ => capAll) ∧
    LenderCause plural (network false) (fun _ => capAll) ∧
    ¬ OneBearer plural (network false) (fun _ => capAll)) ∧
  (Shared profile r ∧ Supplied profile (network true) conditionalPower ∧
    OneBearer profile (network true) conditionalPower ∧
    Stable profile (network true) conditionalPower ∧ Withdrawal profile (network true) ∧
    LenderCause profile (network true) conditionalPower ∧ LocalForksJoin (graph profile))

end Control
end TruthCore.Causality.GivenPower
