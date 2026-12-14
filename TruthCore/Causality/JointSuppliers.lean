module

public import TruthCore.Causality.MaximumCausation
public import TruthCore.Causality.JointGroups
public import TruthCore.Causality.HeadlessCausalAncestry

/-! Analyst test of a proposed interpretation of two causes of the same esse.
The bearer profile stays fixed. Rows vary contributions to a specified
recipient, with a single target event in each test. Attribution deferred. -/

@[expose] public section
namespace TruthCore.Causality.JointSuppliers
open TruthCore.Causality.MaximumCausation (graph SeparateSuppliers)
open TruthCore.Causality.JointGroups (Exercise)
open TruthCore.Causality.HeadlessCausalAncestry (AncestorCone)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)

variable {B P R : Type} (p : Profile B P R)
abbrev Node := {x // p.InAct x p.esse}
abbrev Table := Node p → Set (Node p) → Prop

/-- At x, A selects admissible rows and D records delivery of x's esse.
Only exercises of actual suppliers are contributors. A row is a set of
active bearers in this test. The actual row activates everyone. -/
def trial (A D : Table p) (x : Node p) :
    Exercise (Node p) (Option (Node p)) Unit (Set (Node p)) where
  groups := {
    contributors := fun _ => {e | ∃ y, (graph p).edge y x ∧ e = some y}
    enablers := fun _ => ∅
    effect := fun _ => none
    admitted := fun _ => ∃ y, (graph p).edge y x }
  bearer := fun e => e.getD x
  occurs := fun s e => match e with
    | none => D x s
    | some y => y ∈ s
  allowed := A x
  actual := Set.univ
  exercised := fun _ => ∃ y, (graph p).edge y x

/-- Each supplier has a test retaining its exercise in which only bearers
upstream of it (including itself) are active. -/
def Isolation (A : Table p) : Prop :=
  ∀ x y, (graph p).edge y x → ∃ s, A x s ∧ y ∈ s ∧ s ⊆ AncestorCone (graph p) y

/-- A single exercise guarantees delivery within the admissible rows.
Other exercises may be inseparable from it. -/
def Individual (A D : Table p) : Prop :=
  ∀ x y, (graph p).edge y x → (trial p A D x).suffices {some y} none

/-- Every admissible success for a recipient still uses at least one of
that recipient's actual suppliers. -/
def RetainsInput (A D : Table p) : Prop :=
  ∀ x, (∃ y, (graph p).edge y x) → ∀ s, A x s → D x s →
    ∃ y, (graph p).edge y x ∧ y ∈ s

/-- The exercises common to two successful rows give an admissible
successful row for the very same recipient. -/
def Intersection (A D : Table p) : Prop :=
  ∀ x, (∃ y, (graph p).edge y x) → ∀ s t, A x s → A x t → D x s → D x t →
    A x (s ∩ t) ∧ D x (s ∩ t)

/-- Check coherence of the all-active row and joint sufficiency in
every test with a nonempty contributor list. -/
def Joint (A D : Table p) : Prop :=
  ∀ x, (∃ y, (graph p).edge y x) →
    (trial p A D x).coherent ∧ (trial p A D x).jointlySufficient ()

def upstream : Table p :=
  fun _ s => ∀ y ∈ s, AncestorCone (graph p) y ⊆ s

def one : Table p := fun x s => ∃ y, (graph p).edge y x ∧ y ∈ s

def every : Table p := fun x s => ∀ y, (graph p).edge y x → y ∈ s

def unrestricted : Table p := fun _ _ => True

def fixed : Table p := fun _ s => s = Set.univ

/-- Even a coherent, jointly sufficient realization of the four rules
can be recovered from joining itself, under composition. -/
def Realization : Prop :=
  ∀ (B P R : Type) (q : Profile B P R), ActualEsseCauseComposes q →
    (LocalForksJoin (graph q) ↔
      ∃ A D, Isolation q A ∧ Individual q A D ∧ RetainsInput q A D ∧
        Intersection q A D ∧ Joint q A D)

namespace Control
open TruthCore.Causality.MaximumCausation.Control (plural excluded failure)
open TruthCore.Causality.RootPositiveIntellectWillControl (profile)
open TruthCore.Causality.SourceForest (WeaklyConnected)
open TruthCore.Case.Catholicism (transferMore)

def r : Node plural := ⟨.recipient, trivial⟩
def a : Node plural := ⟨.source, trivial⟩
def b : Node plural := ⟨.supporter, trivial⟩

/-- Same actual suppliers and target in all four omissions. -/
def Tests : Prop :=
  (Isolation profile (upstream profile) ∧ Individual profile (upstream profile) (one profile) ∧
    RetainsInput profile (upstream profile) (one profile) ∧
    Intersection profile (upstream profile) (one profile) ∧
    Joint profile (upstream profile) (one profile) ∧ LocalForksJoin (graph profile)) ∧
  excluded plural ∧ ActualEsseCauseComposes plural ∧ WeaklyConnected (graph plural) ∧
  failure plural ∧ SeparateSuppliers plural (transferMore true) ∧ ¬ LocalForksJoin (graph plural) ∧
  (let A := unrestricted plural
   let D := every plural
   let E := one plural
   let F := fixed plural
   let m := trial plural A D r
   (Joint plural A D ∧ Isolation plural A ∧ RetainsInput plural A D ∧
     Intersection plural A D ∧ ¬ Individual plural A D ∧
     m.indispensable () (some a) ∧ m.indispensable () (some b) ∧
     ¬ m.suffices {some a} none ∧ ¬ m.suffices {some b} none) ∧
   (Joint plural A E ∧ Isolation plural A ∧ Individual plural A E ∧
     RetainsInput plural A E ∧ ¬ Intersection plural A E) ∧
   (Joint plural F D ∧ Individual plural F D ∧ RetainsInput plural F D ∧
     Intersection plural F D ∧ ¬ Isolation plural F) ∧
   (Joint plural A A ∧ Isolation plural A ∧ Individual plural A A ∧
     Intersection plural A A ∧ ¬ RetainsInput plural A A))

end Control
end TruthCore.Causality.JointSuppliers
