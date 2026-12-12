module

public import TruthCore.Models.PopulationClosureSeparation
public import TruthCore.Case.Catholicism.StageOne.NecessaryIndividual.FinitePopulationCover
public import TruthCore.Latin.Aquinas.DeEnte.ClosedSupplierCone
public import Mathlib.Logic.Relation

/-! Analyst conditions for combining absences. A menu is a set of alternatives,
one of which must be present. The rules govern membership alone. Their adequacy
as restrictions on possibilities is open. Attribution deferred. -/

@[expose] public section
namespace TruthCore.Modal.PopulationRequirements
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual
open TruthCore.Isabelle.AFP.NotesOnGoedel.GoedelVariantHOML1 (ExistsAt)

variable {I W : Type}

/-- Both families are stipulated on one rigid roster, independently of access. -/
structure Rules (I : Type) where
  required : Set (Set I)
  triggered : I → Set (Set I)

def Viable (r : Rules I) (S : Set I) : Prop :=
  ∀ x ∈ S, ∀ A ∈ r.triggered x, (S ∩ A).Nonempty

def Admissible (r : Rules I) (S : Set I) : Prop :=
  Viable r S ∧ ∀ A ∈ r.required, (S ∩ A).Nonempty

def pop (p : ExistsAt W I) (v : W) : Set I := {x | p x v}

def Sound (r : Rules I) (F : Frame W) (p : ExistsAt W I) (w : W) : Prop :=
  ∀ v, F.access w v → Admissible r (pop p v)

/-- Local sufficiency for omission. A successful restriction need only
contain an accessible population. No individual is guaranteed to remain. -/
def Thinning (r : Rules I) (F : Frame W) (p : ExistsAt W I) (w : W) : Prop :=
  ∀ v, F.access w v → ∀ S ⊆ pop p v, Admissible r S →
    ∃ z, F.access w z ∧ pop p z ⊆ S

/-- Each unconditional demand can use its own viable subpopulation.
No such subpopulation need itself be accessible. -/
def Survival (r : Rules I) (F : Frame W) (p : ExistsAt W I) (w : W) : Prop :=
  ∀ u v, F.access w u → F.access w v → ∀ A ∈ r.required,
    ∃ S ⊆ pop p u ∩ pop p v, Viable r S ∧ (S ∩ A).Nonempty

/-- Follow zero or more singleton requirements, from trigger to required member. -/
def Forces (r : Rules I) : I → I → Prop :=
  Relation.ReflTransGen (fun x y => {y} ∈ r.triggered x)

/-- A test on the rules alone. Starting from the unconditional menus and
following triggers from any of their members, each menu encountered must
be directed under finite chains of singleton requirements. -/
def DirectedRequirements (r : Rules I) : Prop :=
  ∃ D : Set (Set I), r.required ⊆ D ∧
    ∀ A ∈ D, DirectedOn (Forces r) A ∧ ∀ x ∈ A, r.triggered x ⊆ D

/-- A finite mandatory menu already forces a common occupant given sound
directed rules and a successor, without any sufficiency assumption. -/
def FiniteCost : Prop :=
  ∀ (I W : Type) (r : Rules I) (F : Frame W) (p : ExistsAt W I) (w : W),
    Sound r F p w → DirectedRequirements r → AccessibleSuccessor F w →
    ∀ A ∈ r.required, A.Finite → ∃ x ∈ A, ∀ v, F.access w v → p x v

/-- Each clause has a body of required presences and one positive head.
The body can be empty or infinite. -/
def HornClosed (L : Set I → I → Prop) (S : Set I) : Prop :=
  ∀ A x, L A x → A ⊆ S → x ∈ S

def HornCost : Prop :=
  ∀ (I W : Type) (L : Set I → I → Prop) (F : Frame W) (p : ExistsAt W I) (w : W),
    AccessibleSuccessor F w → DeDicto F p w →
    (∀ v, F.access w v → HornClosed L (pop p v)) →
    (∀ v, F.access w v → ∀ S ⊆ pop p v, HornClosed L S →
      ∃ z, F.access w z ∧ pop p z ⊆ S) →
    ∃ x, L ∅ x ∧ ∀ v, F.access w v → p x v

def Audit : Prop :=
  (∀ (I W : Type) (r : Rules I) (F : Frame W) (p : ExistsAt W I) (w : W),
    Sound r F p w → AbsenceAmalgamation F p w → Survival r F p w) ∧
  FiniteCost ∧ HornCost

namespace Control
open TruthCore.Models.PopulationClosureSeparation

def optional : Rules Individual :=
  ⟨{{.b}}, fun x => {A | x = .c ∧ A = {.a, .d}}⟩

def compulsory : Rules Individual :=
  { optional with required := {{.b}, {.c}} }

def restricted : Frame World := ⟨fun _ v => v ≠ .b⟩

def tailRules : Rules Nat :=
  ⟨{Set.univ}, fun n => {{n+1}}⟩

def Tests : Prop :=
  (Sound optional frame present .abc ∧ Thinning optional frame present .abc ∧
    DirectedRequirements optional ∧ AbsenceAmalgamation frame present .abc ∧
    ¬ ExactMeetClosure frame present .abc) ∧
  (Sound compulsory restricted present .abc ∧ Thinning compulsory restricted present .abc ∧
    ¬ Survival compulsory restricted present .abc ∧
    ¬ AbsenceAmalgamation restricted present .abc) ∧
  (Sound optional restricted present .abc ∧ Survival optional restricted present .abc ∧
    ¬ Thinning optional restricted present .abc) ∧
  (Sound tailRules finiteCoverTailFrame finiteCoverTailPresent 0 ∧
    Thinning tailRules finiteCoverTailFrame finiteCoverTailPresent 0 ∧
    DirectedRequirements tailRules ∧
    DeDicto finiteCoverTailFrame finiteCoverTailPresent 0 ∧
    ¬ DeRe finiteCoverTailFrame finiteCoverTailPresent 0)

end Control
end TruthCore.Modal.PopulationRequirements
