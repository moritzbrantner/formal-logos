module

public import TruthCore.Causality.PowerIndividuation
public import TruthCore.Causality.IntentionalUnity
public import TruthCore.Causality.CapacityInterface

/-! Analyst comparison for #143. Attribution deferred. Hold outward
determinations fixed and ask whether a single actual operation concerns
both objects. Incidence alone asserts neither cognition nor capacity.
The proposed dictionary assigns exercise facts to natures only through
a separate premise. -/
@[expose] public section
namespace TruthCore.Causality.InnerIndividuation

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Causality.IntentionalUnity
open TruthCore.Causality.PossibiliaContent (RootsConstitutivelySimple)

variable {W B T R O E A P C D : Type}

/-- Retain all outward items D. For objects C keep just the diagonal,
which asks for occurrence concerning one object at a time. -/
def singles (full : P → D ⊕ (C × C) → Prop) (p : P) : D ⊕ C → Prop :=
  Sum.elim (fun d => full p (.inl d)) (fun c => full p (.inr (c,c)))

/-- OperationAt consults only existence. Read it on the very ontology
of the grounding profile. No causal field enters the interpretation. -/
abbrev aligned (m : Profile W B) (K : CausalityFrame W B T R) :=
  { K with history := { K.history with ontic := m.ontic } }

/-- OPEN. Joint incidence at each compared root agrees with its
world-independent entry. Changing exercises can defeat this. -/
def RecordsPairs (m : Profile W B) (w : W) (K : CausalityFrame W B T R)
    (occurs : W → O → Prop) (bearer : O → B) (exercise : O → E)
    (concerns : O → C → Prop) (nature : B → P) (full : P → D ⊕ (C × C) → Prop) : Prop :=
  ∀ v, v = w ∨ m.ontic.frame.access w v → ∀ x, ActualRoot m v x → ∀ c d,
    full (nature x) (.inr (c,d)) ↔ ∃ e o,
      OperationAt (aligned m K) v occurs bearer exercise x e o ∧
        ObjectOf concerns o c ∧ ObjectOf concerns o d

/-- OPEN. When each object occurs, both occur at a common exercise index.
The operations at that index may still differ. The index may depend on
the pair and the bearer. This does not require an exercise for every object. -/
def SharedExercise (m : Profile W B) (w : W) (K : CausalityFrame W B T R)
    (occurs : W → O → Prop) (bearer : O → B) (exercise : O → E)
    (concerns : O → C → Prop) : Prop :=
  ∀ v, v = w ∨ m.ontic.frame.access w v → ∀ x, ActualRoot m v x →
    let attends := fun e c => ∃ o, OperationAt (aligned m K) v occurs bearer exercise x e o ∧
      ObjectOf concerns o c
    ∀ c d, (∃ e, attends e c) → (∃ e, attends e d) → ∃ e, attends e c ∧ attends e d

/-- OPEN. Extend the single-world simplicity claim to the compared worlds. -/
def SimpleRoots (m : Profile W B) (w : W) (real : B → A → Prop) : Prop :=
  ∀ v, v = w ∨ m.ontic.frame.access w v → RootsConstitutivelySimple m v real

/-- OPEN. The immediate realizers of the selected operations at those
roots count as real constituents. -/
def IntrinsicAtRoots (m : Profile W B) (w : W) (K : CausalityFrame W B T R)
    (occurs : W → O → Prop) (bearer : O → B) (exercise : O → E)
    (real : B → A → Prop) (realize : O → A) : Prop :=
  ∀ v, v = w ∨ m.ontic.frame.access w v → ∀ x, ActualRoot m v x → ∀ e,
    IntrinsicOperationRealizersAt (aligned m K) v occurs bearer exercise real realize x e

namespace Control
open TruthCore.Causality.RetainedGround.Model (swap)
open TruthCore.Causality.PowerIndividuation.Control (fixed seen)
open TruthCore.Causality.RootMultiplication (SameActProfile UnlimitedBeingsShareNature)
open TruthCore.Causality.RootIndividuation (Basis Matches Separates)
open TruthCore.Causality.RootPurity (UnlimitedDeterminationsArePure)
open TruthCore.Causality.RootPurity.Control (none1 none2)
open TruthCore.Causality.RootPerfectionExclusion (ActualProfile UnexplainedAbsence)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.CapacityInterface (Capacity)
open TruthCore.Latin.Aquinas.SummaTheologiae (IndividuatingBasisIsIncommunicableReading)

def frame : CausalityFrame Bool Bool Unit Unit where
  history := ⟨swap.ontic, fun v b _ => v = b, ()⟩
  GivesAt := fun _ _ _ _ => False
  CausesIn := fun _ _ _ => False
  MovesIn := fun _ _ _ => False
  DependsForBeing := none2
  PriorSimply := none2
  esse := ()

abbrev Token := Bool × Option Bool
abbrev Item := Bool ⊕ (Bool × Bool)
abbrev Nature := Bool × Bool → Prop

/-- Each exercises both separate operations. The first also exercises the
joint one. The object rule is uniform and ignores the subject. -/
def occurs (v : Bool) (o : Token) := v = o.1 ∧ (o.2 ≠ none ∨ v = false)
def concerns (o : Token) (c : Bool) := o.2 = none ∨ o.2 = some c
def real (_ : Bool) (_ : Unit) : Prop := True
def realize (_ : Token) : Unit := ()

/-- Only object pairs enter the nature values. Every outward item is
present. No test asks which bearer it is. -/
def nature (x : Bool) : Nature := fun cd => cd.1 = cd.2 ∨ x = false
def full (p : Nature) : Item → Prop := Sum.elim (fixed false) p
def has (x : Bool) := full (nature x)

/-- Set the aptitude for the joint exercise independently for the second
bearer. Both have all single aptitudes when present. -/
def able (extra : Prop) : Capacity Bool Bool (Bool × Bool) :=
  ⟨fun v x cd => v = x ∧ (nature x cd ∨ extra)⟩

def Tests : Prop :=
  SameActProfile (seen fixed) false true ∧
  ActualRootExistsAt swap false ∧ IndividuatingBasisIsIncommunicableReading nature ∧
  Basis swap false nature nature ∧ Matches swap false nature (singles full) ∧
  Separates swap false nature full ∧
  RecordsPairs swap false frame occurs Prod.fst Prod.snd concerns nature full ∧
  SimpleRoots swap false real ∧
  IntrinsicAtRoots swap false frame occurs Prod.fst Prod.snd real realize ∧
  OperationProfileComplete Prod.fst Prod.snd realize ∧
  ¬ SharedExercise swap false frame occurs Prod.fst Prod.snd concerns ∧
  ¬ Matches swap false nature full ∧ ¬ Separates swap false nature (singles full) ∧
  ¬ NecessaryActualRootAt swap false ∧ ¬ UnlimitedBeingsShareNature none1 none2 nature nature ∧
  (∀ extra x cd, nature x cd → (able extra).possesses x x cd) ∧
  (∀ extra, (able extra).possesses true true (false,true) ↔ extra) ∧
  (∀ pure, UnlimitedDeterminationsArePure none1 none2 nature nature has pure →
    pure (.inr (false,true))) ∧
  (∀ adm, adm (ActualProfile has false) →
    UnexplainedAbsence adm has true (.inr (false,true)))

end Control
end TruthCore.Causality.InnerIndividuation
