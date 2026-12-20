module

public import TruthCore.Results.Causality.StableExercise.Solution
import TruthCore.Results.Causality.InnerIndividuation.Solution

/-! The exact cost of pair recording on the shared exercise route.
Analyst formulations. Attribution deferred. -/
@[expose] public section
namespace TruthCore.Results.Causality.StableExercise

open TruthCore.Causality.StableExercise
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Causality.CapacityInterface (Capacity)
open TruthCore.Causality.IntentionalUnity
open TruthCore.Causality.InnerIndividuation
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)

theorem criterion {W B T R O E A P C D : Type} (m : Profile W B) (w : W)
    (K : CausalityFrame W B T R) (occurs : W → O → Prop) (bearer : O → B)
    (exercise : O → E) (concerns : O → C → Prop) (real : B → A → Prop) (realize : O → A)
    (able : Capacity W B (C × C)) (nature : B → P) (full : P → D ⊕ (C × C) → Prop)
    (inventory : Inventory m w able nature full)
    (trials : Trials m w K occurs bearer exercise concerns able)
    (shared : SharedExercise m w K occurs bearer exercise concerns)
    (simple : SimpleRoots m w real)
    (intrinsic : IntrinsicAtRoots m w K occurs bearer exercise real realize)
    (complete : OperationProfileComplete bearer exercise realize) :
    RecordsPairs m w K occurs bearer exercise concerns nature full ↔
      SinglesActive m w K occurs bearer exercise concerns able := by
  refine ⟨?_, fun h => bySingles m w K occurs bearer exercise concerns real realize able
    nature full inventory trials h shared simple intrinsic complete⟩
  intro record v hv x hx c hc
  obtain ⟨e, o, ho, hc, _⟩ := (record v hv x hx c c).mp ((inventory v hv x hx c c).mpr hc)
  exact ⟨e, o, ho, hc⟩

namespace Repeat
open TruthCore.Causality.StableExercise.Control (model)
open TruthCore.Causality.InnerIndividuation.Control (frame real)

def happens (v o : Bool) := o = v
def subject (_ : Bool) := false
def realizes (_ : Bool) := ()
def about (keep : Prop) (o c : Bool) := o = false ∨ c = false ∨ keep
def power : Capacity Bool Bool (Bool × Bool) := ⟨fun _ x _ => x = false⟩
def profile (x : Bool) (_ : Unit ⊕ (Bool × Bool)) := x = false

/-- One operation at each world, changing exercise index. Both objects
belong to the first. The second can omit the second object. -/
theorem compare (keep : Prop) :
    Inventory model false power id profile ∧
    Trials model false frame happens subject id (about keep) power ∧
    SharedExercise model false frame happens subject id (about keep) ∧
    SimpleRoots model false real ∧
    IntrinsicAtRoots model false frame happens subject id real realizes ∧
    OperationProfileComplete subject id realizes ∧
    ¬ Recurs model false frame happens subject id ∧
    (RecordsPairs model false frame happens subject id (about keep) id profile ↔ keep) := by
  obtain ⟨roots, _, _, simple, _⟩ := tests
  have inv : Inventory model false power id profile := fun _ _ _ _ _ _ => Iff.rfl
  have tr : Trials model false frame happens subject id (about keep) power := by
    intro v _ x hx c d
    exact ⟨fun _ => ⟨false, Or.inl rfl, ⟨hx.1, hx.2⟩, false, false,
      ⟨hx.1.2, rfl, Eq.symm hx.1.2, rfl⟩, Or.inl rfl, Or.inl rfl⟩, fun _ => hx.1.2⟩
  have shared : SharedExercise model false frame happens subject id (about keep) := by
    rintro v _ x _ attends c d ⟨_, p, hp, cp⟩ ⟨_, q, hq, dq⟩
    exact ⟨v, ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.1⟩, cp⟩,
      q, ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.1⟩, dq⟩
  have inside : IntrinsicAtRoots model false frame happens subject id real realizes :=
    fun _ _ _ _ _ _ _ => trivial
  have complete : OperationProfileComplete subject id realizes :=
    fun _ _ h => congrArg (fun t : Bool × Bool × Unit => t.2.1) h
  refine ⟨inv, tr, shared, simple, inside, complete, ?_, ?_⟩
  · intro h
    obtain ⟨o, _, occ, _, he⟩ := h false (Or.inl rfl) true (Or.inr trivial)
      false (roots false) (roots true) false ⟨false, rfl, rfl, rfl, rfl⟩
    exact Bool.false_ne_true (Eq.trans (Eq.symm he) occ)
  · apply (criterion model false frame happens subject id (about keep) real realizes power
      id profile inv tr shared simple inside complete).trans
    constructor
    · intro h
      obtain ⟨_, o, ⟨_, ho, _, _⟩, hc⟩ := h true (Or.inr trivial) false (roots true) true rfl
      exact (hc.resolve_left (fun hn => (Ne.symm Bool.false_ne_true) (Eq.trans (Eq.symm ho) hn))).resolve_left
        (Ne.symm Bool.false_ne_true)
    · intro h v _ x hx c _
      exact ⟨v, v, ⟨hx.1.2, rfl, Eq.symm hx.1.2, rfl⟩, Or.inr (Or.inr h)⟩

/-- All the earlier identification premises hold with both objects
retained. Presence is already given in the table. -/
theorem application : NecessaryActualRootAt model false := by
  obtain ⟨_, _, shared, simple, inside, complete, _, record⟩ := compare True
  have roots := tests.1
  refine InnerIndividuation.necessary model false frame happens subject id (about True)
    real realizes id id profile ⟨false, roots false⟩ (fun _ _ h => h) (fun _ _ _ _ => rfl)
    (fun x hx v _ => ⟨x, ?_, fun _ => Iff.rfl⟩) ?_ (record.mpr trivial)
    shared simple inside complete
  · have eq : x = false := hx.1.2
    exact eq.symm ▸ roots v
  · rintro x v y ⟨_, hx, _, hy, _⟩
    exact Eq.trans (show x = false from hx.1.2) (Eq.symm hy.1.2)

end Repeat
end TruthCore.Results.Causality.StableExercise
