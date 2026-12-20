module

public import TruthCore.Explanation.RootAlternation
public import TruthCore.Results.Case.Catholicism.CausalFinitism.Solution
public import TruthCore.Results.Explanation.ContributionDescent.Solution
public import TruthCore.Results.Explanation.LocalDescent.Solution
public import TruthCore.Results.Explanation.ProducerRoot.Solution

@[expose] public section
namespace TruthCore.Results.Explanation.RootAlternation

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.CogitoNecessaryConcrete (GroundAncestor ActualConcreteGround)
open TruthCore.Causality.NecessaryRootFork
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.ConcreteRootAccess (UniversalRootAccess RootAccess)
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.LocalDescent (Earlier)
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.RootAlternation
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Logic.RootDescent
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)

theorem earlier {W B F : Type} (m : Profile W B) (holds : W → F → Prop)
    (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (coh : Coherent (arenaOn m holds exist explains))
    (sound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (ancestry : ContingentExistenceHasAncestor m holds exist explains w) :
    EarlierForRoots m holds exist explains w := by
  intro x hr hx
  let A := arenaOn m holds exist explains
  have acc : Acc (Earlier A w) x :=
    acc_of_map exist (fun _ _ h => h) (sound.2.transGen.apply (exist x))
  obtain ⟨y, cy, path⟩ := acc_exists_transGen
    (P := fun z => Contingent A w (exist z)) (Stop := m.concrete) ancestry acc hx
  have flat : Relation.TransGen (explains w) (exist y) (exist x) := by
    clear hr hx acc
    induction path with
    | single e => exact e
    | tail _ e ih => exact ih.trans e
  obtain ⟨_, first, _⟩ := Relation.TransGen.head'_iff.mp flat
  exact ⟨y, ⟨cy, (coh w y).mp (sound.1 w _ _ first).1⟩, flat⟩

theorem finite {W B F : Type} (m : Profile W B) (w : W)
    (exist : B → F) (explains : W → F → F → Prop)
    (one : UniqueActualRootAt m w) : FiniteHistory m w exist explains := by
  obtain ⟨s, _, unique⟩ := one
  have : Subsingleton (Roots m w) :=
    ⟨fun x y => Subtype.ext ((unique x.val x.property).trans (unique y.val y.property).symm)⟩
  exact fun _ => Set.toFinite _

private theorem origin {W B : Type} {m : Profile W B} {w : W}
    {y : B} (h : RootAccess m w y) : ∃ r : Roots m w, GroundAncestor m w r.val y := by
  induction h with
  | root hr => exact ⟨⟨_, hr⟩, .refl⟩
  | step _ _ edge ih =>
    obtain ⟨r, p⟩ := ih
    exact ⟨r, .tail p edge⟩

private theorem necessary {W B F : Type} {m : Profile W B} {holds : W → F → Prop}
    {exist : B → F} {explains : W → F → F → Prop} {w : W}
    (coh : Coherent (arenaOn m holds exist explains))
    (prior : EarlierForRoots m holds exist explains w)
    (access : UniversalRootAccess m w)
    (s : Roots m w) (source : (links m w exist explains).Source s) :
    NecessaryAt m.ontic w s.val := by
  intro v hv
  by_contra absent
  obtain ⟨y, hy, p⟩ := prior s.val s.property
    ⟨(coh w s.val).mpr s.property.1.2, v, hv, fun h => absent ((coh v s.val).mp h)⟩
  obtain ⟨r, path⟩ := origin (access y hy)
  exact source ⟨r, y, hy, path, p⟩

/-- Without finite ancestry, rejection of the conclusion under the other
structural assumptions forces a regress at every actual root. No population
is needed for this conditional, which is vacuous if there are no roots. -/
theorem regress {W B F : Type} {m : Profile W B} {holds : W → F → Prop}
    {exist : B → F} {explains : W → F → F → Prop} {w : W}
    (coh : Coherent (arenaOn m holds exist explains))
    (prior : EarlierForRoots m holds exist explains w)
    (access : UniversalRootAccess m w)
    (acyclic : NoReturn m w exist explains)
    (denial : ¬ NecessaryActualRootAt m w) :
    RegressAtEveryRoot m w exist explains := by
  intro x
  refine (TruthCore.Results.Causality.WorldSourceRegress.source_or_regress
    (links m w exist explains) acyclic x).resolve_left ?_
  rintro ⟨s, _, hs⟩
  exact denial ⟨s.val, s.property, necessary coh prior access s hs⟩

theorem actualRoot {W B F : Type} (m : Profile W B) (holds : W → F → Prop)
    (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (pop : InhabitedConcreteAt m.ontic m.concrete w)
    (coh : Coherent (arenaOn m holds exist explains))
    (prior : EarlierForRoots m holds exist explains w)
    (access : UniversalRootAccess m w)
    (acyclic : NoReturn m w exist explains)
    (history : FiniteHistory m w exist explains) :
    NecessaryActualRootAt m w := by
  obtain ⟨x, hx⟩ := pop
  obtain ⟨r, _⟩ := origin (access x hx)
  let G := links m w exist explains
  have acc : Acc G.edge r :=
    TruthCore.Results.Case.Catholicism.CausalFinitism.perSeNoRegressOfFiniteAncestry
      G.edge G.edge history acyclic (fun _ _ h => h) r
  obtain ⟨s, _, hs⟩ := TruthCore.Results.Causality.WorldSourceRegress.sourcePath_of_acc G r acc
  exact ⟨s.val, s.property, necessary coh prior access s hs⟩

open TruthCore.Causality.NecessarySupportCoverage.Control (Tri)

private theorem cycle :
    UniqueActualRootAt (TruthCore.Explanation.ProducerRoot.Example.model true) false ∧
    UniversalRootAccess (TruthCore.Explanation.ProducerRoot.Example.model true) false ∧
    ¬ NoReturn (TruthCore.Explanation.ProducerRoot.Example.model true) false some TruthCore.Explanation.ProducerRoot.Example.reasons ∧
    ¬ NecessaryActualRootAt (TruthCore.Explanation.ProducerRoot.Example.model true) false := by
  let m := TruthCore.Explanation.ProducerRoot.Example.model true
  have root : ActualRoot m false .t1 := by
    refine ⟨⟨trivial, rfl⟩, ?_⟩
    rintro _ ⟨_, _, _, _, h | ⟨_, h⟩⟩ <;> cases h
  have e0 : ActualConcreteGround m false .t1 .t0 :=
    ⟨trivial, rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
  have e2 : ActualConcreteGround m false .t1 .t2 :=
    ⟨trivial, rfl, rfl, rfl, Or.inl rfl⟩
  refine ⟨⟨.t1, root, ?_⟩, ?_, ?_, ProducerRoot.pathControls.2.2.2.2⟩
  · intro x hx
    cases x with
    | t0 => exact (hx.2 _ e0).elim
    | t1 => rfl
    | t2 => exact (hx.2 _ e2).elim
  · intro x hx
    cases x with
    | t0 => exact .step (.root root) hx e0
    | t1 => exact .root root
    | t2 => exact .step (.root root) hx e2
  · intro h
    apply h ⟨.t1, root⟩
    exact .single ⟨.t0, ⟨trivial, trivial⟩, .single e0,
      .tail (.single ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
        ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩

open Example Example.Individual
open TruthCore.Results.Explanation.AbstractValueFoundation.Control (wf_of_rank)

private theorem actual (c : Bool) (x : Individual) : ActualConcrete (model c) false x := by
  cases x
  · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, rfl⟩

private theorem base : ActualRoot (model true) false (stable 0) := by
  refine ⟨actual _ _, ?_⟩
  rintro (a | a) ⟨_, _, _, h⟩ <;> simp at h

private theorem attached (i : Nat) :
    ActualConcreteGround (model true) false (stable 0) (stable (i+1)) :=
  ⟨trivial, trivial, rfl, rfl, rfl, Nat.succ_ne_zero _⟩

private theorem producer (i : Nat) :
    ActualConcreteGround (model true) false (stable (i+1)) (changing i) :=
  ⟨trivial, trivial, rfl, rfl, rfl⟩

private theorem supplies (c : Bool) (i : Nat) :
    ActualConcreteGround (model c) false (changing (i+1)) (stable (i+1)) :=
  ⟨trivial, rfl, rfl, rfl, Or.inr (Nat.succ_ne_zero _)⟩

private theorem unique : UniqueActualRootAt (model true) false := by
  refine ⟨stable 0, base, ?_⟩
  rintro (j | i) h
  · cases j with
    | zero => rfl
    | succ k => exact (h.2 _ (attached k)).elim
  · exact (h.2 _ (producer i)).elim

private theorem bottom (i : Nat) : ActualRoot (model false) false (changing i) := by
  refine ⟨actual _ _, ?_⟩
  rintro (a | a) ⟨_, _, _, h⟩ <;> simp at h

private theorem edge (i : Nat) :
    ActualConcreteGround (model false) false (changing i) (stable i) :=
  ⟨trivial, rfl, rfl, rfl, Or.inl rfl⟩

private theorem coverage (c : Bool) : UniversalRootAccess (model c) false := by
  intro x hx
  cases c with
  | false =>
    cases x with
    | stable i => exact .step (.root (bottom i)) hx (edge i)
    | changing i => exact .root (bottom i)
  | true =>
    have up (i : Nat) : RootAccess (model true) false (stable (i+1)) :=
      .step (.root base) (actual _ _) (attached i)
    cases x with
    | stable i =>
      cases i with
      | zero => exact .root base
      | succ j => exact up j
    | changing i => exact .step (up i) hx (producer i)

private def level : Example.Fact → Nat
  | .inl (stable _) => 0
  | .inr _ => 1
  | .inl (changing _) => 2

private theorem reasonStep {v : Bool} {a b : Example.Fact} (p : reasons v a b) :
    v = false ∧ ∃ i, (a = .inl (stable (i+1)) ∧ b = .inr i) ∨
      (a = .inr i ∧ b = .inl (changing i)) := by
  refine ⟨p.1, ?_⟩
  obtain ⟨_, h⟩ := p
  rcases a with (x | x) | x <;> rcases b with (y | y) | y <;> simp at h
  · exact ⟨y, Or.inl ⟨by rw [h], rfl⟩⟩
  · exact ⟨y, Or.inr ⟨by rw [h], rfl⟩⟩

private theorem segment {a b : Example.Fact}
    (p : Relation.TransGen (reasons false) a b) :
    ∃ i, (a = .inl (stable (i+1)) ∨ a = .inr i) ∧
      (b = .inr i ∨ b = .inl (changing i)) := by
  induction p with
  | single e =>
    obtain ⟨_, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := reasonStep e
    · exact ⟨i, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl, Or.inr rfl⟩
  | tail _ e ih =>
    obtain ⟨i, left, rfl | rfl⟩ := ih <;>
      obtain ⟨_, j, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ := reasonStep e <;> cases h
    exact ⟨_, left, Or.inr rfl⟩

private theorem endpoints {x z : Individual}
    (p : Relation.TransGen (reasons false) (.inl x) (.inl z)) :
    ∃ i, x = stable (i+1) ∧ z = changing i := by
  obtain ⟨i, a | a, b | b⟩ := segment p <;> cases a <;> cases b
  exact ⟨i, rfl, rfl⟩

private def index : Individual → Nat
  | stable i | changing i => i

private theorem acyclic (c : Bool) : NoReturn (model c) false Sum.inl reasons := by
  let G := links (model c) false Sum.inl reasons
  have step (a b : Roots (model c) false) (e : G.edge a b) : index b.val < index a.val := by
    obtain ⟨y, _, path, p⟩ := e
    obtain ⟨i, rfl, hb⟩ := endpoints p
    cases c with
    | true => exact (b.property.2 _ (hb.symm ▸ producer i)).elim
    | false =>
      have same (z) (p : GroundAncestor (model false) false a.val z) : index a.val = index z := by
        induction p with
        | refl => rfl
        | @tail x y _ e ih =>
          obtain ⟨_, _, _, h⟩ := e
          cases x <;> cases y <;> simp at h
          exact ih.trans h
      rw [same _ path, hb]
      exact Nat.lt_succ_self _
  have growth (a b : Roots (model c) false) (p : Relation.TransGen G.edge a b) :
      index b.val < index a.val := by
    induction p with
    | single e => exact step _ _ e
    | tail _ e ih => exact Nat.lt_trans (step _ _ e) ih
  exact fun a h => Nat.lt_irrefl _ (growth a a h)

private theorem background (c : Bool) : Background c := by
  refine ⟨fun _ _ => Iff.rfl, ⟨?_, ?_⟩, ?_, ?_, fun _ _ _ => trivial,
    ⟨changing 0, rfl, true, trivial, by intro h; cases h⟩, coverage c, acyclic c, ?_⟩
  · intro v r f e
    obtain ⟨rfl, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := reasonStep e
    · exact ⟨trivial, rfl⟩
    · exact ⟨rfl, rfl⟩
  · apply wf_of_rank _ level
    intro a b e
    obtain ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := reasonStep e <;> simp [level]
  · rintro (i | i) ⟨_, v, _, hv⟩
    · exact (hv trivial).elim
    · exact ⟨.inr i, ⟨rfl, rfl⟩, fun _ _ h => h⟩
  · intro s x _ _ e
    obtain ⟨_, i, ⟨_, h⟩ | ⟨rfl, h⟩⟩ := reasonStep e <;> cases h
    exact ⟨stable (i+1), ⟨rfl, rfl⟩, i, rfl, rfl⟩
  · intro h
    obtain ⟨y, _, p⟩ := h (stable 1) (actual _ _) (fun _ _ => trivial) ⟨_, supplies c 0⟩
    obtain ⟨_, _, eq⟩ := endpoints p
    cases eq

private theorem noRoot : ¬ NecessaryActualRootAt (model false) false := by
  rintro ⟨i | i, r, h⟩
  · exact r.2 _ (edge i)
  · cases h true trivial

private theorem notWF : ¬ ActualGroundingWF (model true) false := by
  intro wf
  let G := fun a b : {x // ActualConcrete (model true) false x} =>
    (model true).grounds false a.val b.val
  let s (i : Nat) : {x // ActualConcrete (model true) false x} := ⟨stable (i+1), actual _ _⟩
  have move (i : Nat) : Relation.TransGen G (s (i+1)) (s i) :=
    .tail (.single (b := ⟨changing (i+1), actual _ _⟩) (producer (i+1)).2.2)
      (supplies true i).2.2
  exact acc_not_of_inherited (P := fun x => ∃ i, x = s i)
    (by rintro x ⟨i, rfl⟩; exact ⟨_, move i, i+1, rfl⟩)
    (WellFounded.transGen wf |>.apply (s 0)) ⟨0, rfl⟩

private def depth : Individual → Nat
  | changing _ => 0
  | stable _ => 1

private theorem founded : ActualGroundingWF (model false) false := by
  apply wf_of_rank _ (fun x => depth x.val)
  rintro ⟨x, _⟩ ⟨y, _⟩ ⟨_, h⟩
  cases x <;> cases y <;> simp [depth] at *

/-- The selected source of an existence explanation can supply a start
for the root argument without itself being the resulting root. -/
theorem fromProducers {W B F R : Type} (m : Profile W B) (holds : W → F → Prop)
    (exist : B → F) (explains : W → F → F → Prop) (causes : B → B → R → Prop) (esse : R)
    (w : W) (coh : Coherent (arenaOn m holds exist explains))
    (sound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (nec : ContingentExistenceNecessitatedAt (arenaOn m holds exist explains) w)
    (exercise : ContingentExistenceReasonsAreExercisesAt (arenaOn m holds exist explains)
      causes esse w)
    (concrete : TruthCore.Causality.Round2Grounding.EsseCausesAreConcrete m causes esse)
    (start : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (access : UniversalRootAccess m w)
    (acyclic : NoReturn m w exist explains)
    (history : FiniteHistory m w exist explains) :
    NecessaryActualRootAt m w := by
  have ancestry := ExistenceAncestry.ofProducers m holds exist explains causes esse w
    sound nec exercise concrete
  have localStep := LocalDescent.ofGlobal _ _ sound
  obtain ⟨_, x, _, _, hx, here, _, _⟩ := ContributionDescent.sourceOnPath m holds exist
    explains w coh (ContributionDescent.ofLocal _ _ _ localStep) ancestry start
  exact actualRoot m holds exist explains w ⟨x, hx, here⟩ coh
    (earlier _ _ _ _ _ coh sound ancestry) access acyclic history

theorem controls : TruthCore.Explanation.RootAlternation.Controls := by
  have route (c : Bool) (h : FiniteHistory (model c) false Sum.inl reasons) :
      NecessaryActualRootAt (model c) false := by
    obtain ⟨b, f, n, e, k, z, a, r, _⟩ := background c
    exact fromProducers _ _ _ _ _ _ _ b f n e k z a r h
  have fin := finite _ _ Sum.inl reasons unique
  refine ⟨cycle, background, ⟨founded, noRoot, ?_, fun h => noRoot (route false h)⟩,
    unique, fin, route true fin, notWF, fun i => (supplies true i).2.2, ?_⟩
  · obtain ⟨b, f, n, e, k, _, a, r, _⟩ := background false
    have ancestry := ExistenceAncestry.ofProducers _ _ _ _ _ _ _ f n e k
    exact regress b (earlier _ _ _ _ _ b f ancestry) a r noRoot
  · intro z x _ p h
    obtain ⟨i, rfl, _⟩ := endpoints p
    exact h.2 _ (supplies true i)

end TruthCore.Results.Explanation.RootAlternation
