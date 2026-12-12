module

public import TruthCore.Results.Explanation.RootAlternation.Coverage.Naming.Solution
public import TruthCore.Results.Explanation.RootAlternation.Solution

/-! # The same producer and grades roster with or without a return
Analyst application to the first path example of DirectRootSupply. The
middle individuals persist. The recipient drops out, and with a return
its existence also explains the existence of the source, which drops out
too. All actual grounds, causes, perfections and names stay fixed. -/

@[expose] public section
namespace TruthCore.Results.Explanation.RootAlternation.Coverage.Naming.Application

open TruthCore.Causality.RetainedGround.Model (Role table present link)
open TruthCore.Causality.RetainedGround.Model.Role
open TruthCore.Causality.DirectRootSupply (EsseCauseHasPath)
open TruthCore.Causality.DirectRootSupply.Control (frame part)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.Round2Grounding (EsseCausesAreConcrete)
open TruthCore.Causality.ActualAncestralSource (CommonActualGroundingAncestry)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Explanation.RootAlternation
open TruthCore.Results.Causality

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)

/-- On the joint route, a contingent root requires an immediate,
necessitating existence-fact reason. Its bearer need not be concrete. -/
theorem reasonAtRoot {W B V T R F : Type} (m : Profile W B) (w : W) (g : GradesFrame V B T R)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop)
    (coh : Coherent (arenaOn m holds exist explains))
    (sound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (nec : ContingentExistenceNecessitatedAt (arenaOn m holds exist explains) w)
    (exercise : ContingentExistenceReasonsAreExercisesAt (arenaOn m holds exist explains)
      g.CausesIn g.esse w)
    (path : EsseCauseHasPath m w g) (x : B) (hr : ActualRoot m w x)
    (away : ¬ NecessaryAt m.ontic w x) :
    ∃ y, exist y ≠ exist x ∧ y ≠ x ∧ Contingent (arenaOn m holds exist explains) w (exist y) ∧
      explains w (exist y) (exist x) ∧
      NecessitatesAt (arenaOn m holds exist explains) w (exist y) (exist x) := by
  let A := arenaOn m holds exist explains
  have hc : Contingent A w (exist x) := by
    refine ⟨(coh w x).mpr hr.1.2, ?_⟩
    by_contra absent
    apply away
    intro v hv
    exact (coh v x).mp (Classical.byContradiction fun h => absent ⟨v, hv, h⟩)
  obtain ⟨r, edge, carry⟩ := nec x hc
  have cr : Contingent A w r := failure_transport (Access A) w
    (fun v => holds v r) (fun v => holds v (exist x)) carry (sound.1 w _ _ edge).1 hc.2
  have distinct (y : B) (p : Relation.TransGen (explains w) (exist y) (exist x)) :
      exist y ≠ exist x := by
    intro eq
    rw [eq] at p
    exact sound.2.transGen.irrefl.irrefl _ p
  by_cases h : IsExistenceFact A r
  · obtain ⟨y, rfl⟩ := h
    have ne := distinct y (.single edge)
    exact ⟨y, ne, fun eq => ne (congrArg exist eq), cr, edge, carry⟩
  · obtain ⟨y, prev, cause⟩ := exercise r x cr h edge
    have ne := distinct y (.tail (.single prev) edge)
    have rootPath := (DirectRootSupply.rootIff m w x).mpr hr
    exact (rootPath.2 y (onPaths _ _ _ path y x (fun eq => ne (congrArg exist eq))
      hr.1 cause)).elim

open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Logic (ExcludedMiddle)

/-- With the grades premises the immediate reason must be the existence
of a recipient of esse from that very root. No naming premise enters. -/
theorem recipientReason {W B V T R F : Type} (m : Profile W B) (w : W) (g : GradesFrame V B T R)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop)
    (coh : Coherent (arenaOn m holds exist explains))
    (sound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (nec : ContingentExistenceNecessitatedAt (arenaOn m holds exist explains) w)
    (exercise : ContingentExistenceReasonsAreExercisesAt (arenaOn m holds exist explains)
      g.CausesIn g.esse w)
    (path : EsseCauseHasPath m w g) (em : ExcludedMiddle)
    (genus : MaximumInBeingCausesAllBeingsReading g.InAct g.MoreIn g.CausesIn g.esse)
    (existing : ExistingInActAt m.ontic g.InAct g.esse w)
    (grade : GradesToMaximumAtBeing g.InAct g.MoreIn g.esse)
    (x : B) (hr : ActualRoot m w x) (away : ¬ NecessaryAt m.ontic w x) :
    ∃ y, exist y ≠ exist x ∧ y ≠ x ∧ Contingent (arenaOn m holds exist explains) w (exist y) ∧
      g.CausesIn x y g.esse ∧ explains w (exist y) (exist x) ∧
      NecessitatesAt (arenaOn m holds exist explains) w (exist y) (exist x) := by
  obtain ⟨y, diff, ne, hy, edge, carry⟩ := reasonAtRoot m w g holds exist explains coh sound
    nec exercise path x hr away
  have maxX := (maximum m w g x hr em genus existing path grade).1
  exact ⟨y, diff, ne, hy, genus x maxX y ne (existing y ((coh w y).mp hy.1)), edge, carry⟩

abbrev G := frame true false
abbrev name := TruthCore.Causality.DirectRootSupply.Control.named

def existsAt (back : Bool) : Option Bool → Role → Prop
  | none => present none
  | some _ => fun x => match x with
    | middle _ => True
    | recipient => False
    | source => back = false

def profile (back : Bool) := table (existsAt back) link

def holds (back : Bool) (v : Option Bool) : Option Role → Prop
  | some x => existsAt back v x
  | none => existsAt back v recipient

def explains (back : Bool) (w : Option Bool) (a b : Option Role) : Prop :=
  w = none ∧ ((a = some (middle false) ∧ b = none) ∨
    (a = none ∧ b = some recipient) ∨
    (a = some recipient ∧ b = some source ∧ back = true))

abbrev scene (back : Bool) := arenaOn (profile back) (holds back) some (explains back)

def rank : Option Role → Nat
  | some (middle _) => 0
  | none => 1
  | some recipient => 2
  | some source => 3

theorem producers (b : Bool) :
    Coherent (scene b) ∧ FactiveWellFoundedAt (scene b) none ∧
    ContingentExistenceNecessitatedAt (scene b) none ∧
    ContingentExistenceReasonsAreExercisesAt (scene b) G.CausesIn G.esse none ∧
    EsseCausesAreConcrete (profile b) G.CausesIn G.esse ∧
    SomeContingentExistenceAt (scene b) none := by
  refine ⟨fun _ _ => Iff.rfl, ⟨?_, ?_⟩, ?_, ?_, fun _ _ _ => trivial,
    recipient, trivial, some false, trivial, fun h => h⟩
  · rintro w r f ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩⟩
    · exact ⟨Or.inl rfl, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  · apply TruthCore.Results.Explanation.AbstractValueFoundation.Control.wf_of_rank _ rank
    rintro r f ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩⟩ <;> decide
  · rintro x ⟨_, v, _, hv⟩
    cases x with
    | recipient => exact ⟨none, ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, fun _ _ h => h⟩
    | middle i =>
      cases v
      · exact absurd (Or.inl rfl) hv
      · exact absurd trivial hv
    | source =>
      have real : b = true := by
        cases b
        · cases v
          · exact absurd trivial hv
          · exact absurd rfl hv
        · rfl
      refine ⟨some recipient, ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, real⟩)⟩, ?_⟩
      rintro (_ | v) _ h
      · exact trivial
      · exact False.elim h
  · rintro r x _ hne ⟨_, ⟨rfl, _⟩ | ⟨rfl, hx⟩ | ⟨rfl, _⟩⟩
    · exact absurd ⟨middle false, rfl⟩ hne
    · cases hx
      exact ⟨middle false, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, Or.inl trivial, Or.inl rfl⟩
    · exact absurd ⟨recipient, rfl⟩ hne

private theorem root (b : Bool) : ActualRoot (profile b) none source := by
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  rintro y ⟨_, _, _, _, h⟩
  cases y <;> cases h

/-- Apply the naming argument to the specified root of each variant.
Neither direct correspondence at esse nor the support path premise holds. -/
theorem both (b : Bool) :
    CommonActualGroundingAncestry (profile b) none ∧
    name source ∧ EsseCauseHasPath (profile b) none G ∧
    ¬ EsseCauseIsActualConcreteGround (profile b) none G.CausesIn G.esse ∧
    ¬ NecessarySupportHasReasonPath (profile b) none some (explains b) := by
  obtain ⟨em, _, _, ⟨⟨ex, path, grade, act, transfer, noPart, full⟩, genus, prior, _, fail, _⟩, _⟩ :=
    DirectRootSupply.tests
  refine ⟨reach _ _ G ⟨source, root b⟩ em genus ex path grade,
    named (profile b) none G part name source (root b) em prior genus ex path grade act transfer
      noPart full, path, fail, ?_⟩
  intro h
  have edge : ActualConcreteGround (profile b) none source (middle false) :=
    ⟨trivial, trivial, trivial, Or.inl rfl, trivial⟩
  obtain ⟨_, _, p⟩ := h (middle false) ⟨trivial, Or.inl rfl⟩
    (by rintro (_ | v) _; exact Or.inl rfl; exact trivial) ⟨source, edge⟩
  obtain ⟨_, _, _, ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, eq, _⟩⟩ := Relation.TransGen.tail'_iff.mp p <;> cases eq

theorem contrast (b : Bool) :
    (NoReturn (profile b) none some (explains b) ↔ b = false) ∧
    (NecessaryActualRootAt (profile b) none ↔ b = false) := by
  have common := (both b).1
  have one := ActualAncestralSource.uniqueOfGroundingAncestry _ _ common
  obtain ⟨r, _, unique⟩ := one
  have id (x : Role) (hx : ActualRoot (profile b) none x) : x = source :=
    (unique x hx).trans (unique source (root b)).symm
  have modal : NecessaryActualRootAt (profile b) none → b = false := by
    rintro ⟨x, hr, hn⟩
    rw [id x hr] at hn
    exact hn (some false) trivial
  have via : NoReturn (profile b) none some (explains b) → NecessaryActualRootAt (profile b) none := by
    obtain ⟨c, f, n, e, k, z⟩ := producers b
    exact fun h => fromProducers _ _ _ _ _ _ _ c f n e k z
      (ActualAncestralSource.rootAccessOfGroundingAncestry _ _ common) h
      (finite _ _ _ _ (ActualAncestralSource.uniqueOfGroundingAncestry _ _ common))
  have no : b = false → NoReturn (profile b) none some (explains b) := by
    intro off x p
    obtain ⟨_, _, _, _, _, q⟩ := Relation.TransGen.tail'_iff.mp p
    rw [id x.val x.property] at q
    obtain ⟨_, _, _, ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, _, on⟩⟩ := Relation.TransGen.tail'_iff.mp q
    · cases eq
    · cases eq
    · cases off.symm.trans on
  exact ⟨⟨fun h => modal (via h), no⟩, modal, fun h => via (no h)⟩

end TruthCore.Results.Explanation.RootAlternation.Coverage.Naming.Application
