module

public import TruthCore.Results.Causality.InnerIndividuation.Solution
import TruthCore.Results.Causality.PowerIndividuation.Solution
import TruthCore.Results.Causality.PureActRoot.Solution

/-! Worked applications of the operation test. Analyst formulations. -/
@[expose] public section
namespace TruthCore.Results.Causality.InnerIndividuation

open TruthCore.Causality.InnerIndividuation
open TruthCore.Causality.InnerIndividuation.Control
open TruthCore.Causality.IntentionalUnity (OperationAt OperationProfileComplete)
open TruthCore.Causality.RetainedGround.Model (swap)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.RootMultiplication (HasLimitingPrinciple)
open TruthCore.Causality.RootPurity.Control (none1 none2)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.PureActRoot.Control (oneRoot)

/-- Strip all bearer, token and exercise names. The observer retains
only a collection of sets of objects. Repetitions disappear as well. -/
def readPairs (groups : Set (Set Bool)) : Nature :=
  fun cd => ∃ group ∈ groups, cd.1 ∈ group ∧ cd.2 ∈ group

theorem recover (v : Bool) :
    readPairs {group | ∃ o, occurs v o ∧ group = concerns o} = nature v := by
  have hx := (PowerIndividuation.tests.2.1 v).1
  have entries := tests.2.2.2.2.2.2.1 v (Or.inr trivial) v hx
  funext cd
  apply propext
  change _ ↔ full (nature v) (.inr (cd.1, cd.2))
  rw [entries cd.1 cd.2]
  constructor
  · rintro ⟨_, ⟨o, ho, rfl⟩, h⟩
    exact ⟨o.2, o, ⟨rfl, ho, ho.1.symm, rfl⟩, h⟩
  · rintro ⟨_, o, ⟨_, ho, _, _⟩, h⟩
    exact ⟨concerns o, ⟨o, ho, rfl⟩, h⟩

/-- For any reassignment of exercise indices the pair test stays fixed.
Changing indices cannot simultaneously restore shared exercise and keep
the proposed criterion of operation identity. -/
theorem reindex {E : Type} (ix : Token → E) :
    RecordsPairs swap false frame occurs Prod.fst ix concerns nature full ∧
    ¬ (SharedExercise swap false frame occurs Prod.fst ix concerns ∧
       OperationProfileComplete Prod.fst ix realize) := by
  obtain ⟨_, start, indiv, adapter, same, sep, pairs, simple, _, _, _, _, _, absent, _⟩ := tests
  have pair : RecordsPairs swap false frame occurs Prod.fst ix concerns nature full := by
    intro v hv x hx c d
    rw [pairs v hv x hx c d]
    constructor
    · rintro ⟨_, o, ⟨a, b, r, _⟩, h⟩
      exact ⟨ix o, o, ⟨a, b, r, rfl⟩, h⟩
    · rintro ⟨_, o, ⟨a, b, r, _⟩, h⟩
      exact ⟨o.2, o, ⟨a, b, r, rfl⟩, h⟩
  exact ⟨pair, fun h => absent (necessary swap false frame occurs Prod.fst ix concerns
    real realize nature nature full start indiv adapter same sep pair h.1 simple
    (fun _ _ _ _ _ _ _ => trivial) h.2)⟩

theorem erase :
    SharedExercise swap false frame occurs Prod.fst (fun _ => ()) concerns ∧
    ¬ OperationProfileComplete Prod.fst (fun _ => ()) realize := by
  constructor
  · intro v _ x _ attends c d hc hd
    obtain ⟨⟨⟩, a⟩ := hc
    obtain ⟨⟨⟩, b⟩ := hd
    exact ⟨(), a, b⟩
  · intro h
    have eq : (true, some false) = (true, some true) := h rfl
    cases eq

/-- A nonempty positive example. The root is already known in this table.
Apply the earlier maximality proof to outward items and the single objects
only. A single token concerns both objects. -/
theorem together : NecessaryActualRootAt oneRoot () := by
  let f := TruthCore.Causality.IntentionalUnity.Control.frame
  let occ := fun (_ _ : Unit) => True
  let owner := fun _ : Unit => true
  let allObjects := fun (_ : Unit) (_ : Bool) => True
  let allItems := fun (_ : Bool) (_ : Item) => True
  have each (x : Bool) (k : Bool ⊕ Bool) : singles allItems x k := by
    cases k <;> trivial
  have free (x : Bool) : ¬ HasLimitingPrinciple none1 none2 id id x := by
    rintro (h | h | ⟨_, _, h⟩)
    · exact h
    · exact h rfl
    · exact h
  have matchOne := PowerIndividuation.matching oneRoot () none1 none2 id id
    (fun _ => True) (singles allItems) (fun _ => True) Classical.em
    (fun x _ => free x) (fun _ _ => ⟨true, PureActRoot.oneRootTrue, free true⟩)
    (fun _ _ x _ _ => ⟨trivial, fun _ _ _ k _ => each x k⟩)
    (fun _ _ _ _ => trivial)
    (fun x k _ _ _ no => (no ⟨_, trivial, fun _ h => h, each x k⟩).elim)
  refine necessary oneRoot () f occ owner id allObjects real id id id allItems
    ⟨true, PureActRoot.oneRootTrue⟩ (fun _ _ h => h) (fun _ _ _ _ => rfl)
    matchOne ?_ ?_ ?_ (fun _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ => rfl)
  · rintro x v y ⟨_, hx, _, hy, _⟩
    exact (PureActRoot.oneRootOnly x hx).trans (PureActRoot.oneRootOnly y hy).symm
  · intro v _ x hx _ _
    exact ⟨fun _ => ⟨(), (), ⟨hx.1.2, trivial, (PureActRoot.oneRootOnly x hx).symm, rfl⟩,
      trivial, trivial⟩, fun _ => trivial⟩
  · intro v _ x _ attends c d hc hd
    exact ⟨(), hc.choose_spec, hd.choose_spec⟩

end TruthCore.Results.Causality.InnerIndividuation
