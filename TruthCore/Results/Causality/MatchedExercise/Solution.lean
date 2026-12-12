module

public import TruthCore.Causality.MatchedExercise
public import TruthCore.Results.Causality.ProductiveDeletion.Solution
public import TruthCore.Results.Causality.ExerciseContribution.Solution
public import TruthCore.Results.Explanation.InquiryPresence.Solution
public import TruthCore.Results.Logic.InvestigatorAssent.Solution

@[expose] public section
namespace TruthCore.Results.Causality.MatchedExercise
open TruthCore.Causality.MatchedExercise

open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Causality.ExerciseContribution (Step ThroughAt)
open TruthCore.Causality.ProductiveDeletion (withoutInputs CoveredLosses)

/-- Transport supply to a scenario, with the selected input itself
exempted. The cut preserves its original status as a possible seed. -/
theorem criterion : Criterion := by
  intro B E G S R m I u t v s tag matchTest last
  obtain ⟨coh, allowed, ne, _, _, absent, original, seeds, groups⟩ := matchTest
  have loss : ¬ Supply (withoutInputs m.exercisedGroups {u}) I t := by
    have stays {e} (d : Supply (withoutInputs m.exercisedGroups {u}) I e) :
        e ≠ u → m.occurs s e := by
      induction d with
      | intrinsic e hi => exact seeds e hi
      | joint g admitted _ ih =>
        intro _
        obtain ⟨sufficient, enabled⟩ := groups g admitted.1.2
        apply sufficient s allowed
        rintro e (h | h)
        · exact ih e h (admitted.2 e h)
        · exact enabled e h
    exact fun d => absent (stays d (Ne.symm ne))
  let one (a : B) (e : E) := a = m.bearer u ∧ e = t
  have cuts : CoveredLosses m one I (fun _ _ => {u}) := by
    refine ⟨coh, ?_⟩
    rintro a e ⟨rfl, rfl⟩
    exact ⟨fun z hz => congrArg m.bearer (show z = u from hz), original, loss⟩
  have through : ThroughAt m t v (m.bearer u) (m.bearer t) (m.bearer v) :=
    ⟨rfl, rfl, ProductiveDeletion.ancestryFromLosses m one I _ cuts _ _ ⟨rfl, rfl⟩, last⟩
  exact ⟨loss, through,
    (ExerciseContribution.jointCredit B E G S R m tag t v _ _ _ through).2.2⟩

open Test Test.Event Test.Row
open TruthCore.Causality.RetainedGround.Model (Role)
open TruthCore.Causality.RetainedGround.Model.Role
open TruthCore.Causality.DirectRootSupply.Control (frame)
open TruthCore.Explanation.InquiryPresence (AssentRequired Permitted)

private theorem occurred (r : Row) (e : Event) : (trial r).occurs (trial r).actual e := by
  cases e <;> simp [trial, response]

private theorem coherent (r : Row) : (trial r).coherent :=
  ⟨trivial, fun _ _ => ⟨trivial, fun e _ => occurred r e, occurred r _⟩⟩

private theorem sufficient (r : Row) (g : Bool) : (trial r).jointlySufficient g := by
  intro s _ all
  cases g with
  | true => trivial
  | false =>
    refine ⟨all gate (.inr (.inr (.inl rfl))), ?_⟩
    cases r with
    | latch => exact .inl rfl
    | relay => exact .inr (all drive (.inl (.inr ⟨rfl, rfl⟩)))
    | doubleLatch => exact .inr (all drive (.inr (.inr (.inr ⟨rfl, rfl⟩))))

private theorem supplied (r : Row) : Supply (trial r).exercisedGroups seed stroke := by
  apply Supply.joint (h := (trial r).exercisedGroups) false ⟨trivial, trivial⟩
  rintro e (rfl | ⟨_, rfl⟩) <;> apply Supply.intrinsic <;> unfold seed <;> decide

private theorem outgoing (r : Row) (u : Event) (h : u = stroke ∨ u = reserve) :
    Step (trial r) u result :=
  ⟨occurred r _, occurred r _, true, ⟨trivial, trivial⟩, rfl, h⟩

private theorem matched (r : Row) :
    Matched (trial r) seed drive stroke (false, true) ↔ r = relay := by
  constructor
  · rintro ⟨_, _, _, _, _, lost, _, _, retained⟩
    cases r with
    | relay => rfl
    | latch => exact (lost ⟨rfl, .inl rfl⟩).elim
    | doubleLatch =>
      cases (retained false trivial).2 drive (.inr (.inr ⟨rfl, rfl⟩))
  · rintro rfl
    refine ⟨coherent _, trivial, by decide, occurred _ _, by simp [trial, response],
      by simp [trial, response], supplied _, ?_, ?_⟩
    · intro e he hne
      cases e <;> simp_all [trial, response, seed]
    · intro g _
      refine ⟨sufficient _ _, ?_⟩
      cases g
      · rintro e (rfl | rfl | ⟨bad, _⟩)
        · trivial
        · rfl
        · cases bad
      · intro _ h
        cases h

/-- No one-step input belongs to the source or the recipient at the
result. A source input anywhere can enter only at the relay stroke. -/
private theorem classify {r : Row} {u v : Event} (step : Step (trial r) u v) :
    owner u ≠ recipient ∧ (owner u = source → r = relay ∧ v = stroke) := by
  obtain ⟨_, _, g, _, rfl, h⟩ := step
  cases g with
  | true =>
    rcases h with rfl | rfl <;> exact ⟨by decide, fun h => by cases h⟩
  | false =>
    rcases h with rfl | ⟨rfl, rfl⟩
    · exact ⟨by decide, fun h => by cases h⟩
    · exact ⟨by decide, fun _ => ⟨rfl, rfl⟩⟩

private theorem through (r : Row) :
    ThroughAt (trial r) stroke result source (middle false) recipient ↔ r = relay := by
  constructor
  · rintro ⟨_, _, ⟨u, h, p⟩, _⟩
    obtain ⟨_, step, _⟩ := Relation.TransGen.head'_iff.mp p
    exact ((classify step).2 h).1
  · rintro rfl
    exact (criterion _ _ _ _ Unit (trial relay) seed drive stroke result (false, true)
      (fun _ => ()) ((matched _).mpr rfl) (outgoing _ _ (.inl rfl))).2.1

private theorem assignments (r : Row) (via b : Bool) :
    Fits r via (frame b false) false ↔ (b = true ↔ via = true ∧ r = relay) := by
  have sourceIff : (frame b false).CausesIn source recipient false ↔ b = true :=
    ⟨fun h => h.1.elim (fun h => h.elim) (fun h => h.1),
      fun h => ⟨.inr ⟨h, rfl, rfl⟩, .inl rfl⟩⟩
  have inputs : (∃ u, owner u = source ∧
      if via then Relation.TransGen (Step (trial r)) u result
      else Step (trial r) u result) ↔ via = true ∧ r = relay := by
    constructor
    · rintro ⟨u, hu, reach⟩
      cases via with
      | false => cases ((classify reach).2 hu).2
      | true =>
        obtain ⟨_, step, _⟩ := Relation.TransGen.head'_iff.mp reach
        exact ⟨rfl, ((classify step).2 hu).1⟩
    · rintro ⟨rfl, rfl⟩
      obtain ⟨_, _, ⟨u, hu, p⟩, out⟩ := (through relay).mpr rfl
      exact ⟨u, hu, p.tail out⟩
  constructor
  · intro fit
    exact sourceIff.symm.trans ((fit source).trans inputs)
  · intro h a
    cases a with
    | source => exact sourceIff.trans (h.trans inputs.symm)
    | middle side =>
      refine ⟨fun _ => ?_, fun _ => ⟨.inl trivial, .inl rfl⟩⟩
      have useStep (u) (hu : owner u = middle side) (p : Step (trial r) u result) :
          ∃ e, owner e = middle side ∧
            if via then Relation.TransGen (Step (trial r)) e result else Step (trial r) e result :=
        ⟨u, hu, by cases via; exact p; exact .single p⟩
      cases side
      · exact useStep stroke rfl (outgoing _ _ (.inl rfl))
      · exact useStep reserve rfl (outgoing _ _ (.inr rfl))
    | recipient =>
      constructor
      · rintro ⟨bad | ⟨_, bad, _⟩, _⟩ <;> cases bad
      · rintro ⟨_, hu, p⟩
        exfalso
        cases via with
        | false => exact (classify p).1 hu
        | true =>
          obtain ⟨_, step, _⟩ := Relation.TransGen.head'_iff.mp p
          exact (classify step).1 hu

private theorem immediate (r : Row) : live r false = {false} := by
  ext b
  change Fits r false (frame b false) false ↔ b = false
  rw [assignments]
  cases b <;> simp

private theorem extended (r : Row) : live r true = {decide (r = relay)} := by
  ext b
  change Fits r true (frame b false) false ↔ b = decide (r = relay)
  rw [assignments]
  cases b <;> cases r <;> simp

theorem controls : Test.Controls := by
  obtain ⟨single, events, _⟩ := TruthCore.Results.Logic.InvestigatorAssent.tests
  have eq (b : Bool) : law b ↔ b = true := by
    change b ∈ TruthCore.Logic.InvestigatorAssent.Control.events 3 ↔ b = true
    simp [events, single]
  have yes := (eq true).mpr rfl
  have no : ¬ law false := fun h => Bool.noConfusion ((eq false).mp h)
  obtain ⟨required, openBoth, _⟩ := TruthCore.Results.Explanation.InquiryPresence.inquiry
  have deny : AssentRequired {false} (fun b => ¬ law b) :=
    (required _ _ _ (Set.singleton_nonempty _)).mpr (by simpa using no)
  have both : ∀ a, Permitted ({true} ∪ {false}) law a :=
    openBoth _ _ _ ⟨true, .inl rfl, yes⟩ ⟨false, .inr rfl, no⟩
  have atWork : Fits relay true work true := by
    intro a
    have atEsse := (assignments relay true true).mpr (by simp) a
    exact Iff.trans ⟨fun h => ⟨h.1, .inl rfl⟩, fun h => ⟨h.1, .inr (.inr rfl)⟩⟩ atEsse
  refine ⟨?_, ?_, fun _ => trivial, atWork, no,
    fun _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    exact ⟨coherent r, sufficient r, supplied r, outgoing r _ (.inl rfl),
      fun h => Bool.noConfusion h.1, fun _ => ⟨trivial, trivial, trivial⟩,
      by simp [trial, response], matched r, through r, immediate r, extended r⟩
  · intro s e
    cases e <;> simp [trial, response]
  · rw [extended]
    exact (required _ _ _ (Set.singleton_nonempty _)).mpr (by simpa using yes)
  · intro r
    rw [immediate]
    exact deny
  · rw [extended]
    exact deny
  · rw [extended, immediate]
    exact both
  · rw [extended, extended]
    exact both

end TruthCore.Results.Causality.MatchedExercise
