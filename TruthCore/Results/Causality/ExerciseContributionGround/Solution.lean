module

public import TruthCore.Causality.ExerciseContributionGround
public import TruthCore.Results.Causality.ProductiveDeletion.Solution
public import TruthCore.Results.Causality.ExerciseBorrowing.Solution

@[expose] public section

namespace TruthCore.Results.Causality.ExerciseContributionGround

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.BorrowedFullGround
open TruthCore.Causality.ExerciseBorrowing
open TruthCore.Causality.ExerciseContributionGround
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Causality.ProductiveDeletion (withoutInputs SuppliedStep)
open TruthCore.Explanation.ExistenceIngredient (Fact positive essential other)
open TruthCore.Explanation.ExplanatoryClosure (allMembers FullSupply)
open TruthCore.Modern.Fine.PureLogicOfGround
open TruthCore.Modern.Fine.PureLogicOfGround.Sequent

theorem borrowsOfContributorLoss {W B E O G : Type} (m : Profile W B) (w : W)
    (S : W → Set (Sequent (Fact B O))) (source : W → B → Fact B O)
    (h : W → Groups (Fact B O) G) (I : W → Fact B O → Prop)
    (Occurs : E → Prop) (bearer : E → B) (world : E → W) (label : E → O)
    (hSource : SelectedSourceExercise m w source Occurs bearer world label)
    (hLoss : ExerciseContributorLoss m h I Occurs bearer world label)
    (hExport : ContributionToGround h I S) :
    SelfEdgeSourceBorrows m w S source := by
  intro a v hc hn hv he
  obtain ⟨e, ho, hb, hw, hs⟩ := hSource a v hc hn hv he
  have hex : m.ontic.ExistsAt (world e) (bearer e) := by simpa only [hw, hb] using hv
  obtain ⟨original, lost⟩ := hLoss e ho hex
  obtain ⟨u, hu, path⟩ := ProductiveDeletion.pathOfLoss original lost
  rw [Set.mem_singleton_iff.mp hu, hb, hw] at path
  rw [hs]
  clear hs
  generalize (other (label e) : Fact B O) = t at path ⊢
  induction path with
  | single step => exact hExport v _ _ step
  | tail _ step ih => exact Derivable.transWeakWeak ih (hExport v _ _ step)

open TruthCore.Causality.ExerciseBorrowing.Control
open TruthCore.Results.Modern.Fine.InfiniteDescent (HoldsAtRank holdsAtRank_of_derivable)
open Test

private theorem fixedMembers (c g : Bool) (x : Fact Unit Unit) :
    x ∈ (records c ()).members g ↔ x = essential () ∨ g = true ∧ x = positive () := by
  cases c <;> simp [Groups.members, records]

/-- Supply of the exercise and its loss hold on any of the three readings
with the same contributor lists. -/
private theorem twoRecords (h : Groups (Fact Unit Unit) Bool)
    (admit : ∀ g, h.admitted g)
    (effect : ∀ g, h.effect g = if g then other () else positive ())
    (inputs : ∀ g x, x ∈ h.contributors g ↔ x = essential () ∨ g = true ∧ x = positive ()) :
    Supply h (stop ()) (other ()) ∧
    ¬ Supply (withoutInputs h {positive ()}) (stop ()) (other ()) := by
  have hp : Supply h (stop ()) (positive ()) := by
    rw [← show h.effect false = positive () from effect false]
    apply Supply.joint false (admit false)
    intro x hx
    rcases (inputs false x).mp hx with rfl | ⟨bad, _⟩
    · exact .intrinsic _ rfl
    · cases bad
  constructor
  · rw [← show h.effect true = other () from effect true]
    apply Supply.joint true (admit true)
    intro x hx
    rcases (inputs true x).mp hx with rfl | ⟨_, rfl⟩
    · exact .intrinsic _ rfl
    · exact hp
  · intro hs
    generalize he : (other () : Fact Unit Unit) = t at hs
    cases hs with
    | intrinsic x hi =>
      change _ = essential () at hi
      cases he.trans hi
    | joint g hg _ =>
      change other () = h.effect g at he
      rw [effect] at he
      cases g with
      | false => cases he
      | true => exact hg.2 _ ((inputs true _).mpr (.inr ⟨rfl, rfl⟩)) rfl

private theorem exportSteps (c : Bool) (S : Unit → Set (Sequent (Fact Unit Unit)))
    (base : Derivable (S ()) (weakPartial (essential ()) (positive ())))
    (act : Derivable (S ()) (weakPartial (essential ()) (other ())))
    (borrow : c = true → Derivable (S ()) (weakPartial (positive ()) (other ()))) :
    ContributionToGround (records c) stop S := by
  rintro ⟨⟩ x y ⟨g, _, rfl, hx, _⟩
  rcases hx with rfl | ⟨rfl, hc, rfl⟩
  · cases g
    · exact base
    · exact act
  · exact borrow hc

private def rank : Fact Unit Unit → Nat
  | .inl _ => 1
  | .inr _ => 0

private theorem noReturn : ¬ Derivable (enablingPresentation ())
    (weakPartial (positive ()) (other ())) := by
  have sound : ∀ s ∈ enablingPresentation (), HoldsAtRank rank s := by
    rintro s (rfl | rfl)
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      decide
    · exact Nat.le_refl 0
  intro h
  exact (by decide : ¬ (1 : Nat) ≤ 0) (holdsAtRank_of_derivable rank sound h)

theorem roleControls : Test.Controls := by
  have matchAct := ExerciseBorrowing.controls.2.2.1
  have loss : ExerciseContributorLoss profile (records true) stop occurs id id id := by
    rintro ⟨⟩ _ _
    apply twoRecords (records true ()) (fun _ => trivial) (fun _ => rfl)
    intro g x
    simp [records]
  have contribution : ContributionToGround (records true) stop essentialPresentation := by
    have base := Derivable.subsumptionStrictPartial
      (Derivable.subsumptionStrictFullPartial ExerciseBorrowing.essentialSourceControl.2.2.2.2.1
        (show essential () ∈ ({essential ()} : Set (Fact Unit Unit)) from rfl))
    have step : Derivable (essentialPresentation ()) (weakPartial (positive ()) (other ())) :=
      Derivable.assumption (Or.inr rfl)
    exact exportSteps true _ base (.transWeakWeak base step) (fun _ => step)
  have strict : StrictlyGrounds (enablingPresentation ()) (other ()) (positive ()) :=
    Derivable.subsumptionStrictFullPartial
      (show Derivable (enablingPresentation ()) (strictFull {other ()} (positive ())) from
        Derivable.assumption (Or.inl rfl)) rfl
  refine ⟨ExerciseBorrowing.controls.1, matchAct, ?_, ?_, loss, ?_,
    ExerciseBorrowing.essentialSourceControl.2.2.1, contribution,
    borrowsOfContributorLoss profile () essentialPresentation source (records true) stop
      occurs id id id matchAct loss contribution, fun _ => ⟨_, noReturn⟩, ?_, ?_, ?_⟩
  · intro g
    exact Set.ext fun x => (fixedMembers true g x).trans (fixedMembers false g x).symm
  · intro c
    exact twoRecords (allMembers (records c ())) (fun _ => trivial) (fun _ => rfl)
      (fixedMembers c)
  · refine Supply.joint (h := withoutInputs (records false ()) {positive ()}) true
      ⟨trivial, ?_⟩ ?_
    · rintro x (rfl | ⟨_, bad, _⟩)
      · intro same
        cases Set.mem_singleton_iff.mp same
      · cases bad
    · rintro x (rfl | ⟨_, bad, _⟩)
      · exact .intrinsic _ rfl
      · cases bad
  · have step : Derivable (enablingPresentation ()) (weakPartial (essential ()) (other ())) :=
      Derivable.assumption (Or.inr rfl)
    exact exportSteps false _ (.subsumptionStrictPartial (.transWeakStrict step strict))
      step (fun bad => by cases bad)
  · rintro ⟨⟩ ⟨⟩ _ _ _ _
    exact strict
  · intro h
    exact noReturn (h () () trivial (fun _ _ => trivial) trivial trivial)

end TruthCore.Results.Causality.ExerciseContributionGround
