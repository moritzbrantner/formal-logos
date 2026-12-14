module

public import TruthCore.Explanation.RecipientReturn
public import TruthCore.Results.Explanation.RootAlternation.Coverage.Naming.Applications

@[expose] public section
namespace TruthCore.Results.Explanation.RecipientReturn

open TruthCore.Explanation.RecipientReturn
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.PSRStrength
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.DirectRootSupply (EsseCauseHasPath)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Logic (ExcludedMiddle)

theorem necessary {W B V T R F : Type} (m : Profile W B) (w : W) (g : GradesFrame V B T R)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop)
    (root : ActualRootExistsAt m w)
    (coh : Coherent (arenaOn m holds exist explains))
    (sound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (nec : ContingentExistenceNecessitatedAt (arenaOn m holds exist explains) w)
    (exercise : ContingentExistenceReasonsAreExercisesAt (arenaOn m holds exist explains)
      g.CausesIn g.esse w)
    (path : EsseCauseHasPath m w g) (em : ExcludedMiddle)
    (genus : MaximumInBeingCausesAllBeingsReading g.InAct g.MoreIn g.CausesIn g.esse)
    (existing : ExistingInActAt m.ontic g.InAct g.esse w)
    (grade : GradesToMaximumAtBeing g.InAct g.MoreIn g.esse)
    (rule : NoReverseReason m w g holds exist explains) :
    NecessaryActualRootAt m w := by
  obtain ⟨x, hr⟩ := root
  refine ⟨x, hr, ?_⟩
  intro v hv
  by_contra absent
  obtain ⟨y, diff, ne, hy, cause, edge, carry⟩ :=
    RootAlternation.Coverage.Naming.Application.recipientReason m w g holds exist explains
      coh sound nec exercise path em genus existing grade x hr (fun all => absent (all v hv))
  exact rule ⟨x, y, hr.1, (coh w y).mp hy.1, diff, ne, cause, edge, carry, v, hv, absent,
    fun here => absent ((coh v x).mp (carry v hv ((coh v y).mpr here)))⟩

namespace Test
open RootAlternation.Coverage.Naming.Application
open TruthCore.Causality.RetainedGround.Model (Role)
open TruthCore.Causality.RetainedGround.Model.Role
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Explanation.RootAlternation (NoReturn)
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)

/-- Keep the direct reason from the recipient to the source even when
the source persists. The return is then allowed by the pair restriction. -/
abbrev fixed (b : Bool) := arenaOn (profile b) (holds b) some (explains true)

theorem comparison (b : Bool) :
    Coherent (fixed b) ∧ FactiveWellFoundedAt (fixed b) none ∧
    ContingentExistenceNecessitatedAt (fixed b) none ∧
    ContingentExistenceReasonsAreExercisesAt (fixed b) G.CausesIn G.esse none ∧
    SomeContingentExistenceAt (fixed b) none ∧
    ¬ NecessarySupportHasReasonPath (profile b) none some (explains true) ∧
    ¬ NoReturn (profile b) none some (explains true) ∧
    (NoReverseReason (profile b) none G (holds b) some (explains true) ↔ b = false) ∧
    (NecessaryActualRootAt (profile b) none ↔ b = false) := by
  obtain ⟨_, ⟨fact, wf⟩, _, exercise, _⟩ := producers true
  obtain ⟨coh, _, nec, _, _, start⟩ := producers b
  have root : ActualRoot (profile b) none source := by
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    rintro y ⟨_, _, _, _, h⟩
    cases y <;> cases h
  have edge : ActualConcreteGround (profile b) none source (middle false) :=
    ⟨trivial, trivial, trivial, Or.inl rfl, trivial⟩
  have sound : FactiveWellFoundedAt (fixed b) none := by
    refine ⟨?_, wf⟩
    intro w r f h
    obtain rfl := h.1
    exact fact none r f h
  have strong : ContingentExistenceNecessitatedAt (fixed b) none := by
    intro x h
    obtain ⟨r, ⟨hw, e | e | ⟨a, z, _⟩⟩, carry⟩ := nec x h
    · exact ⟨r, ⟨hw, Or.inl e⟩, carry⟩
    · exact ⟨r, ⟨hw, Or.inr (Or.inl e)⟩, carry⟩
    · exact ⟨r, ⟨hw, Or.inr (Or.inr ⟨a, z, rfl⟩)⟩, carry⟩
  have ex : ContingentExistenceReasonsAreExercisesAt (fixed b) G.CausesIn G.esse none := by
    intro r x _ non h
    cases r with
    | some y => exact absurd ⟨y, rfl⟩ non
    | none => exact exercise none x ⟨trivial, some false, trivial, fun p => p⟩ non h
  have modal := (contrast b).2
  refine ⟨coh, sound, strong, ex, start, ?_, ?_, ⟨?_, ?_⟩, modal⟩
  · intro h
    obtain ⟨_, _, p⟩ := h (middle false) ⟨trivial, Or.inl rfl⟩
      (by rintro (_ | v) _; exact Or.inl rfl; exact trivial) ⟨source, edge⟩
    obtain ⟨_, _, _, ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, eq, _⟩⟩ := Relation.TransGen.tail'_iff.mp p <;> cases eq
  · intro no
    apply no ⟨source, root⟩
    exact .single ⟨recipient, ⟨trivial, trivial⟩,
      .tail (.single edge) ⟨trivial, Or.inl rfl, Or.inl rfl, trivial, trivial⟩,
      .single ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩⟩
  · intro rule
    obtain ⟨em, _, _, ⟨⟨existing, path, grade, _⟩, genus, _⟩, _⟩ :=
      TruthCore.Results.Causality.DirectRootSupply.tests
    exact modal.mp (necessary _ _ G _ _ (explains true) ⟨source, root⟩ coh sound strong ex path em
      genus existing grade rule)
  · rintro off ⟨x, y, _, _, _, _, _, ⟨_, ⟨_, eq⟩ | ⟨eq, _⟩ | ⟨_, eq, _⟩⟩, _, v, _, absent, _⟩
    · cases eq
    · cases eq
    · cases eq
      cases v
      · exact absent trivial
      · exact absent off

end Test

end TruthCore.Results.Explanation.RecipientReturn
