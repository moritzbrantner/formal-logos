import TruthCore.Floor.Adapters
import TruthCore.Floor.Models

/-!
# The floor vocabulary: its theorems as registered results

Each theorem here restates a theorem of `TruthCore.Floor` and is proved by it,
so that the frozen Challenge beside this file fixes what is claimed.

- `controls`: the first answer to each question of the floor holds in one
  model. Its companions are the models of the rivals, the denial theorems that
  need no axiom, and the adapters to the older statements.
- `classicalDenials`: four rivals are exactly the denials of their statements,
  by classical logic in one direction. Its companions are the single theorems.
- `normativeDenialCoversTwo`: the denial that any reason is irreducibly
  normative covers exactly two positions, by classical logic in one direction.
- Five implications between a stronger and a weaker statement.
-/

namespace TruthCore.Results.Floor.VocabularyChecks

open TruthCore.Floor TruthCore.Floor.Models TruthCore.Floor.Adapters
open TruthCore.German.Kant.CosmologicalInference (Ontic)
open TruthCore.Causality.BruteFoundationBoundary (Profile)

theorem controls : TruthCore.Floor.Models.JointlySatisfiable := by
  sorry

theorem classicalDenials {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) : ClassicalDenials V := by
  sorry

theorem normativeDenialCoversTwo {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NormativeDenialCoversTwo V := by
  sorry

theorem contingent_existence_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (hE : ExistenceFactsTrue V) (w : World) (x : Thing) :
    Contingent V w (V.existence x) ↔ V.existsAt w x ∧ ∃ v, V.access w v ∧ ¬ V.existsAt v x := by
  sorry

theorem trueAt_of_existsAt {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (hE : ExistenceFactsTrue V) {w : World} {x : Thing} (h : V.existsAt w x) :
    ∃ p, V.trueAt w p := by
  sorry

theorem thereAreFavouringReasons_of_normative {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (h : ThereAreNormativeReasons V) : ThereAreFavouringReasons V := by
  sorry

theorem thereAreReasons_of_favouring {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (h : ThereAreFavouringReasons V) : ThereAreReasons V := by
  sorry

theorem noFavouringReasons_of_noReasons {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (h : NoReasons V) : NoFavouringReasons V := by
  sorry

theorem noNormativeReasons_of_noFavouringReasons {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (h : NoFavouringReasons V) : NoNormativeReasons V := by
  sorry

theorem noNormativeReasons_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NoNormativeReasons V ↔ NoFavouringReasons V ∨ ReducibleFavouring V := by
  sorry

theorem ancestryGap_of_brute {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (h : SomeBruteContingentExistence V) : AncestryGap V := by
  sorry

theorem nothingIsTrue_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NothingIsTrue V ↔ ¬ SomethingIsTrue V := by
  sorry

theorem dialetheism_iff_not_nonContradiction {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    Dialetheism V ↔ ¬ NonContradiction V := by
  sorry

theorem someGap_iff_not_bivalence {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    SomeGap V ↔ ¬ Bivalence V := by
  sorry

theorem nothingExists_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NothingExists V ↔ ¬ SomethingExists V := by
  sorry

theorem noContingentExistenceFact_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NoContingentExistenceFact V ↔ ¬ SomeContingentExistence V := by
  sorry

theorem noContingentExistence_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (hE : ExistenceFactsTrue V) :
    NoContingentExistence V ↔ ¬ SomeContingentExistence V := by
  sorry

theorem nothingChanges_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NothingChanges V ↔ ¬ SomethingChanges V := by
  sorry

theorem nothingIsMoved_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NothingIsMoved V ↔ ¬ SomethingIsMoved V := by
  sorry

theorem onlyNonConcreteExist_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    OnlyNonConcreteExist V ↔ SomethingExists V ∧ ¬ SomethingConcreteExists V := by
  sorry

theorem noReasons_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NoReasons V ↔ ¬ ThereAreReasons V := by
  sorry

theorem noFavouringReasons_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NoFavouringReasons V ↔ ¬ ThereAreFavouringReasons V := by
  sorry

theorem noNormativeReasons_iff_not {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NoNormativeReasons V ↔ ¬ ThereAreNormativeReasons V := by
  sorry

theorem someMeaningfulNegationNotMeaningful_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    SomeMeaningfulNegationNotMeaningful V ↔ ¬ MeaningClosedUnderNegation V := by
  sorry

theorem ancestryGap_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    AncestryGap V ↔ ¬ ContingentExistenceHasAncestor V := by
  sorry

theorem base_not_constant :
    (∃ x, base.concrete x) ∧ (∃ x, ¬ base.concrete x) ∧
      (∃ p, base.meaningful p) ∧ (∃ p, ¬ base.meaningful p) ∧
      (∃ x, base.changes x) ∧ (∃ x, ¬ base.changes x) := by
  sorry

theorem nothingIsTrue_has_model :
    ∃ V : Vocabulary Unit Unit Unit Unit,
      NothingIsTrue V ∧ SomethingExists V ∧ ¬ ExistenceFactsTrue V := by
  sorry

theorem dialetheism_has_nontrivial_model :
    ∃ V : Vocabulary Unit Unit Tri Unit, Dialetheism V ∧ Bivalence V ∧ ¬ Triviality V := by
  sorry

theorem gap_has_model :
    ∃ V : Vocabulary Unit Unit Tri Unit, SomeGap V ∧ NonContradiction V := by
  sorry

theorem bivalence_with_meaningless_content :
    ∃ V : Vocabulary Unit Unit Tri Unit,
      Bivalence V ∧ MeaningClosedUnderNegation V ∧ NonContradiction V ∧
        ∃ p, ¬ V.meaningful p ∧ ¬ IsTrue V p ∧ ¬ IsFalse V p := by
  sorry

theorem nothingExists_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, NothingExists V ∧ SomethingIsTrue V := by
  sorry

theorem noContingentExistence_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit,
      NoContingentExistenceFact V ∧ NoContingentExistence V ∧ SomethingExists V ∧
        ExistenceFactsTrue V := by
  sorry

theorem contingent_fact_without_contingent_thing :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit,
      SomeContingentExistence V ∧ NoContingentExistence V ∧ ¬ ExistenceFactsTrue V := by
  sorry

theorem nothingChanges_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, NothingChanges V ∧ SomethingExists V := by
  sorry

theorem nothingIsMoved_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, NothingIsMoved V ∧ SomethingChanges V := by
  sorry

theorem onlyNonConcreteExist_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit,
      OnlyNonConcreteExist V ∧ ∃ x, V.concrete x := by
  sorry

theorem noReasons_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, NoReasons V := by
  sorry

theorem noFavouringReasons_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, NoFavouringReasons V ∧ ThereAreReasons V := by
  sorry

theorem reducibleFavouring_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, ReducibleFavouring V := by
  sorry

theorem meaning_not_closed_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, SomeMeaningfulNegationNotMeaningful V := by
  sorry

theorem bruteContingentExistence_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit,
      SomeBruteContingentExistence V ∧ ∃ r f, V.explains V.actual r f := by
  sorry

theorem adapter_somethingChanges_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Observation.Change.SomethingChangesReading V.changes ↔ SomethingChanges V := by
  sorry

theorem adapter_nothingChanges_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Observation.ChangeRivalCoverage.NoChange V.changes ↔ NothingChanges V := by
  sorry

theorem adapter_somethingIsMoved_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Latin.Aquinas.SummaTheologiae.SomethingIsMovedReading V.movedIn ↔
      SomethingIsMoved V := by
  sorry

theorem adapter_somethingExists_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.AssertionRetorsion.SomeExistent (ExistsActually V) ↔ SomethingExists V := by
  sorry

theorem adapter_nothingExists_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.AssertionRetorsion.NothingExistsIn (ExistsActually V) ↔ NothingExists V := by
  sorry

theorem adapter_somethingIsTrue_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) {Agent : Type}
    (trueFor : Agent → Content → Prop) :
    TruthCore.Logic.Relativism.SomeAbsoluteTruth (truthSemantics V trueFor) ↔
      SomethingIsTrue V := by
  sorry

theorem adapter_nothingIsTrue_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) {Agent : Type}
    (trueFor : Agent → Content → Prop) :
    TruthCore.Logic.Relativism.GlobalNoAbsoluteTruth (truthSemantics V trueFor) ↔
      NothingIsTrue V := by
  sorry

theorem adapter_nonContradiction_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.TruthPilot.NegationRespected (IsTrue V) V.neg ↔ NonContradiction V := by
  sorry

theorem adapter_bivalence_of_negationExhaustive {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (h : TruthCore.Logic.TruthNontriviality.NegationExhaustive (IsTrue V) V.neg) :
    Bivalence V := by
  sorry

theorem adapter_thereAreReasons_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.EpistemicReasons.ThereAreEpistemicReasons V.reason ↔ ThereAreReasons V := by
  sorry

theorem adapter_noReasons_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.EpistemicReasons.EpistemicNihilism V.reason ↔ NoReasons V := by
  sorry

theorem adapter_thereAreFavouringReasons_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.EpistemicReasons.ThereAreEpistemicReasons (FavouringReason V) ↔
      ThereAreFavouringReasons V := by
  sorry

theorem adapter_noFavouringReasons_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.EpistemicReasons.EpistemicNihilism (FavouringReason V) ↔
      NoFavouringReasons V := by
  sorry

theorem adapter_somethingConcreteExists_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (causes : World → Thing → Thing → Prop) :
    TruthCore.Logic.CogitoConcrete.InhabitedConcreteAt (ontic V causes) V.concrete V.actual ↔
      SomethingConcreteExists V := by
  sorry

theorem adapter_onlyNonConcreteExist_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (causes : World → Thing → Thing → Prop) :
    TruthCore.Causality.SpineRivalsRootEsse.OnlyNonConcreteExistAt (ontic V causes) V.concrete
      V.actual ↔ OnlyNonConcreteExist V := by
  sorry

theorem adapter_coherent_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (causes grounds : World → Thing → Thing → Prop) :
    TruthCore.Explanation.PSRStrength.Coherent (arena V causes grounds) ↔
      ExistenceFactsTrue V := by
  sorry

theorem adapter_contingent_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (causes grounds : World → Thing → Thing → Prop) (w : World) (p : Content) :
    TruthCore.Explanation.PSRStrength.Contingent (arena V causes grounds) w p ↔
      Contingent V w p := by
  sorry

theorem adapter_someContingentExistence_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (causes grounds : World → Thing → Thing → Prop) :
    TruthCore.Explanation.AbstractValueFoundation.SomeContingentExistenceAt
        (arena V causes grounds) V.actual ↔ SomeContingentExistence V := by
  sorry

theorem adapter_contingentExistenceHasAncestor_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (causes grounds : World → Thing → Thing → Prop) :
    TruthCore.Explanation.ExistenceAncestry.ContingentExistenceHasAncestor
        (profile V causes grounds) V.trueAt V.existence V.explains V.actual ↔
      ContingentExistenceHasAncestor V := by
  sorry

end TruthCore.Results.Floor.VocabularyChecks
