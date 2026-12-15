module

public import TruthCore.Floor.Adapters
public import TruthCore.Floor.Models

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

@[expose] public section

namespace TruthCore.Results.Floor.VocabularyChecks

open TruthCore.Floor TruthCore.Floor.Models TruthCore.Floor.Adapters
open TruthCore.German.Kant.CosmologicalInference (Ontic)
open TruthCore.Causality.BruteFoundationBoundary (Profile)

theorem controls : TruthCore.Floor.Models.JointlySatisfiable :=
  TruthCore.Floor.Models.paired_statements_jointly_satisfiable

theorem classicalDenials {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) : ClassicalDenials V :=
  TruthCore.Floor.classicalDenials V

theorem normativeDenialCoversTwo {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NormativeDenialCoversTwo V :=
  TruthCore.Floor.normativeDenialCoversTwo V

theorem contingent_existence_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (hE : ExistenceFactsTrue V) (w : World) (x : Thing) :
    Contingent V w (V.existence x) ↔ V.existsAt w x ∧ ∃ v, V.access w v ∧ ¬ V.existsAt v x :=
  TruthCore.Floor.contingent_existence_iff V hE w x

theorem trueAt_of_existsAt {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (hE : ExistenceFactsTrue V) {w : World} {x : Thing} (h : V.existsAt w x) :
    ∃ p, V.trueAt w p :=
  TruthCore.Floor.trueAt_of_existsAt V hE h

theorem thereAreFavouringReasons_of_normative {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (h : ThereAreNormativeReasons V) : ThereAreFavouringReasons V :=
  TruthCore.Floor.thereAreFavouringReasons_of_normative V h

theorem thereAreReasons_of_favouring {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (h : ThereAreFavouringReasons V) : ThereAreReasons V :=
  TruthCore.Floor.thereAreReasons_of_favouring V h

theorem noFavouringReasons_of_noReasons {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (h : NoReasons V) : NoFavouringReasons V :=
  TruthCore.Floor.noFavouringReasons_of_noReasons V h

theorem noNormativeReasons_of_noFavouringReasons {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (h : NoFavouringReasons V) : NoNormativeReasons V :=
  TruthCore.Floor.noNormativeReasons_of_noFavouringReasons V h

theorem noNormativeReasons_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NoNormativeReasons V ↔ NoFavouringReasons V ∨ ReducibleFavouring V :=
  TruthCore.Floor.noNormativeReasons_iff V

theorem ancestryGap_of_brute {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (h : SomeBruteContingentExistence V) : AncestryGap V :=
  TruthCore.Floor.ancestryGap_of_brute V h

theorem nothingIsTrue_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NothingIsTrue V ↔ ¬ SomethingIsTrue V :=
  TruthCore.Floor.nothingIsTrue_iff V

theorem dialetheism_iff_not_nonContradiction {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    Dialetheism V ↔ ¬ NonContradiction V :=
  TruthCore.Floor.dialetheism_iff_not_nonContradiction V

theorem someGap_iff_not_bivalence {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    SomeGap V ↔ ¬ Bivalence V :=
  TruthCore.Floor.someGap_iff_not_bivalence V

theorem nothingExists_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NothingExists V ↔ ¬ SomethingExists V :=
  TruthCore.Floor.nothingExists_iff V

theorem noContingentExistenceFact_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NoContingentExistenceFact V ↔ ¬ SomeContingentExistence V :=
  TruthCore.Floor.noContingentExistenceFact_iff V

theorem noContingentExistence_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (hE : ExistenceFactsTrue V) :
    NoContingentExistence V ↔ ¬ SomeContingentExistence V :=
  TruthCore.Floor.noContingentExistence_iff V hE

theorem nothingChanges_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NothingChanges V ↔ ¬ SomethingChanges V :=
  TruthCore.Floor.nothingChanges_iff V

theorem nothingIsMoved_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NothingIsMoved V ↔ ¬ SomethingIsMoved V :=
  TruthCore.Floor.nothingIsMoved_iff V

theorem onlyNonConcreteExist_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    OnlyNonConcreteExist V ↔ SomethingExists V ∧ ¬ SomethingConcreteExists V :=
  TruthCore.Floor.onlyNonConcreteExist_iff V

theorem noReasons_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NoReasons V ↔ ¬ ThereAreReasons V :=
  TruthCore.Floor.noReasons_iff V

theorem noFavouringReasons_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NoFavouringReasons V ↔ ¬ ThereAreFavouringReasons V :=
  TruthCore.Floor.noFavouringReasons_iff V

theorem noNormativeReasons_iff_not {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    NoNormativeReasons V ↔ ¬ ThereAreNormativeReasons V :=
  TruthCore.Floor.noNormativeReasons_iff_not V

theorem someMeaningfulNegationNotMeaningful_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    SomeMeaningfulNegationNotMeaningful V ↔ ¬ MeaningClosedUnderNegation V :=
  TruthCore.Floor.someMeaningfulNegationNotMeaningful_iff V

theorem ancestryGap_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    AncestryGap V ↔ ¬ ContingentExistenceHasAncestor V :=
  TruthCore.Floor.ancestryGap_iff V

theorem base_not_constant :
    (∃ x, base.concrete x) ∧ (∃ x, ¬ base.concrete x) ∧
      (∃ p, base.meaningful p) ∧ (∃ p, ¬ base.meaningful p) ∧
      (∃ x, base.changes x) ∧ (∃ x, ¬ base.changes x) :=
  TruthCore.Floor.Models.base_not_constant

theorem nothingIsTrue_has_model :
    ∃ V : Vocabulary Unit Unit Unit Unit,
      NothingIsTrue V ∧ SomethingExists V ∧ ¬ ExistenceFactsTrue V :=
  TruthCore.Floor.Models.nothingIsTrue_has_model

theorem dialetheism_has_nontrivial_model :
    ∃ V : Vocabulary Unit Unit Tri Unit, Dialetheism V ∧ Bivalence V ∧ ¬ Triviality V :=
  TruthCore.Floor.Models.dialetheism_has_nontrivial_model

theorem gap_has_model :
    ∃ V : Vocabulary Unit Unit Tri Unit, SomeGap V ∧ NonContradiction V :=
  TruthCore.Floor.Models.gap_has_model

theorem bivalence_with_meaningless_content :
    ∃ V : Vocabulary Unit Unit Tri Unit,
      Bivalence V ∧ MeaningClosedUnderNegation V ∧ NonContradiction V ∧
        ∃ p, ¬ V.meaningful p ∧ ¬ IsTrue V p ∧ ¬ IsFalse V p :=
  TruthCore.Floor.Models.bivalence_with_meaningless_content

theorem nothingExists_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, NothingExists V ∧ SomethingIsTrue V :=
  TruthCore.Floor.Models.nothingExists_has_model

theorem noContingentExistence_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit,
      NoContingentExistenceFact V ∧ NoContingentExistence V ∧ SomethingExists V ∧
        ExistenceFactsTrue V :=
  TruthCore.Floor.Models.noContingentExistence_has_model

theorem contingent_fact_without_contingent_thing :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit,
      SomeContingentExistence V ∧ NoContingentExistence V ∧ ¬ ExistenceFactsTrue V :=
  TruthCore.Floor.Models.contingent_fact_without_contingent_thing

theorem nothingChanges_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, NothingChanges V ∧ SomethingExists V :=
  TruthCore.Floor.Models.nothingChanges_has_model

theorem nothingIsMoved_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, NothingIsMoved V ∧ SomethingChanges V :=
  TruthCore.Floor.Models.nothingIsMoved_has_model

theorem onlyNonConcreteExist_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit,
      OnlyNonConcreteExist V ∧ ∃ x, V.concrete x :=
  TruthCore.Floor.Models.onlyNonConcreteExist_has_model

theorem noReasons_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, NoReasons V :=
  TruthCore.Floor.Models.noReasons_has_model

theorem noFavouringReasons_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, NoFavouringReasons V ∧ ThereAreReasons V :=
  TruthCore.Floor.Models.noFavouringReasons_has_model

theorem reducibleFavouring_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, ReducibleFavouring V :=
  TruthCore.Floor.Models.reducibleFavouring_has_model

theorem meaning_not_closed_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, SomeMeaningfulNegationNotMeaningful V :=
  TruthCore.Floor.Models.meaning_not_closed_has_model

theorem bruteContingentExistence_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit,
      SomeBruteContingentExistence V ∧ ∃ r f, V.explains V.actual r f :=
  TruthCore.Floor.Models.bruteContingentExistence_has_model

theorem adapter_somethingChanges_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Observation.Change.SomethingChangesReading V.changes ↔ SomethingChanges V :=
  TruthCore.Floor.Adapters.somethingChanges_iff V

theorem adapter_nothingChanges_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Observation.ChangeRivalCoverage.NoChange V.changes ↔ NothingChanges V :=
  TruthCore.Floor.Adapters.nothingChanges_iff V

theorem adapter_somethingIsMoved_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Latin.Aquinas.SummaTheologiae.SomethingIsMovedReading V.movedIn ↔
      SomethingIsMoved V :=
  TruthCore.Floor.Adapters.somethingIsMoved_iff V

theorem adapter_somethingExists_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.AssertionRetorsion.SomeExistent (ExistsActually V) ↔ SomethingExists V :=
  TruthCore.Floor.Adapters.somethingExists_iff V

theorem adapter_nothingExists_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.AssertionRetorsion.NothingExistsIn (ExistsActually V) ↔ NothingExists V :=
  TruthCore.Floor.Adapters.nothingExists_iff V

theorem adapter_somethingIsTrue_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) {Agent : Type}
    (trueFor : Agent → Content → Prop) :
    TruthCore.Logic.Relativism.SomeAbsoluteTruth (truthSemantics V trueFor) ↔
      SomethingIsTrue V :=
  TruthCore.Floor.Adapters.somethingIsTrue_iff V trueFor

theorem adapter_nothingIsTrue_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) {Agent : Type}
    (trueFor : Agent → Content → Prop) :
    TruthCore.Logic.Relativism.GlobalNoAbsoluteTruth (truthSemantics V trueFor) ↔
      NothingIsTrue V :=
  TruthCore.Floor.Adapters.nothingIsTrue_iff V trueFor

theorem adapter_nonContradiction_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.TruthPilot.NegationRespected (IsTrue V) V.neg ↔ NonContradiction V :=
  TruthCore.Floor.Adapters.nonContradiction_iff V

theorem adapter_bivalence_of_negationExhaustive {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (h : TruthCore.Logic.TruthNontriviality.NegationExhaustive (IsTrue V) V.neg) :
    Bivalence V :=
  TruthCore.Floor.Adapters.bivalence_of_negationExhaustive V h

theorem adapter_thereAreReasons_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.EpistemicReasons.ThereAreEpistemicReasons V.reason ↔ ThereAreReasons V :=
  TruthCore.Floor.Adapters.thereAreReasons_iff V

theorem adapter_noReasons_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.EpistemicReasons.EpistemicNihilism V.reason ↔ NoReasons V :=
  TruthCore.Floor.Adapters.noReasons_iff V

theorem adapter_thereAreFavouringReasons_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.EpistemicReasons.ThereAreEpistemicReasons (FavouringReason V) ↔
      ThereAreFavouringReasons V :=
  TruthCore.Floor.Adapters.thereAreFavouringReasons_iff V

theorem adapter_noFavouringReasons_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.EpistemicReasons.EpistemicNihilism (FavouringReason V) ↔
      NoFavouringReasons V :=
  TruthCore.Floor.Adapters.noFavouringReasons_iff V

theorem adapter_somethingConcreteExists_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (causes : World → Thing → Thing → Prop) :
    TruthCore.Logic.CogitoConcrete.InhabitedConcreteAt (ontic V causes) V.concrete V.actual ↔
      SomethingConcreteExists V :=
  TruthCore.Floor.Adapters.somethingConcreteExists_iff V causes

theorem adapter_onlyNonConcreteExist_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (causes : World → Thing → Thing → Prop) :
    TruthCore.Causality.SpineRivalsRootEsse.OnlyNonConcreteExistAt (ontic V causes) V.concrete
      V.actual ↔ OnlyNonConcreteExist V :=
  TruthCore.Floor.Adapters.onlyNonConcreteExist_iff V causes

theorem adapter_coherent_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (causes grounds : World → Thing → Thing → Prop) :
    TruthCore.Explanation.PSRStrength.Coherent (arena V causes grounds) ↔
      ExistenceFactsTrue V :=
  TruthCore.Floor.Adapters.coherent_iff V causes grounds

theorem adapter_contingent_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (causes grounds : World → Thing → Thing → Prop) (w : World) (p : Content) :
    TruthCore.Explanation.PSRStrength.Contingent (arena V causes grounds) w p ↔
      Contingent V w p :=
  TruthCore.Floor.Adapters.contingent_iff V causes grounds w p

theorem adapter_someContingentExistence_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (causes grounds : World → Thing → Thing → Prop) :
    TruthCore.Explanation.AbstractValueFoundation.SomeContingentExistenceAt
        (arena V causes grounds) V.actual ↔ SomeContingentExistence V :=
  TruthCore.Floor.Adapters.someContingentExistence_iff V causes grounds

theorem adapter_contingentExistenceHasAncestor_iff {World Thing Content Respect : Type} (V : Vocabulary World Thing Content Respect)
    (causes grounds : World → Thing → Thing → Prop) :
    TruthCore.Explanation.ExistenceAncestry.ContingentExistenceHasAncestor
        (profile V causes grounds) V.trueAt V.existence V.explains V.actual ↔
      ContingentExistenceHasAncestor V :=
  TruthCore.Floor.Adapters.contingentExistenceHasAncestor_iff V causes grounds

end TruthCore.Results.Floor.VocabularyChecks
