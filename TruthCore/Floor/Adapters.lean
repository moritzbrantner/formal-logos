module

public import TruthCore.Floor.Vocabulary
public import TruthCore.Observation.ChangeRivalCoverage
public import TruthCore.Logic.AssertionRetorsion
public import TruthCore.Logic.EpistemicReasons
public import TruthCore.Logic.Relativism
public import TruthCore.Logic.CogitoConcrete
public import TruthCore.Logic.TruthPilot
public import TruthCore.Logic.TruthNontriviality
public import TruthCore.Causality.SpineRivalsRootEsse
public import TruthCore.Explanation.ExistenceAncestry
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question2.Article3

/-!
# The older floor statements, at a vocabulary

Each older floor statement takes its predicate as a free parameter. Here the
parameter is filled from a `TruthCore.Floor.Vocabulary`, and the result is
proved to be the vocabulary's own statement. So a proof of an older statement
for arbitrary predicates gives the vocabulary's statement, and the two can be
used for each other, without changing any older record.

What an adapter shows: the two statements have the same form once the
vocabulary's term is put in. What it does not show: that the older record meant
this sense. That is said by the record and judged by a reviewer. Two cases
where the recorded sense is known to differ:

- The older statements about concrete existence (records `56f68b40` and
  `041d5260`) are labelled with the sense "has its own act of existence". The
  vocabulary's `concrete` is fixed by paradigms. The adapters hold because the
  older statements hold for every predicate, and they carry no claim that the
  two senses agree.
- The older statements about epistemic reasons take an unconstrained relation.
  Adapters are given for two fillings, the thin `reason` and the
  `FavouringReason`. The record that names the error theory (`38f44eff`) is
  that theory's statement only with the second filling.

The older structures carry fields the vocabulary has no term for: a causal
relation in `Ontic`, a grounding relation in `Profile`, truth for a subject in
`TruthSemantics`. The adapters take these as arguments and no statement adapted
here reads them.

No adapter is given for these older statements:

- "Some proposition holds" (`TruthCore.Logic.TruthPilot.SomePropositionHolds`)
  and excluded middle (`TruthCore.Logic.ExcludedMiddle`) are about Lean's own
  propositions; the vocabulary has no term for them.
- Non-contradiction for case predicates
  (`TruthCore.Logic.CaseNonContradiction`) is about Lean's own negation, not
  about contents.
- Meaning closed under negation
  (`TruthCore.Logic.Verificationism.MeaningClosedUnderNegation`) is stated over
  a `Language` with conjunction, disjunction and a negation that is true
  exactly where the sentence is not. A vocabulary supplies neither connective
  and does not assume that law.
- The expressed negation of `TruthCore.Logic.NegationGapGlut` requires that the
  double negation of a content is the same content. A vocabulary gives only
  that the two are true together.
- McTaggart's two theses (`TruthCore.Comparison.McTaggart.UnrealityOfTime`)
  need a temporal series, for which the vocabulary has no term. Their
  consequence that nothing changes is adapted as `nothingChanges_iff`.
- The older ancestry gap (`TruthCore.Explanation.ExistenceAncestry.AncestryGap`)
  says of the remaining ancestors that they exist necessarily. It implies the
  vocabulary's only under the premise `ExistenceFactsTrue`.
-/

@[expose] public section

namespace TruthCore.Floor.Adapters

open TruthCore.Floor
open TruthCore.German.Kant.CosmologicalInference (Ontic)
open TruthCore.Causality.BruteFoundationBoundary (Profile)

variable {World Thing Content Respect : Type}

/-- The older modal and existence data of a vocabulary. The causal relation is
supplied from outside. -/
def ontic (V : Vocabulary World Thing Content Respect) (causes : World → Thing → Thing → Prop) :
    Ontic World Thing :=
  ⟨⟨V.access⟩, V.existsAt, causes⟩

/-- The older profile of a vocabulary. The causal and the grounding relation
are supplied from outside. -/
def profile (V : Vocabulary World Thing Content Respect)
    (causes grounds : World → Thing → Thing → Prop) : Profile World Thing :=
  ⟨ontic V causes, V.concrete, grounds⟩

/-- The older arena of a vocabulary: truth as holding, existence facts and
admission as a reason. -/
def arena (V : Vocabulary World Thing Content Respect)
    (causes grounds : World → Thing → Thing → Prop) :
    TruthCore.Explanation.PSRStrength.Arena World Thing Content :=
  TruthCore.Explanation.AbstractValueFoundation.arenaOn (profile V causes grounds)
    V.trueAt V.existence V.explains

/-- The older truth data of a vocabulary. Truth for a subject is supplied from
outside. -/
def truthSemantics (V : Vocabulary World Thing Content Respect) {Agent : Type}
    (trueFor : Agent → Content → Prop) :
    TruthCore.Logic.SelfApplication.TruthSemantics Agent Content :=
  ⟨IsTrue V, trueFor⟩

/-! ## Change -/

theorem somethingChanges_iff (V : Vocabulary World Thing Content Respect) :
    TruthCore.Observation.Change.SomethingChangesReading V.changes ↔ SomethingChanges V :=
  Iff.rfl

theorem nothingChanges_iff (V : Vocabulary World Thing Content Respect) :
    TruthCore.Observation.ChangeRivalCoverage.NoChange V.changes ↔ NothingChanges V :=
  Iff.rfl

/-! ## Motion -/

theorem somethingIsMoved_iff (V : Vocabulary World Thing Content Respect) :
    TruthCore.Latin.Aquinas.SummaTheologiae.SomethingIsMovedReading V.movedIn ↔
      SomethingIsMoved V :=
  Iff.rfl

/-! ## Existence -/

theorem somethingExists_iff (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.AssertionRetorsion.SomeExistent (ExistsActually V) ↔ SomethingExists V :=
  Iff.rfl

theorem nothingExists_iff (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.AssertionRetorsion.NothingExistsIn (ExistsActually V) ↔ NothingExists V :=
  (Floor.nothingExists_iff V).symm

/-! ## Truth -/

theorem somethingIsTrue_iff (V : Vocabulary World Thing Content Respect) {Agent : Type}
    (trueFor : Agent → Content → Prop) :
    TruthCore.Logic.Relativism.SomeAbsoluteTruth (truthSemantics V trueFor) ↔
      SomethingIsTrue V :=
  Iff.rfl

theorem nothingIsTrue_iff (V : Vocabulary World Thing Content Respect) {Agent : Type}
    (trueFor : Agent → Content → Prop) :
    TruthCore.Logic.Relativism.GlobalNoAbsoluteTruth (truthSemantics V trueFor) ↔
      NothingIsTrue V :=
  Iff.rfl

/-! ## Negation -/

/-- The older exclusion statement, at a vocabulary, is non-contradiction. -/
theorem nonContradiction_iff (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.TruthPilot.NegationRespected (IsTrue V) V.neg ↔ NonContradiction V :=
  ⟨fun h p ⟨ht, hf⟩ => h p hf ht, fun h p hf ht => h p ⟨ht, hf⟩⟩

/-- The older exhaustion statement, at a vocabulary, gives bivalence. It is
stronger: it does not restrict to meaningful contents. -/
theorem bivalence_of_negationExhaustive (V : Vocabulary World Thing Content Respect)
    (h : TruthCore.Logic.TruthNontriviality.NegationExhaustive (IsTrue V) V.neg) :
    Bivalence V :=
  fun p _ => h p

/-! ## Epistemic reasons, thin sense -/

theorem thereAreReasons_iff (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.EpistemicReasons.ThereAreEpistemicReasons V.reason ↔ ThereAreReasons V :=
  Iff.rfl

theorem noReasons_iff (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.EpistemicReasons.EpistemicNihilism V.reason ↔ NoReasons V :=
  Iff.rfl

/-! ## Epistemic reasons, favouring sense -/

theorem thereAreFavouringReasons_iff (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.EpistemicReasons.ThereAreEpistemicReasons (FavouringReason V) ↔
      ThereAreFavouringReasons V :=
  Iff.rfl

/-- The older statement of nihilism about epistemic reasons, filled with the
favouring reason, is the vocabulary's denial of favouring reasons. -/
theorem noFavouringReasons_iff (V : Vocabulary World Thing Content Respect) :
    TruthCore.Logic.EpistemicReasons.EpistemicNihilism (FavouringReason V) ↔
      NoFavouringReasons V :=
  Iff.rfl

/-! ## Concrete existence -/

theorem somethingConcreteExists_iff (V : Vocabulary World Thing Content Respect)
    (causes : World → Thing → Thing → Prop) :
    TruthCore.Logic.CogitoConcrete.InhabitedConcreteAt (ontic V causes) V.concrete V.actual ↔
      SomethingConcreteExists V :=
  Iff.rfl

theorem onlyNonConcreteExist_iff (V : Vocabulary World Thing Content Respect)
    (causes : World → Thing → Thing → Prop) :
    TruthCore.Causality.SpineRivalsRootEsse.OnlyNonConcreteExistAt (ontic V causes) V.concrete
      V.actual ↔ OnlyNonConcreteExist V :=
  Iff.rfl

/-! ## Contingent existence and its reasons -/

/-- The older premise that existence facts are true exactly where the thing
exists is, at a vocabulary, the premise `ExistenceFactsTrue`: the other half
is a law of the vocabulary. So an older argument moved to a vocabulary keeps
this premise in its report. -/
theorem coherent_iff (V : Vocabulary World Thing Content Respect)
    (causes grounds : World → Thing → Thing → Prop) :
    TruthCore.Explanation.PSRStrength.Coherent (arena V causes grounds) ↔
      ExistenceFactsTrue V :=
  ⟨fun h w x hx => (h w x).mpr hx,
    fun h w x => ⟨V.existsAt_of_trueAt_existence w x, h w x⟩⟩

theorem contingent_iff (V : Vocabulary World Thing Content Respect)
    (causes grounds : World → Thing → Thing → Prop) (w : World) (p : Content) :
    TruthCore.Explanation.PSRStrength.Contingent (arena V causes grounds) w p ↔
      Contingent V w p :=
  Iff.rfl

theorem someContingentExistence_iff (V : Vocabulary World Thing Content Respect)
    (causes grounds : World → Thing → Thing → Prop) :
    TruthCore.Explanation.AbstractValueFoundation.SomeContingentExistenceAt
        (arena V causes grounds) V.actual ↔ SomeContingentExistence V :=
  Iff.rfl

theorem contingentExistenceHasAncestor_iff (V : Vocabulary World Thing Content Respect)
    (causes grounds : World → Thing → Thing → Prop) :
    TruthCore.Explanation.ExistenceAncestry.ContingentExistenceHasAncestor
        (profile V causes grounds) V.trueAt V.existence V.explains V.actual ↔
      ContingentExistenceHasAncestor V :=
  Iff.rfl

end TruthCore.Floor.Adapters
