module

public import Mathlib.ModelTheory.Satisfiability

/-!
# Scoped first-order interpretation adapter for worldview families (#2056)

Reuses Mathlib's first-order syntax, satisfaction, theories, `IsSatisfiable`,
semantic consequence `⊨ᵇ` and the compactness theorem
(`Theory.isSatisfiable_iff_isFinitelySatisfiable`). No second FOL library.

Scope fixed by this module:

* Object-language sentences (`L.Sentence`) are distinct from Lean `Prop`s. A
  Lean proposition is connected to a sentence only by an explicit adequacy
  lemma about a stated interpretation.
* `IsSatisfiable` is Mathlib's: some nonempty structure for the declared
  language models the theory. Empty domains are excluded by that definition.
* `Independent T φ` is model-class independence in the declared language. It is
  not metaphysical possibility of either side, not observed
  underdetermination and not Boolean (SAT) consistency of propositional
  atoms; a model witnesses only its own formal interpretation.

The single-binary-relation signature below is the shared language of one
relational family: one relation symbol and equality, nothing else.
-/

@[expose] public section

namespace TruthCore.Logic.FirstOrderFamily

open FirstOrder Language

/-- Model-class independence of `φ` over `T` in the declared language: both
`T ∪ {φ}` and `T ∪ {¬φ}` have (nonempty) models. -/
def Independent {L : Language} (T : L.Theory) (φ : L.Sentence) : Prop :=
  (T ∪ {φ}).IsSatisfiable ∧ (T ∪ {φ.not}).IsSatisfiable

/-- Independence excludes semantic consequence in both directions. -/
theorem not_models_of_independent {L : Language} {T : L.Theory} {φ : L.Sentence}
    (h : Independent T φ) : ¬ T ⊨ᵇ φ ∧ ¬ T ⊨ᵇ φ.not := by
  constructor
  · rw [Theory.models_iff_not_satisfiable]
    exact fun hn => hn h.2
  · intro hm
    obtain ⟨M⟩ := h.1
    have hT : M ⊨ T := Theory.Model.mono M.is_model Set.subset_union_left
    have hφ : M ⊨ φ := Theory.realize_sentence_of_mem (T ∪ {φ}) (by simp)
    have hnφ : M ⊨ φ.not := Theory.models_sentence_iff.1 hm (Theory.ModelType.of T M)
    exact (Sentence.realize_not M).1 hnφ hφ

/-- Two concrete nonempty structures, one satisfying `T` and `φ`, the other
`T` and `¬φ`, certify independence. -/
theorem independent_of_models {L : Language} {T : L.Theory} {φ : L.Sentence}
    (M₁ : Type) [Nonempty M₁] [L.Structure M₁] (hT₁ : M₁ ⊨ T) (hφ₁ : M₁ ⊨ φ)
    (M₂ : Type) [Nonempty M₂] [L.Structure M₂] (hT₂ : M₂ ⊨ T) (hφ₂ : ¬ M₂ ⊨ φ) :
    Independent T φ := by
  constructor
  · have : M₁ ⊨ T ∪ {φ} := Theory.model_iff_subset_completeTheory.2 (by
      intro ψ hψ
      rcases hψ with hψ | hψ
      · exact (Theory.model_iff_subset_completeTheory.1 hT₁) hψ
      · rw [Set.mem_singleton_iff.1 hψ]; exact hφ₁)
    exact Theory.Model.isSatisfiable M₁
  · have : M₂ ⊨ T ∪ {φ.not} := Theory.model_iff_subset_completeTheory.2 (by
      intro ψ hψ
      rcases hψ with hψ | hψ
      · exact (Theory.model_iff_subset_completeTheory.1 hT₂) hψ
      · rw [Set.mem_singleton_iff.1 hψ]
        exact (Sentence.realize_not M₂).2 hφ₂)
    exact Theory.Model.isSatisfiable M₂

/-! ## One binary relation -/

/-- The only non-logical symbol: one binary relation. Its reading is supplied
by each application (for example direct existential support), never by name. -/
inductive RelSymb : ℕ → Type where
  | rel : RelSymb 2

/-- The shared signature: no function symbols, one binary relation. -/
def relLanguage : Language := ⟨fun _ => Empty, RelSymb⟩

/-- The relation symbol of `relLanguage`. -/
def R : relLanguage.Relations 2 := RelSymb.rel

/-- The interpreted relation of any `relLanguage`-structure. -/
def interpretedRel (M : Type*) [relLanguage.Structure M] (a b : M) : Prop :=
  Structure.RelMap R ![a, b]

/-- Carrier synonym that interprets `R` by a given Lean relation. This is the
interpretation adapter: one stated Lean relation, read as the only symbol. -/
def RelCarrier {D : Type} (_r : D → D → Prop) : Type := D

instance {D : Type} (r : D → D → Prop) : relLanguage.Structure (RelCarrier r) where
  funMap := fun f => Empty.elim f
  RelMap := fun {n} s xs => match n, s with
    | _, RelSymb.rel => r (xs 0) (xs 1)

instance {D : Type} [h : Nonempty D] (r : D → D → Prop) : Nonempty (RelCarrier r) := h

/-- The adapter interprets `R` as exactly the supplied relation. -/
@[simp] theorem interpretedRel_relCarrier {D : Type} (r : D → D → Prop) (a b : D) :
    interpretedRel (RelCarrier r) a b ↔ r a b := Iff.rfl

/-- `∀x, ¬ R x x`. -/
def irreflSentence : relLanguage.Sentence :=
  ∀' ∼ (R.boundedFormula₂ (&0) (&0))

/-- `∀x y z, R x y ∧ R y z → R x z`. -/
def transSentence : relLanguage.Sentence :=
  ∀' ∀' ∀' ((R.boundedFormula₂ (&0) (&1) ⊓ R.boundedFormula₂ (&1) (&2)) ⟹
    R.boundedFormula₂ (&0) (&2))

/-- `∃x ∀y, ¬ R y x`: some element has no `R`-predecessor. -/
def sourceSentence : relLanguage.Sentence :=
  ∃' ∀' ∼ (R.boundedFormula₂ (&1) (&0))

/-! ### Adequacy of the used fragment -/

theorem realize_irreflSentence (M : Type*) [relLanguage.Structure M] :
    M ⊨ irreflSentence ↔ ∀ a : M, ¬ interpretedRel M a a := by
  simp only [irreflSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_not, BoundedFormula.realize_rel₂, interpretedRel]
  simp [Fin.snoc]

theorem realize_transSentence (M : Type*) [relLanguage.Structure M] :
    M ⊨ transSentence ↔ ∀ a b c : M,
      interpretedRel M a b ∧ interpretedRel M b c → interpretedRel M a c := by
  simp only [transSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_rel₂,
    interpretedRel]
  simp [Fin.snoc]

theorem realize_sourceSentence (M : Type*) [relLanguage.Structure M] :
    M ⊨ sourceSentence ↔ ∃ a : M, ∀ b : M, ¬ interpretedRel M b a := by
  simp only [sourceSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_not, BoundedFormula.realize_rel₂,
    interpretedRel]
  simp [Fin.snoc]

end TruthCore.Logic.FirstOrderFamily
