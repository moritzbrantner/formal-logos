module

public import TruthCore.Logic.FirstOrderFamily
public import TruthCore.Causality.NecessarilyUnderived

/-!
# First-order scope of well-founded present existential support (#2056)

Applies the scoped first-order adapter `TruthCore.Logic.FirstOrderFamily` to the
open premise `WellFoundedPresentEsseSupport` (statement 47a97912) of the
necessarily-underived family.

Interpretation fixed here: the one-relation language `relLanguage` is read on
the beings that exist at the selected world `w₀`, with the symbol `R c x` read
as `supportsEsse w₀ c x` (`PresentEsseSupport` restricted to existing targets).
`wellFoundedPresentEsseSupport_iff` proves that this restriction loses nothing:
the premise is equivalent to well-foundedness of the interpreted relation.

Findings (each scoped to Mathlib's first-order semantics):

1. `sourceSentence` (`∃x ∀y ¬R y x`: some existing being has no existing direct
   supporter) is satisfied by every nonempty well-founded interpretation
   (`realize_source_of_wellFounded`). It is one first-order consequence of the
   premise's model class, not the whole first-order theory of that class.
2. That sentence is independent of the irreflexivity theory (finite witnesses,
   the two-cycle matching the recorded loop model) and of the strict-order
   theory (a one-point model and the descending ℕ chain); every finite
   strict-order model satisfies it, so the regress side over strict order needs
   an infinite model. The strict-order theory assumes support is transitive,
   which direct existential support need not be.
3. By Mathlib's compactness theorem, no first-order theory in this language
   has exactly the well-founded interpretations as its models
   (`not_axiomatizable_wellFounded`). Hence every set of first-order sentences
   true in all well-founded interpretations also holds in some ill-founded one
   (`exists_illFounded_model_of_wellFounded_consequences`).
4. Not axiomatizable is not underivable: a theory whose models are a proper
   subclass of the well-founded ones can entail the premise (for example
   `∀x ∀y ¬R x y`). The same compactness argument shows that any first-order
   theory in this language all of whose models are well-founded imposes a
   uniform finite bound on support depth
   (`entails_wellFounded_implies_bounded_depth`). A first-order route to the
   premise in this language must therefore commit to bounded depth.

Nothing here asserts or denies the premise. A model witnesses only its formal
interpretation; independence is model-class independence, not metaphysical
possibility. Well-foundedness is not first-order definable in any first-order
expansion either: an ℕ-valued rank or a clock added as first-order vocabulary
with first-order axioms still has nonstandard models with infinite descent.
Such structure decides well-foundedness only under a standard, non-first-order
reading (the actual ℕ as rank, a genuine well-order of times, finite ancestor
sets) or a second-order reading of the premise. In-degree local finiteness does
not suffice: the successor chain `succModel` (only `b + 1` supports `b`) gives
each element exactly one supporter and is not well-founded
(`succ_locally_finite_not_wellFounded`). The strict-order chain `chainModel`
gives each element infinitely many supporters and is not that witness.
-/

@[expose] public section

namespace TruthCore.Causality.EsseSupportFirstOrder

open FirstOrder Language
open TruthCore.Logic.FirstOrderFamily
open TruthCore.Causality.NecessarilyUnderived
open TruthCore.German.Kant.CosmologicalInference

/-! ## Interpretation adapter for the support premise -/

variable {World Being : Type}

/-- The existing beings at `w₀`. -/
abbrev Existing (m : Ontic World Being) (w₀ : World) : Type :=
  {b : Being // m.ExistsAt w₀ b}

/-- Direct existential support between existing beings at `w₀`. -/
def existingSupport (m : Ontic World Being)
    (supportsEsse : World → Being → Being → Prop) (w₀ : World)
    (c x : Existing m w₀) : Prop :=
  supportsEsse w₀ c.val x.val

/-- The first-order interpretation of the support premise: the existing beings
at `w₀`, `R` read as direct existential support there. -/
abbrev supportModel (m : Ontic World Being)
    (supportsEsse : World → Being → Being → Prop) (w₀ : World) : Type :=
  RelCarrier (existingSupport m supportsEsse w₀)

/-- Adequacy: the open premise is exactly well-foundedness of the interpreted
relation; restricting targets to existing beings loses nothing because every
edge's source exists. -/
theorem wellFoundedPresentEsseSupport_iff (m : Ontic World Being)
    (supportsEsse : World → Being → Being → Prop) (w₀ : World) :
    WellFoundedPresentEsseSupport m supportsEsse w₀ ↔
      WellFounded (interpretedRel (supportModel m supportsEsse w₀)) := by
  constructor
  · intro h
    exact (InvImage.wf (fun x : Existing m w₀ => x.val) h).mono fun c x hcx =>
      ⟨c.property, hcx⟩
  · intro h
    have hAcc : ∀ x : Existing m w₀,
        Acc (PresentEsseSupport m supportsEsse w₀) x.val := by
      intro x
      induction h.apply x with
      | intro x _ ih =>
        exact Acc.intro _ fun c hc => ih ⟨c, hc.1⟩ hc.2
    exact ⟨fun x => Acc.intro x fun c hc => hAcc ⟨c, hc.1⟩⟩

/-- Adequacy of the source sentence on the support interpretation. -/
theorem realize_source_supportModel_iff (m : Ontic World Being)
    (supportsEsse : World → Being → Being → Prop) (w₀ : World) :
    supportModel m supportsEsse w₀ ⊨ sourceSentence ↔
      ∃ x, m.ExistsAt w₀ x ∧ NoExistingSupportAt m supportsEsse w₀ x := by
  rw [realize_sourceSentence]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.val, x.property, fun c hc hcx => hx ⟨c, hc⟩ hcx⟩
  · rintro ⟨x, hxe, hx⟩
    exact ⟨⟨x, hxe⟩, fun c hcx => hx c.val c.property hcx⟩

/-! ## The source sentence is a first-order consequence of well-foundedness -/

theorem realize_source_of_wellFounded (M : Type) [relLanguage.Structure M]
    [Nonempty M] (h : WellFounded (interpretedRel M)) : M ⊨ sourceSentence := by
  rw [realize_sourceSentence]
  obtain ⟨x, -, hx⟩ := h.has_min Set.univ Set.univ_nonempty
  exact ⟨x, fun y hy => hx y trivial hy⟩

/-- On the support interpretation, the premise and an existing being give an
existing being with no existing direct supporter. -/
theorem source_of_wellFoundedPresentEsseSupport (m : Ontic World Being)
    (supportsEsse : World → Being → Being → Prop) (w₀ : World)
    (hWF : WellFoundedPresentEsseSupport m supportsEsse w₀)
    (hInhabited : ∃ b, m.ExistsAt w₀ b) :
    ∃ x, m.ExistsAt w₀ x ∧ NoExistingSupportAt m supportsEsse w₀ x := by
  obtain ⟨b, hb⟩ := hInhabited
  have : Nonempty (supportModel m supportsEsse w₀) := ⟨⟨b, hb⟩⟩
  exact (realize_source_supportModel_iff m supportsEsse w₀).1
    (realize_source_of_wellFounded _
      ((wellFoundedPresentEsseSupport_iff m supportsEsse w₀).1 hWF))

/-! ## Independence witnesses -/

/-- One-point model with no support edge. -/
abbrev pointModel : Type := RelCarrier (fun _ _ : Unit => False)

/-- Two-cycle: each of two beings directly supports the other. -/
abbrev cycleModel : Type := RelCarrier (fun a b : Bool => a ≠ b)

/-- Endless descending chain: `n + 1` (and every larger number) supports `n`. -/
abbrev chainModel : Type := RelCarrier (fun a b : ℕ => b < a)

/-- Successor chain: exactly `b + 1` supports `b`. Not transitive, so it is not
a strict-order model; it is the witness for in-degree local finiteness. -/
abbrev succModel : Type := RelCarrier (fun a b : ℕ => a = b + 1)

/-- In the successor chain every element has at most one supporter (in-degree
local finiteness), and the interpreted relation is not well-founded. -/
theorem succ_locally_finite_not_wellFounded :
    (∀ b a a' : succModel, interpretedRel succModel a b →
        interpretedRel succModel a' b → a = a') ∧
      ¬ WellFounded (interpretedRel succModel) := by
  refine ⟨fun b a a' h h' => ?_, fun hWF => ?_⟩
  · change a = (show ℕ from b) + 1 at h
    change a' = (show ℕ from b) + 1 at h'
    exact h.trans h'.symm
  · obtain ⟨x, -, hx⟩ := hWF.has_min Set.univ Set.univ_nonempty
    exact hx ((show ℕ from x) + 1) trivial (show (show ℕ from x) + 1 = (show ℕ from x) + 1 from rfl)

theorem point_irrefl : pointModel ⊨ irreflSentence := by
  rw [realize_irreflSentence]; intro a h; exact h

theorem point_trans : pointModel ⊨ transSentence := by
  rw [realize_transSentence]; rintro a b c ⟨h, -⟩; exact h

theorem point_source : pointModel ⊨ sourceSentence := by
  rw [realize_sourceSentence]; exact ⟨(), fun _ h => h⟩

theorem cycle_irrefl : cycleModel ⊨ irreflSentence := by
  rw [realize_irreflSentence]; intro a h; exact h rfl

theorem cycle_not_source : ¬ cycleModel ⊨ sourceSentence := by
  rw [realize_sourceSentence]
  rintro ⟨a, h⟩
  exact h (!a) (by change (!a) ≠ a; cases a <;> decide)

theorem chain_irrefl : chainModel ⊨ irreflSentence := by
  rw [realize_irreflSentence]; intro a h; exact lt_irrefl (α := ℕ) a h

theorem chain_trans : chainModel ⊨ transSentence := by
  rw [realize_transSentence]; rintro a b c ⟨h₁, h₂⟩; exact lt_trans (α := ℕ) h₂ h₁

theorem chain_not_source : ¬ chainModel ⊨ sourceSentence := by
  rw [realize_sourceSentence]
  rintro ⟨a, h⟩
  exact h ((show ℕ from a) + 1) (show (show ℕ from a) < (show ℕ from a) + 1 from Nat.lt_succ_self _)

/-- Irreflexivity (no self-support) alone. -/
def irreflTheory : relLanguage.Theory := {irreflSentence}

/-- Strict order: irreflexive and transitive support. -/
def strictTheory : relLanguage.Theory := {irreflSentence, transSentence}

/-- Over no self-support, the source sentence is independent with FINITE
witnesses: the one-point model and the two-cycle. -/
theorem source_independent_irrefl : Independent irreflTheory sourceSentence := by
  refine independent_of_models pointModel ?_ point_source cycleModel ?_ cycle_not_source
  · simpa [irreflTheory, Theory.model_singleton_iff] using point_irrefl
  · simpa [irreflTheory, Theory.model_singleton_iff] using cycle_irrefl

/-- Over the strict-order theory the source sentence is independent too; the
negative witness is the infinite descending ℕ chain. -/
theorem source_independent_strict : Independent strictTheory sourceSentence := by
  refine independent_of_models pointModel ?_ point_source chainModel ?_ chain_not_source
  · simp only [strictTheory, Theory.model_insert_iff, Theory.model_singleton_iff]
    exact ⟨point_irrefl, point_trans⟩
  · simp only [strictTheory, Theory.model_insert_iff, Theory.model_singleton_iff]
    exact ⟨chain_irrefl, chain_trans⟩

/-- Every FINITE nonempty strict-order model satisfies the source sentence, so
no finite countermodel separates the strict-order theory from it. -/
theorem finite_strict_model_source (M : Type) [relLanguage.Structure M]
    [Nonempty M] [Finite M] (h : M ⊨ strictTheory) : M ⊨ sourceSentence := by
  simp only [strictTheory, Theory.model_insert_iff, Theory.model_singleton_iff,
    realize_irreflSentence, realize_transSentence] at h
  obtain ⟨hIrr, hTr⟩ := h
  have : Std.Irrefl (interpretedRel M) := ⟨hIrr⟩
  have : IsTrans M (interpretedRel M) := ⟨fun a b c h₁ h₂ => hTr a b c ⟨h₁, h₂⟩⟩
  exact realize_source_of_wellFounded M (Finite.wellFounded_of_trans_of_irrefl _)

/-! ## Compactness: well-foundedness is not first-order axiomatizable here -/

/-- `R(c_{n+1}, c_n)` over the language with fresh constants `c_n`. -/
def chainSentence (n : ℕ) : relLanguage[[ℕ]].Sentence :=
  Relations.formula₂ ((relLanguage.lhomWithConstants ℕ).onRelation R)
    (relLanguage.con (n + 1)).term (relLanguage.con n).term

/-- The theory `T` (lifted) with the first `N` chain sentences. -/
def stage (T : relLanguage.Theory) (N : ℕ) : relLanguage[[ℕ]].Theory :=
  (relLanguage.lhomWithConstants ℕ).onTheory T ∪ chainSentence '' Set.Iio N

theorem stage_mono (T : relLanguage.Theory) : Monotone (stage T) := by
  intro N N' h
  exact Set.union_subset_union_right _
    (Set.image_mono (Set.Iio_subset_Iio h))

/-- Each finite stage has the well-founded model `(ℕ, <)` with `c_n := N - n`. -/
theorem stage_satisfiable (T : relLanguage.Theory)
    (hT : ∀ (M : Type) [relLanguage.Structure M] [Nonempty M],
      M ⊨ T ↔ WellFounded (interpretedRel M)) (N : ℕ) :
    (stage T N).IsSatisfiable := by
  let M : Type := RelCarrier (fun a b : ℕ => a < b)
  let : (constantsOn ℕ).Structure M := constantsOn.structure (fun n : ℕ => N - n)
  have : Nonempty M := ⟨(0 : ℕ)⟩
  have hM : M ⊨ T := (hT M).2 (by
    change WellFounded (fun a b : ℕ => a < b)
    exact wellFounded_lt)
  have : M ⊨ stage T N := by
    refine Theory.model_iff_subset_completeTheory.2 ?_
    rintro φ (hφ | ⟨n, hn, rfl⟩)
    · exact Theory.model_iff_subset_completeTheory.1
        ((LHom.onTheory_model (relLanguage.lhomWithConstants ℕ) T).2 hM) hφ
    · change M ⊨ chainSentence n
      rw [chainSentence, Sentence.Realize, Formula.realize_rel₂]
      change N - (n + 1) < N - n
      have : n < N := hn
      omega
  exact Theory.Model.isSatisfiable M

/-- Compactness core: if every finite stage is satisfiable, some model of `T`
has an ill-founded interpreted relation (the constants form an endless
descending chain in the reduct). -/
theorem exists_illFounded_of_stages (T : relLanguage.Theory)
    (hStages : ∀ N, (stage T N).IsSatisfiable) :
    ∃ K : Theory.ModelType.{0, 0, 0} T, ¬ WellFounded (interpretedRel K) := by
  have hU : Theory.IsSatisfiable (⋃ N, stage T N) :=
    (Theory.isSatisfiable_directed_union_iff (stage_mono T).directed_le).2 hStages
  obtain ⟨M⟩ := hU
  have hStage : ∀ N, M ⊨ stage T N := fun N =>
    Theory.Model.mono M.is_model (Set.subset_iUnion (stage T) N)
  have : M ⊨ (relLanguage.lhomWithConstants ℕ).onTheory T :=
    Theory.Model.mono (hStage 0) Set.subset_union_left
  let K := (Theory.ModelType.of ((relLanguage.lhomWithConstants ℕ).onTheory T) M).reduct
    (relLanguage.lhomWithConstants ℕ)
  refine ⟨K, fun hWF => ?_⟩
  let f : ℕ → K := fun n =>
    (show M from (relLanguage.con n).term.realize (default : Empty → M))
  have hChain : ∀ n, interpretedRel K (f (n + 1)) (f n) := by
    intro n
    have h := Theory.realize_sentence_of_mem (M := M) (stage T (n + 1))
      (Or.inr ⟨n, Nat.lt_succ_self n, rfl⟩)
    rw [chainSentence, Sentence.Realize, Formula.realize_rel₂] at h
    exact h
  obtain ⟨x, ⟨n, rfl⟩, hx⟩ := hWF.has_min (Set.range f) ⟨f 0, 0, rfl⟩
  exact hx (f (n + 1)) ⟨n + 1, rfl⟩ (hChain n)

/-- **Expressivity limit.** No first-order theory in the one-relation language
has exactly the (nonempty) well-founded interpretations as its models. Uses
Mathlib's compactness theorem through `isSatisfiable_directed_union_iff`. -/
theorem not_axiomatizable_wellFounded :
    ¬ ∃ T : relLanguage.Theory, ∀ (M : Type) [relLanguage.Structure M] [Nonempty M],
      M ⊨ T ↔ WellFounded (interpretedRel M) := by
  rintro ⟨T, hT⟩
  obtain ⟨K, hK⟩ := exists_illFounded_of_stages T (stage_satisfiable T hT)
  exact hK ((hT K).1 K.is_model)

/-- A descending `R`-chain of length `N` in `M`: `f (n+1)` supports `f n` for
every `n < N`. -/
def HasDescendingChain (M : Type) [relLanguage.Structure M] (N : ℕ) : Prop :=
  ∃ f : ℕ → M, ∀ n < N, interpretedRel M (f (n + 1)) (f n)

/-- A model of `T` with a descending chain of length `N` satisfies stage `N`. -/
theorem stage_satisfiable_of_chain (T : relLanguage.Theory) (N : ℕ)
    (M : Type) [relLanguage.Structure M] [Nonempty M] (hM : M ⊨ T)
    (hChain : HasDescendingChain M N) : (stage T N).IsSatisfiable := by
  obtain ⟨f, hf⟩ := hChain
  let : (constantsOn ℕ).Structure M := constantsOn.structure f
  have : M ⊨ stage T N := by
    refine Theory.model_iff_subset_completeTheory.2 ?_
    rintro φ (hφ | ⟨n, hn, rfl⟩)
    · exact Theory.model_iff_subset_completeTheory.1
        ((LHom.onTheory_model (relLanguage.lhomWithConstants ℕ) T).2 hM) hφ
    · change M ⊨ chainSentence n
      rw [chainSentence, Sentence.Realize, Formula.realize_rel₂]
      exact hf n hn
  exact Theory.Model.isSatisfiable M

/-- **Bounded depth.** A first-order theory in this language whose every
nonempty model is well-founded imposes a uniform finite bound on support depth:
for some `N`, no model of it has a descending chain of length `N`. So a
first-order route to well-foundedness in this language must commit to bounded
depth. -/
theorem entails_wellFounded_implies_bounded_depth (T : relLanguage.Theory)
    (hT : ∀ (M : Type) [relLanguage.Structure M] [Nonempty M],
      M ⊨ T → WellFounded (interpretedRel M)) :
    ∃ N, ∀ (M : Type) [relLanguage.Structure M] [Nonempty M],
      M ⊨ T → ¬ HasDescendingChain M N := by
  by_contra hNo
  push Not at hNo
  have hStages : ∀ N, (stage T N).IsSatisfiable := by
    intro N
    obtain ⟨M, _, _, hM, hChain⟩ := hNo N
    exact stage_satisfiable_of_chain T N M hM hChain
  obtain ⟨K, hK⟩ := exists_illFounded_of_stages T hStages
  exact hK (hT K K.is_model)

/-- Every first-order consequence of well-foundedness in this language also
holds in some ill-founded interpretation: the full first-order theory of the
well-founded interpretations has a model with an endless descending chain. -/
theorem exists_illFounded_model_of_wellFounded_consequences
    (T : relLanguage.Theory)
    (hT : ∀ (M : Type) [relLanguage.Structure M] [Nonempty M],
      WellFounded (interpretedRel M) → M ⊨ T) :
    ∃ (M : Type) (_ : relLanguage.Structure M) (_ : Nonempty M),
      M ⊨ T ∧ ¬ WellFounded (interpretedRel M) := by
  by_contra hNone
  push Not at hNone
  exact not_axiomatizable_wellFounded ⟨T, fun M _ _ =>
    ⟨fun h => hNone M inferInstance inferInstance h, hT M⟩⟩


/-! ## The registered boundary statement -/

/-- First-order boundary of the support premise in the one-relation language
(statement registered for #2056): (1) adequacy of the support interpretation;
(2) the source sentence is independent of no self-support and (3) of strict
order; (4) every finite strict-order model has a source; (5) no first-order
theory in this language has exactly the well-founded interpretations as its
models; (6) any first-order theory in this language all of whose models are
well-founded bounds descending-chain length uniformly; (7) the successor chain
has in-degree at most one and is not well-founded. Model-class facts only:
not the truth, falsity or metaphysical possibility of the premise. -/
def SupportPremiseFirstOrderBoundary : Prop :=
  (∀ (World Being : Type) (m : Ontic World Being)
      (supportsEsse : World → Being → Being → Prop) (w₀ : World),
      WellFoundedPresentEsseSupport m supportsEsse w₀ ↔
        WellFounded (interpretedRel (supportModel m supportsEsse w₀))) ∧
  Independent irreflTheory sourceSentence ∧
  Independent strictTheory sourceSentence ∧
  (∀ (M : Type) [relLanguage.Structure M] [Nonempty M] [Finite M],
      M ⊨ strictTheory → M ⊨ sourceSentence) ∧
  (¬ ∃ T : relLanguage.Theory, ∀ (M : Type) [relLanguage.Structure M] [Nonempty M],
      M ⊨ T ↔ WellFounded (interpretedRel M)) ∧
  (∀ T : relLanguage.Theory,
    (∀ (M : Type) [relLanguage.Structure M] [Nonempty M],
      M ⊨ T → WellFounded (interpretedRel M)) →
    ∃ N, ∀ (M : Type) [relLanguage.Structure M] [Nonempty M],
      M ⊨ T → ¬ HasDescendingChain M N) ∧
  ((∀ b a a' : succModel, interpretedRel succModel a b →
        interpretedRel succModel a' b → a = a') ∧
      ¬ WellFounded (interpretedRel succModel))

end TruthCore.Causality.EsseSupportFirstOrder
