module

public import TruthCore.Causality.NecessaryRootFork

/-!
# Nonnecessary roots are contingent, given excluded middle (#2262)

Source-free and stipulative: nothing here is attributed to any author.

`DISAMB-NONNECESSARY-VS-CONTINGENT-ROOT` keeps two senses of the root horn apart:
NONNECESSARY_VERSUS_CONTINGENT_ROOT_1, a nonnecessary root (`NonnecessaryRootAt`,
`¬ NecessaryAt`, a negated universal), and NONNECESSARY_VERSUS_CONTINGENT_ROOT_2,
a contingent root (`ContingentRootAt`, an accessible world lacking it is
exhibited). Its resolution says the passage from the first to the second is made
only with excluded middle as a hypothesis (`contingentRootOfNonnecessary`).

This module states that passage as one proposition, so that it can be recorded
as the derived relation between the two senses:

* `NonnecessaryRootsContingent m w`: at `w`, if some actual root is nonnecessary,
  some actual root is contingent. It names both sense declarations.
* `universalImpliesExcludedMiddle`: the relation, asserted for every profile,
  implies `ExcludedMiddle`. So it has no proof without excluded middle (or
  something as strong) unless excluded middle has one; it is not a definitional
  consequence of the two senses. The converse direction (excluded middle gives
  the relation) is the registered result in
  `TruthCore.Results.Causality.NonnecessaryRootContingency`.

The converse passage, contingent to nonnecessary, needs no premise
(`NecessaryRootFork.nonnecessaryRootOfContingent`) and bridges nothing.
-/

@[expose] public section

namespace TruthCore.Causality.NonnecessaryRootContingency

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork
open TruthCore.German.Kant.CosmologicalInference (Ontic NecessaryAt ContingentAt)
open TruthCore.Logic (ExcludedMiddle)

variable {W B : Type}

/-- If some actual root at `w` is not necessary from `w`
(NONNECESSARY_VERSUS_CONTINGENT_ROOT_1), some actual root at `w` is contingent
at `w` (NONNECESSARY_VERSUS_CONTINGENT_ROOT_2): an accessible world lacking it
is exhibited. Relative to the profile's selected relation and frame. -/
def NonnecessaryRootsContingent (m : Profile W B) (w : W) : Prop :=
  NonnecessaryRootAt m w → ContingentRootAt m w

/-- The relation for every profile and world. -/
def UniversalNonnecessaryRootsContingent : Prop :=
  ∀ (W B : Type) (m : Profile W B) (w : W), NonnecessaryRootsContingent m w

/-- One candidate, existing at world `true` only, with no grounds. World `false`
is accessible from `true` exactly if `q`. Its one candidate is an actual root at
`true`; it is nonnecessary there exactly if `¬¬ q`, and contingent there exactly
if `q`. A logical model only. -/
def decidingProfile (q : Prop) : Profile Bool Unit where
  ontic := {
    frame := ⟨fun w v => w = true → (v = true ∨ q)⟩
    ExistsAt := fun w _ => w = true
    Causes := fun _ _ _ => False
  }
  concrete := fun _ => True  -- category-constant: intended (the model tests the modal passage only, not the concrete/abstract line)
  grounds := fun _ _ _ => False

theorem decidingRoot (q : Prop) : ActualRoot (decidingProfile q) true () :=
  ⟨⟨True.intro, rfl⟩, fun _ h => h.2.2⟩

/-- In the deciding profile, a contingent root at `true` gives `q`. -/
theorem decides_of_contingentRoot (q : Prop)
    (h : ContingentRootAt (decidingProfile q) true) : q := by
  obtain ⟨_, _, _, v, hacc, habs⟩ := h
  rcases hacc rfl with hv | hq
  · exact (habs hv).elim
  · exact hq

/-- In the deciding profile, `¬¬ q` gives a nonnecessary root at `true`. -/
theorem nonnecessaryRoot_of_notNot (q : Prop) (hnn : ¬¬ q) :
    NonnecessaryRootAt (decidingProfile q) true := by
  refine ⟨(), decidingRoot q, fun hnec => hnn fun hq => ?_⟩
  have : false = true := hnec false fun _ => Or.inr hq
  cases this

/-- The relation for every profile implies excluded middle: through
double-negation elimination at the deciding profile, then at `p ∨ ¬ p`. Lean
checks this with no classical axiom. -/
theorem universalImpliesExcludedMiddle :
    UniversalNonnecessaryRootsContingent → ExcludedMiddle := by
  intro h p
  have dne : ∀ q : Prop, ¬¬ q → q := fun q hnn =>
    decides_of_contingentRoot q
      (h Bool Unit (decidingProfile q) true (nonnecessaryRoot_of_notNot q hnn))
  exact dne _ fun hn => hn (Or.inr fun hp => hn (Or.inl hp))

end TruthCore.Causality.NonnecessaryRootContingency
