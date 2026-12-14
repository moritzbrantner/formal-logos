module

public import TruthCore.Explanation.BruteContingencyParity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Five tests of whether a brute foundation undermines itself

Analyst formulations, attribution deferred. The question is check 3 of the
method of investigation (`docs/method.md`) for the answer "some contingent
existence fact has no explanation, under a stated rule for which facts are
exempt" (`docs/notes/pilot-crux-1.md`). The sceptical argument against that
answer says: if an unexplained fact is possible, then for all I know my
evidence is itself unexplained, so observed regularity supports nothing.

Each section settles one named test as a derivation. None decides the question.
Together they reduce it to the premises named in the doc comments:

1. **Posterior bound.** With the likelihood of the evidence under "unexplained"
   left open, a low prior for "unexplained" does not bound its posterior. A
   bound on the likelihood does (`posterior_le_prior_of_likelihood_le`).
2. **Parity.** The same holds for "explained" when its likelihood is left open.
   The asymmetry between the two hypotheses is the one premise that an
   explainer fixes a likelihood and an unexplained fact does not.
3. **Clause consistency.** "The foundation is underived", "whatever begins
   depends on something" and "a first state begins" exclude a temporally first
   foundation. Any two of them do not.
4. **Safety.** A belief about the future is safe exactly when no nearby world
   with the same past diverges. That a divergent world is possible, which a
   brute foundation and a necessary source with non-necessitated output both
   grant, does not decide it. The premise that decides it is nearness.
5. **Defeat from symmetry.** Under the uniformity norm of the existing parity
   argument, an exemption granted to the foundation extends to any fact that
   agrees with it on the selecting feature. A demand for a reason for the
   evidence therefore needs the premise that the evidence differs from the
   foundation on that feature, and that premise does not by itself yield the
   demand.
-/

@[expose] public section

namespace TruthCore.Explanation.BruteFoundationTests

open TruthCore.Explanation.BruteContingencyParity
open TruthCore.Explanation.PSRStrength (Arena Contingent Explained basic everywhere)
open TruthCore.Explanation.PSRSelfApplication (BruteAt RestrictedPSR)

/-! ## 1. Posterior bound -/

/-- Posterior probability of the hypothesis "unexplained" on the evidence, by
Bayes' rule for two exclusive and exhaustive hypotheses: `δ` is the prior of
"unexplained", `ℓ` the likelihood of the evidence under it, and `ε` the
likelihood of the evidence under "explained". -/
noncomputable def posterior (δ ε ℓ : ℝ) : ℝ := δ * ℓ / (δ * ℓ + (1 - δ) * ε)

/-- If the evidence is impossible under "unexplained", its posterior is zero. -/
theorem posterior_zero (δ ε : ℝ) : posterior δ ε 0 = 0 := by simp [posterior]

/-- If the evidence is certain under "unexplained", its posterior is
`δ / (δ + (1 - δ) ε)`. -/
theorem posterior_one (δ ε : ℝ) : posterior δ ε 1 = δ / (δ + (1 - δ) * ε) := by
  simp [posterior]

/-- With the likelihood under "unexplained" anywhere between 0 and 1, the
posterior is at most the value it takes at likelihood 1. -/
theorem posterior_le_top {δ ε ℓ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) : posterior δ ε ℓ ≤ posterior δ ε 1 := by
  have hc : 0 < (1 - δ) * ε := mul_pos (by linarith) hε
  have hp : 0 ≤ δ * ℓ := mul_nonneg hδ.le hℓ0
  have h1 : 0 < δ * ℓ + (1 - δ) * ε := by linarith
  have h2 : 0 < δ * 1 + (1 - δ) * ε := by linarith
  have hprod : δ * ℓ * ((1 - δ) * ε) ≤ δ * ((1 - δ) * ε) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ.le hℓ1) hc.le
  unfold posterior
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- Test 1. A low prior alone gives no bound: however small the prior of
"unexplained" and however close to 1 the target, some likelihood of the
evidence under "explained" puts the posterior of "unexplained" above the
target, when the likelihood under "unexplained" is left free to be 1. -/
theorem low_prior_gives_no_bound {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (ht : t < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ t < posterior δ ε 1 := by
  obtain ⟨s, hs0, hs1, hts⟩ : ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ t ≤ s :=
    ⟨max t 0, le_max_right _ _, max_lt ht one_pos, le_max_left _ _⟩
  have h1s : 0 < 1 - s := by linarith
  have hε : 0 < δ * (1 - s) / 2 := by positivity
  have hD : 0 < δ + (1 - δ) * (δ * (1 - s) / 2) := by
    have : 0 < (1 - δ) * (δ * (1 - s) / 2) := mul_pos (by linarith) hε
    linarith
  refine ⟨δ * (1 - s) / 2, hε, by nlinarith, ?_⟩
  rw [posterior_one, lt_div_iff₀ hD]
  have key : s * (1 + (1 - δ) * (1 - s) / 2) < 1 := by
    nlinarith [mul_pos h1s (by linarith : (0 : ℝ) < 2 - s),
      mul_nonneg (mul_nonneg hs0 h1s.le) hδ.le]
  calc t * (δ + (1 - δ) * (δ * (1 - s) / 2))
      ≤ s * (δ + (1 - δ) * (δ * (1 - s) / 2)) := mul_le_mul_of_nonneg_right hts hD.le
    _ = δ * (s * (1 + (1 - δ) * (1 - s) / 2)) := by ring
    _ < δ * 1 := mul_lt_mul_of_pos_left key hδ
    _ = δ := mul_one δ

/-- The premise that restores a bound: if the evidence is no more likely under
"unexplained" than under "explained", the posterior of "unexplained" does not
exceed its prior. -/
theorem posterior_le_prior_of_likelihood_le {δ ε ℓ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε) (hℓ0 : 0 ≤ ℓ) (h : ℓ ≤ ε) : posterior δ ε ℓ ≤ δ := by
  have hc : 0 < (1 - δ) * ε := mul_pos (by linarith) hε
  have hp : 0 ≤ δ * ℓ := mul_nonneg hδ.le hℓ0
  have hD : 0 < δ * ℓ + (1 - δ) * ε := by linarith
  have h3 : (1 - δ) * ℓ ≤ (1 - δ) * ε := mul_le_mul_of_nonneg_left h (by linarith)
  unfold posterior
  rw [div_le_iff₀ hD]
  nlinarith [mul_nonneg hδ.le (sub_nonneg.2 h3)]

/-! ## 2. Parity -/

/-- The two posteriors are complementary: the posterior of "explained" is the
same function with the priors and the likelihoods exchanged. -/
theorem posterior_swap {δ ε ℓ : ℝ} (hD : δ * ℓ + (1 - δ) * ε ≠ 0) :
    posterior δ ε ℓ + posterior (1 - δ) ℓ ε = 1 := by
  have h2 : (1 - δ) * ε + (1 - (1 - δ)) * ℓ = δ * ℓ + (1 - δ) * ε := by ring
  unfold posterior
  rw [h2, ← add_div, div_self hD]

/-- Test 2. The same absence of a bound holds for "explained" when its
likelihood is the one left open: however small the prior `1 - δ` of
"explained", some likelihood under "unexplained" puts the posterior of
"explained" above any target below 1. -/
theorem explained_unspecified_no_bound {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (ht : t < 1) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ 1 ∧ t < posterior (1 - δ) ℓ 1 :=
  low_prior_gives_no_bound (by linarith) (by linarith) ht

/-! ## 3. Clause consistency -/

section Clauses

variable {T : Type}

/-- `x` depends on nothing. -/
def Underived (DependsOn : T → T → Prop) (x : T) : Prop := ¬ ∃ y, DependsOn x y

/-- Whatever begins depends on something. -/
def BeginnersDepend (Begins : T → Prop) (DependsOn : T → T → Prop) : Prop :=
  ∀ x, Begins x → ∃ y, DependsOn x y

/-- Whatever is temporally first begins. -/
def FirstStatesBegin (First Begins : T → Prop) : Prop := ∀ x, First x → Begins x

/-- Test 3. The three clauses together exclude a temporally first foundation. -/
theorem clauses_exclude_first_foundation {First Begins : T → Prop}
    {DependsOn : T → T → Prop} {f : T} (h1 : Underived DependsOn f)
    (h2 : BeginnersDepend Begins DependsOn) (h3 : FirstStatesBegin First Begins) :
    ¬ First f := fun hf => h1 (h2 f (h3 f hf))

/-- Without the third clause the first two allow a temporally first, underived
foundation. -/
theorem two_clauses_allow_first_foundation :
    ∃ (First Begins : Unit → Prop) (DependsOn : Unit → Unit → Prop),
      Underived DependsOn () ∧ BeginnersDepend Begins DependsOn ∧ First () :=
  ⟨fun _ => True, fun _ => False, fun _ _ => False, fun ⟨_, h⟩ => h,
    fun _ h => h.elim, trivial⟩

/-- The three clauses are jointly consistent: an underived foundation that is
not temporally first satisfies them. -/
theorem three_clauses_consistent :
    ∃ (First Begins : Unit → Prop) (DependsOn : Unit → Unit → Prop),
      Underived DependsOn () ∧ BeginnersDepend Begins DependsOn ∧
        FirstStatesBegin First Begins ∧ ¬ First () :=
  ⟨fun _ => False, fun _ => False, fun _ _ => False, fun ⟨_, h⟩ => h,
    fun _ h => h.elim, fun _ h => h.elim, fun h => h⟩

end Clauses

/-! ## 4. Safety -/

/-- A believer's situation: the worlds, which of them are near the actual one,
which share its past, and in which the believed proposition about the future
is true. -/
structure Scenario where
  World : Type
  Near : World → Prop
  SamePast : World → Prop
  Future : World → Prop

/-- The belief is safe: it is true at every nearby world with the same past. -/
def Safe (S : Scenario) : Prop := ∀ w, S.Near w → S.SamePast w → S.Future w

/-- `w` diverges: it shares the past and the believed proposition is false there. -/
def Diverges (S : Scenario) (w : S.World) : Prop := S.SamePast w ∧ ¬ S.Future w

/-- The premise the safety argument turns on: some divergent world is near. -/
def NearDivergence (S : Scenario) : Prop := ∃ w, S.Near w ∧ Diverges S w

/-- Safety fails exactly when a divergent world is near. -/
theorem safe_iff_no_near_divergence (S : Scenario) : Safe S ↔ ¬ NearDivergence S :=
  ⟨fun h ⟨w, hn, hp, hf⟩ => hf (h w hn hp),
    fun h w hn hp => Classical.byContradiction fun hf => h ⟨w, hn, hp, hf⟩⟩

/-- Test 4. That a divergent world is possible does not decide safety. In one
scenario a divergent world exists and the belief is safe; in another a
divergent world exists and it is not. The two differ only in whether the
divergent world is near. A brute foundation and a necessary source whose output
is not necessitated both grant the possible divergent world, so an asymmetry
between them on safety needs a premise about nearness. -/
theorem possible_divergence_does_not_decide_safety :
    (∃ S : Scenario, (∃ w, Diverges S w) ∧ Safe S) ∧
      (∃ S : Scenario, (∃ w, Diverges S w) ∧ ¬ Safe S) :=
  ⟨⟨⟨Unit, fun _ => False, fun _ => True, fun _ => False⟩,
      ⟨(), trivial, fun h => h⟩, fun _ h => h.elim⟩,
    ⟨⟨Unit, fun _ => True, fun _ => True, fun _ => False⟩,
      ⟨(), trivial, fun h => h⟩, fun h => h () trivial trivial⟩⟩

/-! ## 5. Defeat from symmetry -/

section Symmetry

variable {W B F : Type}

/-- Test 5, first half. Under the uniformity norm of the parity argument, a
stance that requires no reason why `x` obtains requires none for any fact `e`
that agrees with `x` on the selecting feature `k`: the exemption extends to the
evidence unless the evidence differs from the exempt fact on `k`. -/
theorem exemption_extends (S : WhyStance F) (k : F → Prop) (x e : F)
    (hUniform : FeatureUniform S k) (hExempt : ¬ RequiresWhyFor S x)
    (hShare : ShareFeature k e x) : ¬ RequiresWhyFor S e :=
  fun h => hExempt (hUniform e x hShare h)

/-- So a uniform stance that exempts `x` and requires a reason for the evidence
`e` is committed to the applicability premise: `e` differs from `x` on `k`. -/
theorem demand_needs_applicability (S : WhyStance F) (k : F → Prop) (x e : F)
    (hUniform : FeatureUniform S k) (hExempt : ¬ RequiresWhyFor S x)
    (hReq : RequiresWhyFor S e) : ¬ ShareFeature k e x :=
  fun hShare => exemption_extends S k x e hUniform hExempt hShare hReq

/-- Test 5, second half. The applicability premise does not by itself yield the
demand: a uniform stance may exempt `x`, have `e` differ from `x` on `k`, and
still require no reason for `e`. -/
theorem applicability_does_not_yield_demand :
    ∃ (S : WhyStance Bool) (k : Bool → Prop),
      FeatureUniform S k ∧ ¬ RequiresWhyFor S false ∧ ¬ ShareFeature k true false ∧
        ¬ RequiresWhyFor S true :=
  ⟨⟨⟨fun _ => True, fun _ => False, fun _ => False⟩, fun _ => False⟩,
    fun b => b = true, fun _ _ _ h => h, fun h => h,
    fun h => Bool.noConfusion (h.mp rfl), fun h => h⟩

/-- The ontic side. A principle of sufficient reason restricted to a domain `D`
gives a reason for the evidence `e` when `e` is in `D` and contingent. -/
theorem restricted_psr_explains_evidence (A : Arena W B F) (w : W) (D : F → Prop)
    (e : F) (hPSR : RestrictedPSR A w D) (hApplies : D e) (hCont : Contingent A w e) :
    Explained A w e := hPSR e hApplies hCont

/-- Without the premise that `e` is in `D`, the restricted principle allows the
evidence to be a brute contingent truth. -/
theorem restricted_psr_allows_brute_evidence :
    ∃ (A : Arena Bool Empty Unit) (w : Bool) (D : Unit → Prop) (e : Unit),
      RestrictedPSR A w D ∧ BruteAt A w e :=
  ⟨basic everywhere (fun w _ => w = true) (fun _ _ _ => False) (fun _ _ => False),
    true, fun _ => False, (), fun _ h => h.elim,
    ⟨⟨rfl, false, trivial, fun h => Bool.noConfusion h⟩, fun ⟨_, h⟩ => h⟩⟩

end Symmetry

end TruthCore.Explanation.BruteFoundationTests
