module

public import TruthCore.Explanation.ValueSelection.Maxima
public import TruthCore.Results.Explanation.ValueSelection.Solution
public import TruthCore.Logic.CogitoConcrete
public import TruthCore.Ontology.ConcreteAbstract

@[expose] public section

namespace TruthCore.Results.Explanation.ValueSelection.Maxima
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ValueSelection
open TruthCore.Explanation.ValueSelection.Maxima
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Ontology.ConcreteAbstract (HasEsseInRe)

private theorem uniqueMaximum {W B X : Type} (V : ValueAccount W B X)
    (hL : EqualLowerSets V) (hP : PermissiveLaw V) (hX : ExclusiveRealization V)
    (hI : InvariantRealization V) (w : W) (x y : X)
    (hx : V.realized w x) (hy : Undominated V y) : x = y := by
  classical
  obtain ⟨hm, fixed⟩ := (selectionCertificate.1 W B X V hP hX hI).1 w x hx
  -- Outgoing comparisons agree by hypothesis, incoming ones are all false.
  have swapLeft (a b : X) : V.better (Equiv.swap x y a) b ↔ V.better a b := by
    rw [Equiv.swap_apply_def]
    split
    · subst a
      exact hL y x hy hm b
    split
    · subst a
      exact hL x y hm hy b
    rfl
  have swapRight (a b : X) : V.better a (Equiv.swap x y b) ↔ V.better a b := by
    rw [Equiv.swap_apply_def]
    split
    · subst b
      exact iff_of_false (hy a) (hm a)
    split
    · subst b
      exact iff_of_false (hm a) (hy a)
    rfl
  let σ : V.better ≃r V.better :=
    ⟨Equiv.swap x y, by intro a b; exact (swapLeft a _).trans (swapRight a b)⟩
  exact (fixed σ).symm.trans (Equiv.swap_apply_left x y)

theorem sharedMemberOfEqualLowerSets {W B X R : Type} (V : ValueAccount W B X)
    (InAct : B → R → Prop) (esse : R) (w : W)
    (hL : EqualLowerSets V) (hP : PermissiveLaw V) (hX : ExclusiveRealization V)
    (hI : InvariantRealization V) (hT : ExistenceThroughRealization V)
    (hB : InhabitedConcreteAt V.ontic (HasEsseInRe InAct esse) w) :
    SharedMember V (HasEsseInRe InAct esse) := by
  obtain ⟨b, hb, he⟩ := hB
  obtain ⟨x, hx, member⟩ := (hT w b).mp he
  refine ⟨b, hb, fun y hy => ?_⟩
  rw [← uniqueMaximum V hL hP hX hI w x y hx hy.1]
  exact member

private theorem agreement {W B X : Type} (V : ValueAccount W B X)
    (negTrans : ∀ x y z, V.better x z → V.better x y ∨ V.better y z) : EqualLowerSets V :=
  fun x y hx hy z =>
    ⟨fun h => (negTrans x y z h).resolve_left (hy x),
     fun h => (negTrans y x z h).resolve_left (hx y)⟩

open TruthCore.Explanation.ValueSelection.Example
open TruthCore.Causality.SelectionScope (Outcome)
open TruthCore.Causality.GoodFavouring.Model (better fits fitOrder)

theorem maximaCertificate : MaximaCertificate := by
  refine ⟨fun _ _ _ V => agreement V, ?_, ?_, ?_, ?_⟩
  · intro W B X R _ V score hr
    apply agreement
    intro x y z h
    rcases lt_or_ge (score y) (score x) with hlt | hge
    · exact Or.inl ((hr x y).mpr hlt)
    · exact Or.inr ((hr y z).mpr (lt_of_lt_of_le ((hr x z).mp h) hge))
  · intro W B X V hL hP hX hI
    have hu := uniqueMaximum V hL hP hX hI
    refine ⟨hu, ?_⟩
    intro hT
    have persist : ∀ w v b, V.ontic.ExistsAt w b → V.ontic.ExistsAt v b := by
      intro w v b hb
      obtain ⟨x, hx, hxb⟩ := (hT w b).mp hb
      obtain ⟨y, hy⟩ := (hP v).1
      exact (hT v b).mpr ⟨y, hy, hu w x y hx ((hP v).2 y hy) ▸ hxb⟩
    have noCont : ∀ w b, ¬ TruthCore.German.Kant.CosmologicalInference.ContingentAt V.ontic w b :=
      fun w b ⟨he, v, _, hn⟩ => hn (persist w v b he)
    exact ⟨persist, noCont, fun _ w ⟨_, _, ⟨b, hc, he⟩, h⟩ => noCont w b (h b hc he)⟩
  · have c := selectionCertificate.2
    obtain ⟨_, _, _, _, _, ex, bare, _⟩ := c.2.2.1 isolatedD (Or.inr rfl)
    refine ⟨?_, bare, ex, c.2.2.2.1.1⟩
    intro h
    have hcd := h .c .d (by simp [Undominated, changing, isolatedD])
      (by simp [Undominated, changing, isolatedD]) .z
    simp [changing, isolatedD] at hcd
  · let V := constantC (better .cBetter)
    have hc : Undominated V .c := by
      intro x
      cases x <;> simp [V, constantC, better, fitOrder, fits]
    have unique : ∀ x, Undominated V x → x = .c := by
      intro x hx
      have := hx .c
      cases x <;> simp_all [V, constantC, better, fitOrder, fits]
    refine ⟨?_, ?_, fun _ _ _ a b => a.trans b.symm, ?_, ?_, rfl, by intro h; contradiction⟩
    · intro x y hx hy other
      rw [unique x hx, unique y hy]
    · intro w
      refine ⟨⟨.c, rfl⟩, ?_⟩
      rintro _ rfl
      exact hc
    · rintro w σ x rfl
      exact unique _ (fun y hy => hc (σ.symm y) (σ.symm_apply_rel.mpr hy))
    · exact fun _ _ => ⟨fun h => ⟨.c, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩

/-- Worked application to the producer route. The value account and the
fact arena use the original profile's very same existence and access data. -/
theorem excludesProducerInput {W B X F : Type}
    (m : TruthCore.Causality.BruteFoundationBoundary.Profile W B)
    (rank : X → X → Prop) (realized : W → X → Prop) (members : X → B → Prop)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W) :
    let V : ValueAccount W B X := ⟨m.ontic, rank, realized, members⟩
    EqualLowerSets V → PermissiveLaw V → ExclusiveRealization V →
    InvariantRealization V → ExistenceThroughRealization V →
    TruthCore.Explanation.PSRStrength.Coherent (arenaOn m holds exist explains) →
    ¬ SomeContingentExistenceAt (arenaOn m holds exist explains) w := by
  intro V hL hP hX hI hT coherent contingent
  obtain ⟨b, hb, v, _, absent⟩ := contingent
  have persist := ((maximaCertificate.2.2.1 W B X V hL hP hX hI).2 hT).1
  exact absent ((coherent v b).mpr (persist w v b ((coherent w b).mp hb)))

end TruthCore.Results.Explanation.ValueSelection.Maxima
