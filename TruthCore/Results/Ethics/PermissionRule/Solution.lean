module

public import TruthCore.Ethics.PermissionRule

/-! The classical permission rule on Rowe's signature: what it needs to give
Rowe's permission constraint (analyst formulation; attribution deferred). -/

@[expose] public section

namespace TruthCore.Results.Ethics.PermissionRule
open TruthCore.English.Rowe TruthCore.Ethics.TrolleyRowe TruthCore.Ethics.PermissionRule

/-- The event-level classical rule, with the dependence bridge and the strict
outweighing bridge, gives Rowe's simplified permission constraint: the good drawn
from a permitted suffering is a cost of preventing it and strictly greater. -/
theorem classicalRuleYieldsPermissionConstraint (s : Sig) (F : ClassicalFrame s)
    (hR : ClassicalPermissionRule s F) (hD : DrawnGoodDependence s F)
    (hO : DrawnGoodOutweighs s F) : PermissionConstraintReading s := by
  intro b e _ hG hOcc hI hC
  obtain ⟨y, r, _, hDraw⟩ := hR b e hG hI ⟨hOcc, hC⟩
  exact ⟨F.goodOutcome y r, hD b e y r hG hI ⟨hOcc, hC⟩ hDraw,
    Or.inl (hO b e y r hG hI ⟨hOcc, hC⟩ hDraw)⟩

/-- With the weaker outweighing-or-balancing bridge the same rule gives Rowe's
refined (balance-neutral) permission constraint. -/
theorem classicalRuleYieldsRefinedConstraint (s : Sig) (F : ClassicalFrame s)
    (BN : s.Outcome → s.Event → Prop)
    (hR : ClassicalPermissionRule s F) (hD : DrawnGoodDependence s F)
    (hO : DrawnGoodOutweighsOrBalances s F BN) :
    RefinedPermissionConstraintReading s BN := by
  intro b e _ hG hOcc hI hC
  obtain ⟨y, r, _, hDraw⟩ := hR b e hG hI ⟨hOcc, hC⟩
  exact ⟨F.goodOutcome y r, hD b e y r hG hI ⟨hOcc, hC⟩ hDraw,
    Or.inl (hO b e y r hG hI ⟨hOcc, hC⟩ hDraw)⟩

/-- Strict outweighing gives outweighing-or-balancing, for any balance relation. -/
theorem outweighsGivesOrBalances (s : Sig) (F : ClassicalFrame s)
    (BN : s.Outcome → s.Event → Prop) (hO : DrawnGoodOutweighs s F) :
    DrawnGoodOutweighsOrBalances s F BN :=
  fun g e y r hg hi hp h => Or.inl (hO g e y r hg hi hp h)

/-- The justifying rule (FOR_SAKE_2) gives the rule (FOR_SAKE_1). -/
theorem justifyingGivesRule (s : Sig) (F : ClassicalFrame s)
    (hJ : JustifyingPermissionRule s F) : ClassicalPermissionRule s F := by
  intro g e hg he hp
  obtain ⟨y, r, hy, ⟨hd, _⟩, _⟩ := hJ g e hg he hp
  exact ⟨y, r, hy, hd⟩

theorem linked_noDraw : LinkedOntologicalGoodness _ noDrawFrame :=
  ⟨⟨fun _ hg => ⟨Or.inl rfl, fun _ _ _ _ => hg⟩,
    fun _ hg _ _ => ⟨.life, Or.inl rfl, hg, rfl⟩⟩, fun _ _ => rfl⟩

theorem controls : PermissionRuleControls := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1) nonvacuity
  · refine ⟨?_, ?_, ?_, ?_, ⟨.god, rfl, rfl, rfl⟩, ?_, show Who.fawn ≠ Who.lion by decide⟩
    · intro g e hg he _
      exact ⟨.lion, .strength, Or.inr ⟨rfl, rfl⟩, hg, he, rfl, rfl⟩
    · rintro g e y r _ _ _ ⟨_, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro g e y r _ _ _ ⟨_, rfl, rfl, rfl⟩
      rfl
    · exact ⟨⟨fun _ hg => ⟨Or.inl rfl, fun _ _ _ _ => hg⟩,
        fun _ hg _ _ => ⟨.life, Or.inl rfl, hg, rfl⟩⟩, fun _ _ => rfl⟩
    · intro b e _ _ he _ _
      exact ⟨.lionFed, ⟨he, rfl⟩, Or.inl rfl⟩
  -- (2) without outweighing
  · refine ⟨?_, ⟨⟨fun _ hg => ⟨Or.inl rfl, fun _ _ _ _ => hg⟩,
        fun _ hg _ _ => ⟨.life, Or.inl rfl, hg, rfl⟩⟩, fun _ _ => rfl⟩, ?_, ?_, ⟨.god, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
    · intro g e hg he _
      exact ⟨.lion, .strength, Or.inr ⟨rfl, rfl⟩, hg, he, rfl, rfl⟩
    · rintro g e y r _ _ _ ⟨_, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · intro h
      exact h .god .burn .lion .strength rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
    · intro h
      obtain ⟨_, _, hc⟩ := h .god .burn rfl rfl rfl rfl rfl
      rcases hc with hc | hc <;> exact hc
    · refine ⟨.burn, rfl, rfl, fun b hb _ => ⟨hb, ?_⟩⟩
      rintro ⟨_, _, hc | hc⟩ <;> exact hc
    · intro h
      obtain ⟨_, _, _, _, hg⟩ := h .god .burn rfl rfl ⟨rfl, rfl⟩
      exact hg
  -- (3) without dependence
  · refine ⟨?_, ⟨⟨fun _ hg => ⟨Or.inl rfl, fun _ _ _ _ => hg⟩,
        fun _ hg _ _ => ⟨.life, Or.inl rfl, hg, rfl⟩⟩, fun _ _ => rfl⟩, ?_, ?_, ?_⟩
    · intro g e hg he _
      exact ⟨.lion, .strength, Or.inr ⟨rfl, rfl⟩, hg, he, rfl, rfl⟩
    · intro h
      exact h .god .burn .lion .strength rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
    · rintro g e y r _ _ _ ⟨_, rfl, rfl, rfl⟩
      rfl
    · intro h
      obtain ⟨_, hc, _⟩ := h .god .burn rfl rfl rfl rfl rfl
      exact hc
  -- (4) without the rule
  · refine ⟨linked_noDraw, ?_, ⟨.god, rfl, rfl, rfl⟩, ?_⟩
    · intro h
      obtain ⟨_, _, _, hd⟩ := h .god .burn rfl rfl ⟨rfl, rfl⟩
      exact hd
    · intro h
      obtain ⟨_, hc, _⟩ := h .god .burn rfl rfl rfl rfl rfl
      exact hc
  -- (5) non-restatement
  · refine ⟨?_, ?_, ?_⟩
    · intro b e _ _ he _ _
      exact ⟨.nothing, ⟨he, rfl⟩, Or.inr rfl⟩
    · intro b e _ _ he _ _
      exact ⟨.nothing, ⟨he, rfl⟩, Or.inr rfl⟩
    · rintro draws go ⟨hR, hO⟩
      obtain ⟨y, r, _, hd⟩ := hR .god .burn rfl rfl ⟨rfl, rfl⟩
      rcases hO .god .burn y r rfl rfl ⟨rfl, rfl⟩ hd with h | h <;> exact h
  -- (6) rule, bridges and the justifying rule
  · intro s F
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hR, hD, hO⟩ g e hg he hp
      obtain ⟨y, r, hy, hd⟩ := hR g e hg he hp
      exact ⟨y, r, hy, ⟨hd, hD g e y r hg he hp hd⟩, hO g e y r hg he hp hd⟩
    · exact justifyingGivesRule s F
    · intro hJ b e _ hG hOcc hI hC
      obtain ⟨y, r, _, ⟨_, hc⟩, hg⟩ := hJ b e hG hI ⟨hOcc, hC⟩
      exact ⟨_, hc, Or.inl hg⟩
  -- (7) event-level versus per-subject reading
  · refine ⟨?_, ?_, ?_⟩
    · intro s F hR g x hg ⟨e, hx, he, hp⟩
      obtain ⟨y, r, hy, hd⟩ := hR g e hg he (hp g hg)
      exact ⟨y, r, hy, e, hx, hd⟩
    · rintro g x hg ⟨e, hx, _, _⟩
      exact ⟨.lion, .strength, Or.inr ⟨rfl, rfl⟩, .burn, hx, hg, rfl, rfl, rfl⟩
    · intro h
      obtain ⟨_, _, _, _, he, _⟩ := h .god .burn2 rfl trivial ⟨trivial, rfl⟩
      exact absurd he (by decide)
  -- (8) collective reading versus event-level rule
  · refine ⟨?_, ?_⟩
    · intro _ _ _ _
      exact ⟨.lion, .strength, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩
    · intro h
      obtain ⟨_, _, _, hd⟩ := h .god .burn rfl rfl ⟨rfl, rfl⟩
      exact hd
  -- (9) balance-neutral drawn goods
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g e hg he _
      exact ⟨.lion, .strength, Or.inr ⟨rfl, rfl⟩, hg, he, rfl, rfl⟩
    · rintro g e y r _ _ _ ⟨_, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro g e y r _ _ _ ⟨_, rfl, rfl, rfl⟩
      exact Or.inr rfl
    · intro h
      exact h .god .burn .lion .strength rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
    · intro b e _ _ he _ _
      exact ⟨.lionFed, ⟨he, rfl⟩, Or.inl (Or.inr rfl)⟩
    · intro h
      obtain ⟨_, _, hc⟩ := h .god .burn rfl rfl rfl rfl rfl
      rcases hc with hc | hc <;> exact hc

  -- (10) relocation shape (probe r1_bundle_iff)
  · intro s subj o0
    constructor
    · rintro ⟨F, _, hR, hD, hO⟩ g e hG hI hP
      obtain ⟨y, r, _, h⟩ := hR g e hG hI hP
      exact ⟨F.goodOutcome y r, hD g e y r hG hI hP h, hO g e y r hG hI hP h⟩
    · intro h
      refine ⟨ClassicalFrame.mk s.Outcome (fun _ _ => True) (fun _ _ => True)
        (fun _ _ _ => True) (fun _ _ _ => True) o0 subj
        (fun g e _ o => s.Cost g e o ∧ s.GreaterGood o e) (fun _ o => o), rfl, ?_, ?_, ?_⟩
      · intro g e hG hI hP
        obtain ⟨o, hc, hg⟩ := h g e hG hI hP
        exact ⟨g, o, trivial, hc, hg⟩
      · intro g e y r _ _ _ hd; exact hd.1
      · intro g e y r _ _ _ hd; exact hd.2

end TruthCore.Results.Ethics.PermissionRule
