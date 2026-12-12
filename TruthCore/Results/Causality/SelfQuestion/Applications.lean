module

public import TruthCore.Results.Causality.SelfQuestion.Solution

/-! Worked applications of the registered results. All interpretations here
are local. In particular the name picks out the stipulated source and the
intellectual grade records some apprehension of a content. -/
@[expose] public section
namespace TruthCore.Results.Causality.SelfQuestion
open TruthCore.Causality.SelfQuestion
open TruthCore.Causality.SelfQuestion.Control
open TruthCore.Causality.IntentionalExemplarExtension.Control (rootProfile frame)
open TruthCore.Causality.WholePowerPerfection.WisdomSelfUnderstanding
open TruthCore.Case.Catholicism (GodExists GodHasIntellect)

def other : Set Content := {c | c.1 = false}
def oneSign : Set Content := {c | c.1 = false ∨ c.2 = true}

theorem controls :
    (¬ preserves ∅ none ∧ ¬ knows ∅ none) ∧
    (preserves other none ∧ has other none true () ∧
      ¬ Access own (has other none) () form (uptake other) ∧ ¬ knows other none) ∧
    (preserves oneSign none ∧ Access own (has oneSign none) () form (uptake oneSign) ∧
      ¬ Reversal own form (uptake oneSign) ∧ ¬ knows oneSign none) ∧
    (preserves Set.univ none ∧
      WisdomSelfCapacity own (has Set.univ none) () about correct (uptake Set.univ) ∧
      SelfCapacityExercisedOrPotent own about (uptake Set.univ) (uptake Set.univ) potency () ∧
      ¬ TrueSelfApprehensionGrounded own about correct (uptake Set.univ)
        (basis Set.univ none) ∧ ¬ knows Set.univ none) := by
  have t := tests.2.2.1
  have miss : ∀ S, ¬ knows S none := fun S h =>
    by cases ((t S none).2.2.mp h).2
  have ho := (sourceHas other none).mpr (.inl rfl)
  refine ⟨⟨?_, miss _⟩, ⟨(t _ _).2.1.mpr (.inl rfl), ho, ?_, miss _⟩,
    ⟨(t _ _).2.1.mpr (.inl (.inl rfl)), ?_, ?_, miss _⟩,
    ⟨(t _ _).2.1.mpr (.inl trivial), ?_, fun _ _ _ _ h => .inl h, ?_, miss _⟩⟩
  · intro h
    exact ((t _ _).2.1.mp h).elim id And.left
  · intro h
    obtain ⟨b, hb⟩ := h true rfl ho
    exact Bool.noConfusion (show true = false from hb)
  · rintro x (rfl : x = true) _
    exact ⟨true, .inr rfl⟩
  · intro h
    have hc : true = false ∨ false = true := h true rfl true (.inr rfl)
    exact hc.elim (by decide) (by decide)
  · exact capacity _ _ _ form _ _ _ Classical.em tests.1
      (fun x hx _ => by change x = true at hx; subst x; exact ⟨true, trivial⟩)
      (fun x hx _ _ => by change x = true at hx; subst x; trivial)
  · intro h
    have he := (h true (true, false) rfl rfl rfl trivial).2.2
    cases (he.resolve_left (by decide)).2

theorem joint :
    preserves Set.univ (some false) ∧ knows Set.univ (some false) ∧
    GodExists own ∧ GodHasIntellect own (fun x => ∃ c, uptake Set.univ x c) := by
  have h := tests.2.2.1 Set.univ (some false)
  have hp := h.2.1.mpr (.inl trivial)
  have hk : knows Set.univ (some false) := by
    refine roots frame rootProfile true (fun _ => False) q.essenceOf q.esseOf own
      (has Set.univ (some false)) TruthCore.Causality.SelfQuestion.Control.pure () about correct (uptake Set.univ)
      (uptake Set.univ) (basis Set.univ (some false)) potency () q participates
      frame.CausesIn ?_ ?_ h.1 hp trivial ?_ (fun _ _ _ _ t => .inl t) ?_
    · intro g hg
      obtain rfl := unique g hg
      rintro (hc | hn | ⟨_, _, hpr⟩)
      · exact hc
      · exact hn rfl
      · exact hpr
    · intro x hx
      cases x
      · exact (hx (.inr (.inl (by decide)))).elim
      · rfl
    · exact capacity _ _ _ form _ _ _ Classical.em tests.1
        (fun x hx _ => by change x = true at hx; subst x; exact ⟨true, trivial⟩)
        (fun x hx _ _ => by change x = true at hx; subst x; trivial)
    · rintro x ⟨y,b⟩ (rfl : x = true) (rfl : y = true) hc ha
      change b = false at hc
      subst b
      exact ⟨ha, rfl, .inr ⟨rfl, rfl⟩⟩
  refine ⟨hp, hk, ⟨true, rfl⟩, RootPerfectionIntellect.godHasIntellectFromRootPerfection
    frame rootProfile true potency own _ about correct (uptake Set.univ)
    (basis Set.univ (some false)) ?_ ((RootPerfectionIntellect.reachIff true).mpr rfl) hk ?_⟩
  · exact ⟨true, root, fun _ _ => Or.inl rfl, fun _ h => False.elim h, fun _ h => h⟩
  · rintro _ _ ⟨c, _, _, h, _⟩
    exact ⟨c, h⟩

end TruthCore.Results.Causality.SelfQuestion
