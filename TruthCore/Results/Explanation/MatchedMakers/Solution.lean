module

public import TruthCore.Explanation.MatchedMakers

@[expose] public section

namespace TruthCore.Results.Explanation.MatchedMakers

open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.TruthmakerTheories
open TruthCore.Explanation.StoppingPoints (NecessaryFact)
open TruthCore.German.Kant.CosmologicalInference
open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Explanation.MatchedMakers
open TruthCore.Causality.NecessarilyUnderived (ActualReflexive)

/-- Adapter to `NecessaryConcreteAt`: a world-immanent uniform maker of a fact,
every maker (the global `ConcreteMaker` policy) belonging to the constant extension
of the rigid predicate `C`, and self-access of the selected world give one concretum
that exists there and at every world accessible from it. The witness is the uniform
maker itself; of the policy only its concreteness is used. The grounding relation of
the profile is arbitrary and plays no role. -/
theorem necessaryConcrete {W B F : Type} (A : Arena W B F) (M : Making W B F)
    (C : B → Prop) (gr : W → B → B → Prop) (a : W) (d : F)
    (hImm : WorldImmanent A M) (hConc : ConcreteMaker M (fun _ x => C x))
    (hSelf : ActualReflexive A.ontic a) (hUni : UniformMaker A M a d) :
    NecessaryConcreteAt (Profile.mk A.ontic C gr) a := by
  obtain ⟨b, hb⟩ := hUni
  exact ⟨b, hConc a b d (hb a hSelf), hImm a b d (hb a hSelf),
    fun v hv => hImm v b d (hb v hv)⟩

private theorem not_ncAt_pruned (A : Arena Bool Cand MFact)
    (hEx : A.ontic.ExistsAt = prunedExists) (gr : Bool → Cand → Cand → Prop)
    (hTrue : A.ontic.frame.access false true) :
    ¬ NecessaryConcreteAt (profile A gr) false := by
  rintro ⟨x, hc, hx, hn⟩
  have ht : A.ontic.ExistsAt true x := hn true hTrue
  have hf : A.ontic.ExistsAt false x := hx
  rw [hEx] at ht hf
  cases x
  · exact Bool.noConfusion (ht : true = false)
  · exact Bool.noConfusion (hf : false = true)
  · exact hc
  · exact hf

/-- No single bearer makes `some` true at both worlds under `alternatingMaking`,
whatever the arena. -/
private theorem alternating_not_uniform (A : Arena Bool Cand MFact) (hAll : Access A false true)
    (hSelf : Access A false false) : ¬ UniformMaker A alternatingMaking false .some := by
  rintro ⟨x, hx⟩
  rcases (hx false hSelf).2 with ⟨rfl, -⟩ | ⟨-, h⟩
  · rcases (hx true hAll).2 with ⟨-, h⟩ | ⟨h, -⟩
    · cases h
    · cases h
  · cases h

private theorem sound_local (A : Arena Bool Cand MFact) (hA : A = full ∨ A = pruned) :
    Sound A alternatingMaking := by
  rcases hA with rfl | rfl <;>
  · refine ⟨?_, ?_⟩
    · rintro w x f ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact ⟨.a, trivial, rfl⟩
      · exact ⟨.b, trivial, rfl⟩
    · rintro w x f ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> rfl

private theorem covers_local (A : Arena Bool Cand MFact) :
    Covers A alternatingMaking (· = .some) := by
  rintro w f rfl _
  cases w
  · exact ⟨.a, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨.b, rfl, Or.inr ⟨rfl, rfl⟩⟩

private theorem necessitation_some (A : Arena Bool Cand MFact) (M : Making Bool Cand MFact)
    (hM : ∀ w x f, M w x f → f = .some) (hNec : ∀ v, A.holds v .some) :
    MakerNecessitation A M := by
  intro w x f hm v _ _
  rw [hM w x f hm]
  exact hNec v

private theorem full_some (v : Bool) : full.holds v .some :=
  ⟨.g, trivial, trivial⟩

private theorem pruned_some (v : Bool) : pruned.holds v .some := by
  cases v
  · exact ⟨.a, trivial, rfl⟩
  · exact ⟨.b, trivial, rfl⟩

/-- The matched comparison of local, uniform lawlike and uniform concrete makers of
one necessary concrete-existential fact, the two relocation results, and the four
adapter omission controls with a model of all adapter premises. No root premise is
discharged. -/
theorem matched : MatchedMap := by
  refine ⟨?r1, ?r2, ?shared, ?locAcc, ?lawAcc, ?concAcc, ?prn, ?dropU, ?dropC, ?dropI, ?dropS⟩
  case r1 =>
    intro W B F A M a d hTS hCov
    constructor
    · intro hL v hv
      obtain ⟨b, hb⟩ := hL v hv
      exact hTS v b d hb
    · intro hN v hv
      exact hCov v d rfl (hN v hv)
  case r2 =>
    intro W B F A M a b d hm hNec hb v hv
    exact hNec a b d hm v hv (hb v hv)
  case shared =>
    exact ⟨trivial, fun v _ => full_some v, fun _ => Iff.rfl⟩
  case locAcc =>
    refine ⟨⟨sound_local full (Or.inl rfl), covers_local full⟩,
      necessitation_some full alternatingMaking (fun _ _ _ h => h.1) full_some,
      fun v _ => ?_, ?_, ?_⟩
    · cases v
      · exact ⟨.a, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨.b, rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact alternating_not_uniform full trivial trivial
    · rintro x ⟨-, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ hn
      · exact Bool.noConfusion (hn true trivial)
      · exact Bool.noConfusion (hn false trivial)
  case lawAcc =>
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩,
      necessitation_some full lawMaking (fun _ _ _ h => h.1) full_some,
      ⟨.law, fun v _ => ⟨rfl, rfl⟩⟩, fun _ _ => trivial, ?_⟩
    · rintro w x f ⟨rfl, -⟩
      exact full_some w
    · rintro w x f ⟨-, rfl⟩
      trivial
    · rintro w f rfl _
      exact ⟨.law, rfl, rfl⟩
    · intro h
      exact h false .law .some ⟨rfl, rfl⟩
  case concAcc =>
    have hImm : WorldImmanent full concreteMaking := by
      rintro w x f ⟨-, rfl⟩
      trivial
    have hCM : ConcreteMaker concreteMaking (fun _ x => isConcrete x) := by
      rintro w x f ⟨-, rfl⟩
      trivial
    have hUni : UniformMaker full concreteMaking false .some := ⟨.g, fun _ _ => ⟨rfl, rfl⟩⟩
    refine ⟨⟨⟨?_, hImm⟩, ?_⟩,
      necessitation_some full concreteMaking (fun _ _ _ h => h.1) full_some,
      hUni, hCM, fun gr => necessaryConcrete full concreteMaking isConcrete gr false .some
        hImm hCM trivial hUni⟩
    · rintro w x f ⟨rfl, -⟩
      exact full_some w
    · rintro w f rfl _
      exact ⟨.g, rfl, rfl⟩
  case prn =>
    refine ⟨trivial, fun v _ => pruned_some v, fun _ => Iff.rfl,
      ⟨sound_local pruned (Or.inr rfl), covers_local pruned⟩,
      necessitation_some pruned alternatingMaking (fun _ _ _ h => h.1) pruned_some,
      ⟨⟨?_, ?_⟩, ?_⟩,
      necessitation_some pruned lawMaking (fun _ _ _ h => h.1) pruned_some,
      fun gr => not_ncAt_pruned pruned rfl gr trivial⟩
    · rintro w x f ⟨rfl, -⟩
      exact pruned_some w
    · rintro w x f ⟨-, rfl⟩
      trivial
    · rintro w f rfl _
      exact ⟨.law, rfl, rfl⟩
  case dropU =>
    refine ⟨(sound_local pruned (Or.inr rfl)).2, ?_, trivial, ?_⟩
    · rintro w x f ⟨-, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ <;> trivial
    · exact alternating_not_uniform pruned trivial trivial
  case dropC =>
    refine ⟨?_, ?_, trivial, ⟨.law, fun _ _ => ⟨rfl, rfl⟩⟩⟩
    · rintro w x f ⟨-, rfl⟩
      trivial
    · intro h
      exact h false .law .some ⟨rfl, rfl⟩
  case dropI =>
    refine ⟨?_, ?_, trivial, ⟨.g, fun _ _ => ⟨rfl, rfl⟩⟩⟩
    · intro h
      exact h false .g .some ⟨rfl, rfl⟩
    · rintro w x f ⟨-, rfl⟩
      trivial
  case dropS =>
    refine ⟨?_, ?_, ?_, ⟨.b, ?_⟩, fun gr => not_ncAt_pruned unseen rfl gr rfl⟩
    · rintro w x f ⟨-, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> rfl
    · rintro w x f ⟨-, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ <;> trivial
    · intro h
      exact Bool.noConfusion (h : false = true)
    · rintro v rfl
      exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

end TruthCore.Results.Explanation.MatchedMakers
