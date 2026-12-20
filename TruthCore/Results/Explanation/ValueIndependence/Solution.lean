module

public import TruthCore.Explanation.ValueIndependence
public import TruthCore.Results.Explanation.AbstractValueFoundation.Solution
public import TruthCore.Results.Causality.AxiarchicFoundation.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.ValueIndependence

open TruthCore.Explanation.ValueIndependence
open TruthCore.Explanation.ValueIndependence.Control
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.PSRStrength (Arena)
open TruthCore.Causality.GoodFavouring (Profile)
open TruthCore.Causality.AxiarchicFoundation (NoIndependentStandIn)

theorem noIndependentStandInOfUnderived {W B F D S X C : Type}
    (A : Arena W B F) (w : W) (a : B)
    (Has : B → D → Prop) (favours : Profile S X → D) (fact : B → Profile S X → F)
    (Present : S → X → Prop) (stand : B → X → C) (Contains Produces : B → C → Prop)
    (hU : UnderivedInclusivelyAt A w a)
    (hB : SoleFavouringBearer Has favours a)
    (hG : IndependentItemRequiresReason A w Has favours fact Present stand Contains Produces)
    (hT : FavouringReasonsExplainExistence A w a Has favours fact) :
    NoIndependentStandIn Has favours Present stand Contains Produces := by
  intro b φ s x hφ hx hi
  obtain rfl := hB b φ hφ
  obtain ⟨r, hr, h⟩ := hG b φ s x hφ hx hi
  exact AbstractValueFoundation.valueFoundationProfile.2.2.2.2.2.2.1
    W B F A w b r (hT φ r hφ hr h) hr hU

/-- The selected individual alone needs no restriction on other bearers. -/
theorem atSelectedBearer {W B F D S X C : Type}
    (A : Arena W B F) (w : W) (a : B)
    (Has : B → D → Prop) (favours : Profile S X → D) (fact : B → Profile S X → F)
    (Present : S → X → Prop) (stand : B → X → C) (Contains Produces : B → C → Prop)
    (hU : UnderivedInclusivelyAt A w a)
    (hG : IndependentItemRequiresReason A w Has favours fact Present stand Contains Produces)
    (hT : FavouringReasonsExplainExistence A w a Has favours fact) :
    NoIndependentStandIn (fun b d => b = a ∧ Has b d) favours Present stand Contains Produces := by
  exact noIndependentStandInOfUnderived A w a (fun b d => b = a ∧ Has b d) favours fact
    Present stand Contains Produces hU (fun _ _ h => h.1)
    (fun b φ s x h => hG b φ s x h.2) (fun φ r h => hT φ r h.2)

/-- At the level of facts, identity suffices for transfer. This does not
identify facts by equality of their extensions. -/
theorem transferOfIdentity {W B F D S X : Type}
    (A : Arena W B F) (w : W) (a : B)
    (Has : B → D → Prop) (favours : Profile S X → D) (fact : B → Profile S X → F)
    (h : ∀ φ, Has a (favours φ) → fact a φ = A.exist a) :
    FavouringReasonsExplainExistence A w a Has favours fact := by
  intro φ r hφ _ hr
  rw [h φ hφ] at hr
  exact hr

open TruthCore.Causality.SelectionScope (Outcome)
open TruthCore.Causality.GoodFavouring.Model (better fits fitOrder)
open TruthCore.Causality.ImpersonalFoundationJoint.Control (hasSrc personalSrc favTok)
open TruthCore.Causality.AxiarchicFoundation.Control (Item)
open TruthCore.Explanation.PSRStrength (ContingentPSR)
open TruthCore.Explanation.AbstractValueFoundation.Control (rootCauses)

private theorem law : PermissiveLaw account := by
  intro w
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro x rfl y
  cases w <;> simp [account, TruthCore.Explanation.ValueSelection.Example.changing, better, fitOrder, fits]

private theorem members : ExistenceThroughRealization account := by
  intro w b
  change (_ = true ∨ w = false) ↔ ∃ x, x = (if w then Outcome.d else .c) ∧ _
  cases w <;> simp [account]

private theorem common : ∀ x, Undominated account x → account.inhabits x true := by
  intro x h
  cases x with
  | c => exact trivial
  | d => exact rfl
  | z | none => exact (h .c ⟨rfl, rfl⟩).elim

private theorem has : hasSrc personalSrc true (favTok better) := by
  simp [hasSrc, personalSrc, favTok]

private theorem sound (e f : Bool) : FactiveWellFoundedAt (arena e f) false := by
  let rank : Fact → Nat
    | .law => 0
    | .ex true | .favouring => 1
    | .act => 2
    | .ex false => 3
  refine ⟨?_, AbstractValueFoundation.Control.wf_of_rank _ rank ?_⟩
  · rintro w r t (⟨rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact ⟨law, Or.inl rfl⟩
    · exact ⟨law, has⟩
    · exact ⟨Or.inl rfl, rfl⟩
    · exact ⟨rfl, Or.inr rfl⟩
  · rintro r t (⟨rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;>
      decide

private theorem contingentReasons (e f : Bool) : ContingentPSR (arena e f) false := by
  rintro t ⟨-, v, -, hv⟩
  cases t with
  | ex b =>
    cases b with
    | false => exact ⟨.act, Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
    | true => exact (hv (Or.inl rfl)).elim
  | act => exact ⟨.ex true, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  | favouring => exact (hv has).elim
  | law => exact (hv law).elim

private theorem producer (e f : Bool) :
    ContingentExistenceReasonsAreExercisesAt (arena e f) rootCauses () false := by
  rintro s x ⟨-, v, -, hv⟩ hne (⟨rfl, -⟩ | ⟨-, ⟨rfl, _⟩ | ⟨rfl, h⟩⟩)
  · exact (hv law).elim
  · exact (hne ⟨true, rfl⟩).elim
  · cases h
    exact ⟨true, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, rfl, rfl⟩

theorem valueIndependenceControls : ValueIndependenceControls := by
  obtain ⟨inner, -, realm, -⟩ :=
    TruthCore.Results.Causality.AxiarchicFoundation.axiarchicControls
  refine ⟨law, fun _ _ _ hx hy => hx.trans hy.symm, members, common,
    (AbstractValueFoundation.valueNecessitated account law members true common false).2,
    ?_, ?_, has, TruthCore.Results.Causality.ImpersonalFoundationJoint.ggBetter,
    inner.2.1, inner.1, inner.2.2.1, realm.1, realm.2.2.1, ?_⟩
  · intro b
    constructor
    · intro h
      cases b
      · exact (h.2 true ⟨trivial, Or.inl rfl, rfl, rfl, rfl⟩).elim
      · rfl
    · rintro rfl
      exact ⟨⟨trivial, Or.inl rfl⟩, fun _ h => Bool.noConfusion h.2.2.2.2⟩
  · intro b φ h
    cases b
    · cases h
    · rfl
  intro e f
  have he : ∀ r, (arena e f).explains false r (.ex true) ↔ r = .law ∧ e = true := by
    intro r
    simp [arena, arenaOn]
  have hf : ∀ r, (arena e f).explains false r .favouring ↔ r = .law ∧ f = true := by
    intro r
    simp [arena, arenaOn]
  refine ⟨fun _ _ => Iff.rfl, sound e f, contingentReasons e f,
    ⟨false, Or.inr rfl, true, trivial, fun h => by cases h <;> contradiction⟩,
    ?_, producer e f, fun _ => ⟨fun _ => Or.inl rfl, fun _ => has⟩,
    he, hf, ?_, ?_, ?_, ?_⟩
  · rintro b ⟨-, v, -, hv⟩
    cases b
    · refine ⟨.act, Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
      intro u _ h
      cases u
      · exact Or.inr rfl
      · cases h
    · exact (hv (Or.inl rfl)).elim
  · constructor
    · intro h
      cases e
      · rfl
      · cases h.2 .law ((he _).2 ⟨rfl, rfl⟩)
    · rintro rfl
      exact ⟨Or.inl rfl, fun r h => Bool.noConfusion ((he r).1 h).2⟩
  · constructor
    · exact fun h h' => ((he _).1 (h better .law has (by intro h; cases h)
        ((hf _).2 ⟨rfl, h'⟩))).2
    · intro h _ r _ _ hr
      obtain ⟨rfl, h'⟩ := (hf r).1 hr
      exact (he _).2 ⟨rfl, h h'⟩
  · exact fun b φ s x h hx hi => (inner.2.2.1 b φ s x h hx hi).elim
  · constructor
    · intro h
      by_contra hn
      apply realm.2.2.1
      intro b φ s x hφ hx hi
      obtain ⟨r, -, hr⟩ := h b φ s x hφ hx hi
      exact hn ((hf r).1 hr).2
    · intro h b _ _ _ _ _ _
      refine ⟨Fact.law, ?_, (hf _).2 ⟨rfl, h⟩⟩
      intro heq
      cases heq

end TruthCore.Results.Explanation.ValueIndependence
