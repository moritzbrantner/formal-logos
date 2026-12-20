module

public import TruthCore.Explanation.ValueSelection.Signal
public import TruthCore.Results.Explanation.ValueSelection.Inputs.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.ValueSelection.Signal

open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ValueSelection.Inputs
open TruthCore.Explanation.ValueSelection.Inputs.Pair (Datum table)
open TruthCore.Explanation.ValueSelection.Signal
open TruthCore.Explanation.ObjectiveProbability (uniformLaw)
open TruthCore.Causality.SelectionScope (Outcome)
open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)

theorem necessaryConcreteOfSignal {W B X S : Type} (V : ValueAccount W B X)
    (concrete : B → Prop) (grounds : W → B → B → Prop) (signal : W → S) (w : W)
    (hT : ExistenceThroughRealization V) (hC : SignalCoverageAt V signal w)
    (hS : SharedPresenceAt V concrete signal w) :
    NecessaryConcreteAt ⟨V.ontic, concrete, grounds⟩ w := by
  obtain ⟨b, hb, hw, present⟩ := hS
  refine ⟨b, hb, hw, ?_⟩
  intro v hv
  obtain ⟨u, reach, eq, incl⟩ := hC v hv
  have hu : V.ontic.ExistsAt u b := by
    rcases reach with rfl | ha
    · exact hw
    · exact present u ha eq
  obtain ⟨x, hx, member⟩ := (hT u b).mp hu
  exact (hT v b).mpr ⟨x, incl x hx, member⟩

private theorem matching (d : Datum) :
    (d.1, Pair.read d) = ((change d).1, direct (change d)) := by
  obtain ⟨a,b⟩ := d
  cases a <;> cases b <;> rfl

private theorem identifies : Function.Injective (fun d : Datum => (d.1, direct d)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

open scoped Classical in
private theorem mass {R : Type} (μ : PMF Datum) (pick : Datum → Outcome)
    (inj : Function.Injective (fun d : Datum => (d.1, pick d)))
    (p : Datum → R) (d : Datum) (r : R) :
    (μ.map (observe pick p)) ((d.1, pick d), r) = if r = p d then μ d else 0 := by
  rw [PMF.map_apply, tsum_eq_single d]
  · simp [observe]
  · intro e ne
    exact ite_eq_right fun he => ne (inj (congrArg Prod.fst he).symm)

private theorem comparison (R : Type) (μ ν : PMF Datum) (p q : Datum → R) :
    μ.map (observe Pair.read p) = ν.map (observe direct q) ↔
      (∀ d, μ d = ν (change d)) ∧ ∀ d, μ d ≠ 0 → p d = q (change d) := by
  classical
  constructor
  · intro he
    have inj : Function.Injective (fun d : Datum => (d.1, Pair.read d)) := by
      intro a b h
      exact change.injective (identifies ((matching a).symm.trans (h.trans (matching b))))
    have point (d : Datum) (r : R) :
        (if r = p d then μ d else 0) = if r = q (change d) then ν (change d) else 0 := by
      rw [← mass μ Pair.read inj, he, matching d, mass ν direct identifies]
    constructor
    · intro d
      have hp := point d (p d)
      have hq := point d (q (change d))
      by_cases h : p d = q (change d)
      · simpa [h] using hp
      · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)] at hp hq
        exact hp.trans hq
    · intro d hd
      by_contra hn
      exact hd (by simpa [hn] using point d (p d))
  · rintro ⟨hm, hr⟩
    ext x
    symm
    rw [PMF.map_apply, PMF.map_apply, ← change.tsum_eq]
    apply tsum_congr
    intro d
    rw [← hm d]
    by_cases hz : μ d = 0
    · simp [hz]
    · unfold observe
      rw [hr d hz, matching d]

private theorem noNecessary {V : ValueAccount Datum Bool Outcome}
    (bare : BareValueFoundationAt V (fun _ => True) (false,false)) :
    ¬ NecessaryConcreteAt ⟨V.ontic, fun _ => True, fun _ _ _ => False⟩ (false,false) := by
  rintro ⟨b, hb, h, ha⟩
  obtain ⟨_, v, hv, hn⟩ := bare.2.2.2 b hb h
  exact hn (ha v hv)

theorem signalCertificate : SignalCertificate := by
  have bare := Inputs.inputCertificate.2.2.2.2.2.2.1
  have cover : SignalCoverageAt table Prod.snd (false,false) := by
    rintro ⟨a,b⟩ _
    refine ⟨(a.xor b,false), Or.inr trivial, rfl, ?_⟩
    cases a <;> cases b <;> exact fun _ h => h
  have bd : BareValueFoundationAt directTable (fun _ => True) (false,false) := by
    refine ⟨fun d => bare.1 (false, d.2), ?_, ⟨false, trivial, rfl⟩, ?_⟩
    · rintro ⟨a,b⟩ x
      cases b
      · exact bare.2.1 (false,false) x
      · exact bare.2.1 (false,true) x
    · intro x _ h
      exact ⟨h, (false,true), trivial, fun hf => Bool.noConfusion (h.trans hf.symm)⟩
  have shared : SharedPresenceAt directTable (fun _ => True) Prod.snd (false,false) :=
    ⟨false, trivial, rfl, fun _ _ h => h⟩
  have through : ExistenceThroughRealization overlap := by
    intro d b
    constructor
    · rintro (he | h)
      · obtain ⟨x, hx, hm⟩ := (bare.2.1 d b).mp he
        exact ⟨x, hx, Or.inl hm⟩
      · exact ⟨Pair.read d, rfl, Or.inr h⟩
    · rintro ⟨x, hx, hm | h⟩
      · exact Or.inl ((bare.2.1 d b).mpr ⟨x, hx, hm⟩)
      · exact Or.inr h
  have common : SharedPresenceAt overlap (fun _ => True) Prod.snd (false,false) :=
    ⟨false, trivial, Or.inr rfl, fun _ _ _ => Or.inr rfl⟩
  refine ⟨comparison, ⟨?_, ?_⟩,
    ⟨bare, cover, ?_, fun d => ⟨d.1.xor d.2, rfl⟩, noNecessary bare⟩,
    ⟨bd, ?_, shared, noNecessary bd⟩, ⟨?_, cover, shared, noNecessary (V := directTable) bd⟩,
    bare.1, through, cover, common,
    necessaryConcreteOfSignal overlap _ _ _ _ through cover common⟩
  · intro R r
    apply (comparison _ _ _ _ _).mpr
    exact ⟨fun _ => rfl, fun d _ => congrArg (Function.uncurry r) (matching d)⟩
  · intro he
    have ne := ((comparison _ _ _ _ _).mp he).2 (true,false) (by simp [uniformLaw])
    contradiction
  · rintro ⟨b, _, h, all⟩
    have h' := all (true,false) trivial rfl
    exact Bool.noConfusion (h.trans h'.symm)
  · intro hc
    obtain ⟨⟨a,b⟩, _, eq, incl⟩ := hc (false,true) trivial
    change b = false at eq
    subst b
    have h := incl .c rfl
    contradiction
  · intro h
    obtain ⟨x, hx, hm⟩ := (h (true,false) false).mp rfl
    change x = .d at hx
    subst x
    contradiction

end TruthCore.Results.Explanation.ValueSelection.Signal
