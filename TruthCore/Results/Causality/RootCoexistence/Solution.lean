module

public import TruthCore.Causality.RootCoexistence
public import TruthCore.Results.Causality.RetainedGround.Solution

@[expose] public section
namespace TruthCore.Results.Causality.RootCoexistence
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.RootCoexistence

theorem necessary {W B : Type} (m : Profile W B) (w : W)
    (hHere : ActualRootExistsAt m w) (hLocal : Local m w)
    (hStable : Stable m w) (hTogether : Together m w) :
    NecessaryActualRootAt m w := by
  obtain ⟨x, hx⟩ := hHere
  refine ⟨x, hx, ?_⟩
  intro u hu
  obtain ⟨y, hy, _⟩ := hLocal u hu
  obtain ⟨v, hv, hxy, hyy⟩ := hTogether x hx u hu y hy
  obtain ⟨z, _, uniq⟩ := hLocal v hv
  have xz := uniq x (hStable w (Or.inl rfl) x hx v hv hxy)
  have yz := uniq y (hStable u (Or.inr hu) y hy v hv hyy)
  exact (xz.trans yz.symm).symm ▸ hy.1.2

theorem comparison : Comparison := by
  intro W B m w here there
  obtain ⟨r, hr, ur⟩ := here
  have localEq : ∀ v, m.ontic.frame.access w v →
      ∀ x y, ActualRoot m v x → ActualRoot m v y → x = y := by
    intro v hv x y hx hy
    obtain ⟨z, _, uz⟩ := there v hv
    exact (uz x hx).trans (uz y hy).symm
  have co : NecessaryActualRootAt m w → Together m w := by
    rintro ⟨n, hn, always⟩ x hx u hu y hy
    have eq := (ur n hn).trans (ur x hx).symm
    exact ⟨u, hu, eq ▸ always u hu, hy.1.2⟩
  refine ⟨⟨?_, ?_⟩, fun hs => ⟨necessary m w ⟨r, hr⟩ there hs, co⟩⟩
  · rintro ⟨hs, hc⟩
    obtain ⟨n, hn, always⟩ := necessary m w ⟨r, hr⟩ there hs hc
    exact ⟨n, hn, fun v hv => hs w (Or.inl rfl) n hn v hv (always v hv)⟩
  · rintro ⟨n, hn, all⟩
    refine ⟨?_, co ⟨n, hn, fun v hv => (all v hv).1.2⟩⟩
    intro u hu x hx v hv _
    have eq : n = x := by
      rcases hu with rfl | hu
      · exact (ur n hn).trans (ur x hx).symm
      · exact localEq u hu n x (all u hu) hx
    exact eq ▸ all v hv

open TruthCore.Causality.RetainedGround.Model (swap pair chain table)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open Model

theorem tests : Model.Tests := by
  obtain ⟨⟨_, unique, _, _, _, neg⟩, ⟨_, _, _, many, noPair⟩, _,
    _, common, _, _, _, _, noChain⟩ := RetainedGround.omissions
  have only (v : Bool) : UniqueActualRootAt swap v :=
    ⟨v, ⟨⟨trivial, rfl⟩, fun _ h => h.2.2.2.2⟩, fun _ h => h.1.2.symm⟩
  have stable : Stable swap false :=
    fun _ _ _ _ _ _ h => ⟨⟨trivial, h⟩, fun _ g => g.2.2.2.2⟩
  have allSwap : Local swap false := fun v _ => only v
  obtain ⟨x, hx, _⟩ := unique
  have noOther : ¬ ActualRootExistsAt chain true := by
    rintro ⟨(_|n), h⟩
    · exact h.1.2.elim (Ne.symm Bool.false_ne_true) (fun hn => hn rfl)
    · exact h.2 (some (n+1)) ⟨trivial, Or.inr nofun, Or.inr nofun, Or.inr nofun,
        Or.inr ⟨n, rfl, rfl⟩⟩
  refine ⟨⟨allSwap, stable, only false, fun co =>
    neg (necessary swap false ⟨x, hx⟩ allSwap stable co), neg⟩, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Local Together Stable UniqueActualRootAt NecessaryActualRootAt ActualRoot
    simp only [ActualConcrete, ActualConcreteGround, NecessaryAt, demotion, table]
    simp [Bool.forall_bool, Bool.exists_bool]
  · have root (x : Bool) : ActualRoot (pair false) none x :=
      ⟨⟨trivial, Or.inl rfl⟩, fun _ h => Bool.false_ne_true h.2.2.2.2.1⟩
    exact ⟨⟨false, root false⟩,
      fun _ _ _ _ _ _ h => ⟨⟨trivial, h⟩, fun _ g => Bool.false_ne_true g.2.2.2.2.1⟩,
      fun _ _ _ _ _ _ => ⟨none, trivial, Or.inl rfl, Or.inl rfl⟩,
      fun l => many (l none trivial), noPair⟩
  · have abs : ¬ ActualRootExistsAt emptyHere false := by
      rintro ⟨_, h⟩
      exact Bool.false_ne_true h.1.2
    exact ⟨fun _ h => ⟨(), ⟨⟨trivial, h⟩, fun _ g => g.2.2.2.2⟩, fun _ _ => rfl⟩,
      fun _ _ _ _ _ _ h => ⟨⟨trivial, h⟩, fun _ g => g.2.2.2.2⟩,
      fun a ha => (abs ⟨a, ha⟩).elim, abs, fun ⟨a, ha, _⟩ => abs ⟨a, ha⟩⟩
  · refine ⟨common, ?_, ?_, noOther, noChain⟩
    · rintro (_|_) _ a ha (_|_) _ h
      · exact ha
      · refine (noChain ⟨a, ha, ?_⟩).elim
        rintro (_|_) _
        · exact ha.1.2
        · exact h
      · exact (noOther ⟨a, ha⟩).elim
      · exact ha
    · rintro a ha (_|_) _ b hb
      · exact ⟨false, trivial, ha.1.2, hb.1.2⟩
      · exact (noOther ⟨b, hb⟩).elim
  · unfold Local Together Stable UniqueActualRootAt NecessaryActualRootAt ActualRoot
    simp only [ActualConcrete, ActualConcreteGround, NecessaryAt, demotion, table]
    simp [Bool.forall_bool, Bool.exists_bool]

end TruthCore.Results.Causality.RootCoexistence
