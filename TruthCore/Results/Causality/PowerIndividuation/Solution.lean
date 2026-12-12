module

public import TruthCore.Causality.PowerIndividuation
import TruthCore.Results.Causality.RootIndividuation.Solution
import TruthCore.Results.Causality.RootRange.Solution

@[expose] public section
namespace TruthCore.Results.Causality.PowerIndividuation
open TruthCore.Causality.PowerIndividuation
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.RootPerfectionExclusion
  (ActualProfile PositiveProfileExclusionLimits UnexplainedAbsence)
open TruthCore.Causality.RootMultiplication (HasLimitingPrinciple SameActProfile)
open TruthCore.Causality.RootPurity (ActualRootsWithoutLimitingPrinciple UnlimitedDeterminationsArePure)
open TruthCore.Causality.RootIndividuation (Matches Separates ThereUnlimited)
open TruthCore.Logic (ExcludedMiddle)

/-- Given the two bridges, a witnessed difference locates a limit
in the bearer lacking the determination. No excluded middle is needed. -/
theorem gapLimit {B P D : Type} (Composite : B → Prop) (Prior : B → B → Prop)
    (nature esse : B → P) (adm : Set D → Prop) (has : B → D → Prop) (pure : D → Prop)
    (purity : UnlimitedDeterminationsArePure Composite Prior nature esse has pure)
    (limit : PositiveProfileExclusionLimits adm has pure Composite Prior nature esse)
    {x y : B} (hx : ¬ HasLimitingPrinciple Composite Prior nature esse x)
    (ax : adm (ActualProfile has x)) (my : Maximal adm (ActualProfile has y))
    {d : D} (hd : has x d) (missing : ¬ has y d) :
    HasLimitingPrinciple Composite Prior nature esse y := by
  refine limit y d my.1 (purity x hx d hd) ⟨_, ax, hd⟩ ?_
  rintro ⟨q, hq, sub, mem⟩
  exact missing (my.2 hq sub mem)

/-- Each represented determination of one bearer is admissible somewhere,
even without a general principle admitting every pure determination. -/
theorem agree {B P D : Type} (Composite : B → Prop) (Prior : B → B → Prop)
    (nature esse : B → P) (adm : Set D → Prop) (has : B → D → Prop) (pure : D → Prop)
    (em : ExcludedMiddle)
    (purity : UnlimitedDeterminationsArePure Composite Prior nature esse has pure)
    (limit : PositiveProfileExclusionLimits adm has pure Composite Prior nature esse)
    {x y : B} (hx : ¬ HasLimitingPrinciple Composite Prior nature esse x)
    (hy : ¬ HasLimitingPrinciple Composite Prior nature esse y)
    (mx : Maximal adm (ActualProfile has x)) (my : Maximal adm (ActualProfile has y)) :
    SameActProfile has x y := by
  have transfer {a b : B} (ha : ¬ HasLimitingPrinciple Composite Prior nature esse a)
      (hb : ¬ HasLimitingPrinciple Composite Prior nature esse b)
      (ma : Maximal adm (ActualProfile has a)) (mb : Maximal adm (ActualProfile has b))
      (d : D) (hd : has a d) : has b d := by
    rcases em (has b d) with yes | no
    · exact yes
    exact (hb (gapLimit Composite Prior nature esse adm has pure purity limit ha ma.1 mb hd no)).elim
  exact fun d => ⟨transfer hx hy mx my d, transfer hy hx my mx d⟩

theorem matching {W B P D : Type} (m : Profile W B) (w : W)
    (Composite : B → Prop) (Prior : B → B → Prop) (nature esse : B → P)
    (adm : Set D → Prop) (content : P → D → Prop) (pure : D → Prop)
    (em : ExcludedMiddle)
    (here : ActualRootsWithoutLimitingPrinciple m w Composite Prior nature esse)
    (there : ThereUnlimited m w Composite Prior nature esse)
    (maxima : MaximalRoots m w Composite Prior nature esse adm (fun x => content (nature x)))
    (purity : UnlimitedDeterminationsArePure Composite Prior nature esse
      (fun x => content (nature x)) pure)
    (limit : PositiveProfileExclusionLimits adm (fun x => content (nature x)) pure
      Composite Prior nature esse) :
    Matches m w nature content := by
  intro x hx v hv
  obtain ⟨y, hy, uy⟩ := there v hv
  have ux := here x hx
  exact ⟨y, hy, agree Composite Prior nature esse adm _ pure em purity limit ux uy
    (maxima w (Or.inl rfl) x hx ux) (maxima v (Or.inr hv) y hy uy)⟩

open TruthCore.Causality.PowerIndividuation.Control
open TruthCore.Causality.RetainedGround.Model (swap)
open TruthCore.Causality.RootRange.Control (feature)
open TruthCore.Causality.RootPurity.Control (none1 none2)

private theorem channel (p : Bool → Bool → Prop) (x d : Bool) :
    seen p x (some d) ↔ p x d := by
  constructor
  · intro h
    obtain ⟨_, _, y, e, eq, has, hread⟩ := h.2 true rfl id id
    cases Option.some.inj eq
    rcases hread with h | h
    · cases h
    · cases Option.some.inj h
      exact has
  · exact fun h => ⟨⟨true, rfl, id, id⟩, fun t ht _ _ =>
      ⟨ht, rfl, x, d, rfl, h, Or.inr rfl⟩⟩

private theorem signal {p : Bool → Bool → Prop} {x d : Bool} (hd : p x d) :
    seen p x none :=
  ⟨⟨true, rfl, id, id⟩, fun _ ht _ _ => ⟨ht, rfl, x, d, rfl, hd, Or.inl rfl⟩⟩

theorem tests : Control.Tests := by
  have root (x : Bool) : ActualRoot swap x x := ⟨⟨trivial, rfl⟩, fun _ h => h.2.2.2.2⟩
  have noLimit (x : Bool) : ¬ HasLimitingPrinciple none1 none2 id id x :=
    RootIndividuation.tests.1.2.2.2.2.1 x x (root x)
  obtain ⟨_, ⟨_, yes, neg⟩, ⟨_, miss, _⟩, absent⟩ := RootRange.tests
  have full (p : Bool → Bool → Prop) : limits (fun _ => True) p :=
    fun _ _ _ _ _ bad => (bad ⟨Set.univ, trivial, fun _ _ => trivial, trivial⟩).elim
  have both (x d : Bool) : fixed x d := Or.inr (Or.inl rfl)
  have ex (x : Bool) : Maximal exclusive (ActualProfile opposed x) := by
    refine ⟨fun a ha b hb => Eq.trans (show a = x from ha) (show b = x from hb).symm,
      fun q hq hsub d hd => ?_⟩
    exact hq hd (hsub (show opposed x x from rfl))
  have gap : UnexplainedAbsence (fun _ => True) (feature false) true true := by
    refine ⟨?_, Set.univ, trivial, fun _ _ => trivial, trivial⟩
    simp [feature]
  refine ⟨channel, fun x => ⟨root x, noLimit x⟩, fun _ _ _ _ _ => trivial, absent,
    ⟨fun _ _ x _ _ => ⟨trivial, fun _ _ _ d _ => both x d⟩, full fixed, ?_, yes, neg⟩,
    ⟨fun _ _ x _ _ => ex x, ?_, signal (d := false) rfl, signal (d := true) rfl,
      (channel _ _ _).mpr rfl, fun h => Bool.false_ne_true ((channel opposed true false).mp h), ?_, ?_⟩,
    ⟨?_, full _, gap, miss⟩⟩
  · rintro (_ | d)
    · exact ⟨fun _ => signal (both _ false), fun _ => signal (both _ false)⟩
    · exact ⟨fun _ => (channel _ _ _).mpr (both _ d), fun _ => (channel _ _ _).mpr (both _ d)⟩
  · intro h
    apply noLimit true
    apply h true false (ex true).1 trivial ⟨_, (ex false).1, rfl⟩
    rintro ⟨q, hq, hs, hd⟩
    exact Bool.false_ne_true ((ex true).2 hq hs hd)
  · intro x v y h
    exact (h.2.2.2.2 x).mp rfl
  · intro h
    obtain ⟨y, hy, agreeAt⟩ := h false (root false) true trivial
    exact Bool.false_ne_true (((agreeAt false).mp rfl).trans (Eq.symm hy.1.2))
  · intro h
    obtain ⟨q, hq, hs, hd⟩ := gap.2
    exact gap.1 ((h true (Or.inr trivial) true (root true) (noLimit true)).2 hq hs hd)

end TruthCore.Results.Causality.PowerIndividuation
