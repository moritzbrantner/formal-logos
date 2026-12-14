module

public import TruthCore.Causality.RootIndividuation
import TruthCore.Results.Causality.RootCoexistence.Solution
import TruthCore.Results.Causality.PureActRoot.Solution
import TruthCore.Results.Case.Catholicism.Q11NatureUniqueness.Solution

@[expose] public section
namespace TruthCore.Results.Causality.RootIndividuation
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.RootPurity (ActualRootsWithoutLimitingPrinciple)
open TruthCore.Causality.RootMultiplication (UnlimitedBeingsShareNature)
open TruthCore.Causality.RootIndividuation
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Modal.CounterpartNecessity

theorem necessary {W B P D : Type} (m : Profile W B) (w : W)
    (basis nature : B → P) (content : P → D → Prop)
    (here : ActualRootExistsAt m w)
    (individual : IndividuatingBasisIsIncommunicableReading basis)
    (adapter : Basis m w basis nature)
    (separate : Separates m w nature content)
    (matchesAt : Matches m w nature content) :
    NecessaryActualRootAt m w := by
  have bridge : IdentityBridge (Corresponds m w nature content) := by
    rintro _ x v y ⟨_, hx, hv, hy, agree⟩
    have eq := separate x v y ⟨rfl, hx, hv, hy, agree⟩
    -- Apply the Q11 argument to just the compared pair.
    refine TruthCore.Results.Case.Catholicism.Q11NatureUniqueness.godIsOneFromNature
      (fun z => z = x ∨ z = y) basis nature (nature y) individual ?_ ?_
      y (Or.inr rfl) x (Or.inl rfl)
    · rintro _ (rfl | rfl)
      · exact adapter w (Or.inl rfl) _ hx
      · exact adapter v (Or.inr hv) _ hy
    · rintro _ (rfl | rfl)
      · exact eq
      · rfl
  obtain ⟨x, hx⟩ := here
  refine ⟨x, hx, identity_recovers_rigid m.ontic _ w x ⟨hx.1.2, ?_⟩ bridge⟩
  intro v hv
  obtain ⟨y, hy, agree⟩ := matchesAt x hx v hv
  exact ⟨y, hy.1.2, rfl, hx, hv, hy, agree⟩

theorem fromUnlimited {W B P : Type} (m : Profile W B) (w : W)
    (Composite : B → Prop) (Prior : B → B → Prop) (basis nature esse : B → P)
    (here : ActualRootExistsAt m w)
    (individual : IndividuatingBasisIsIncommunicableReading basis)
    (adapter : Basis m w basis nature)
    (noLimit : ActualRootsWithoutLimitingPrinciple m w Composite Prior nature esse)
    (further : ThereUnlimited m w Composite Prior nature esse)
    (common : UnlimitedBeingsShareNature Composite Prior nature esse) :
    NecessaryActualRootAt m w := by
  -- No independent qualitative completeness assumption is needed on
  -- this route. Equality of natures already comes from the common nature law.
  apply necessary m w basis nature (fun p q => p = q) here individual adapter
  · intro x v y h
    exact (h.2.2.2.2 (nature y)).mpr rfl
  · intro x hx v hv
    obtain ⟨y, hy, unlimited⟩ := further v hv
    have eq := common x y (noLimit x hx) unlimited
    exact ⟨y, hy, fun d => ⟨fun h => eq.symm.trans h, fun h => eq.trans h⟩⟩

theorem cost : Cost := by
  intro W B P D m w basis nature content unique stable individual adapter
  obtain ⟨r, hr, only⟩ := unique
  have persistent (h : NecessaryActualRootAt m w) (x : B) (hx : ActualRoot m w x)
      (v : W) (hv : m.ontic.frame.access w v) : ActualRoot m v x := by
    obtain ⟨y, hy, always⟩ := h
    have eq := (only y hy).trans (only x hx).symm
    exact stable w (Or.inl rfl) x hx v hv (eq ▸ always v hv)
  have fwd := necessary m w basis nature content ⟨r, hr⟩ individual adapter
  refine ⟨fun sep => ⟨fwd sep, ?_⟩, fun loc ma => ⟨fun sep => fwd sep ma, ?_⟩⟩
  · exact fun h x hx v hv => ⟨x, persistent h x hx v hv, fun _ => Iff.rfl⟩
  · rintro h x v y ⟨_, hx, hv, hy, _⟩
    obtain ⟨_, _, one⟩ := loc v hv
    exact congrArg nature ((one x (persistent h x hx v hv)).trans (one y hy).symm)

open TruthCore.Causality.RetainedGround.Model (swap)
open TruthCore.Causality.PureActRoot.Control (sameHas thisHas actOnly oneRoot)
open TruthCore.Causality.ConstitutiveNatureUniqueness (ConstitutiveContentComplete)

theorem restrictContent {W B P D : Type} (m : Profile W B) (w : W)
    (nature : B → P) (content : P → D → Prop)
    (complete : ConstitutiveContentComplete content) :
    Separates m w nature content :=
  fun _ _ _ h => complete _ _ h.2.2.2.2

theorem tests : Model.Tests := by
  obtain ⟨loc, stable, unique, _, neg⟩ := RootCoexistence.tests.1
  have root (v : Bool) : ActualRoot swap v v :=
    ⟨⟨trivial, rfl⟩, fun _ h => h.2.2.2.2⟩
  have unlimited (x : Bool) :
      ¬ TruthCore.Causality.RootMultiplication.HasLimitingPrinciple
        (fun _ => False) (fun _ _ => False) id id x := by
    rintro (h | h | ⟨_, _, h⟩)
    · exact h
    · exact h rfl
    · exact h
  have yes : Matches swap false id sameHas :=
    fun _ _ v _ => ⟨v, root v, fun _ => Iff.rfl⟩
  have complete : ConstitutiveContentComplete thisHas :=
    fun _ y h => (h (Sum.inr y)).mpr rfl
  have sep := restrictContent swap false id thisHas complete
  have exclude {D : Type} (c : Bool → D → Prop) (s : Separates swap false id c)
      (a : Matches swap false id c) : False :=
    neg (necessary swap false id id c ⟨false, root false⟩ (fun _ _ h => h)
      (fun _ _ _ _ => rfl) s a)
  refine ⟨⟨unique, loc, stable, neg, fun _ x _ => unlimited x,
    fun h => Bool.false_ne_true (h false true (unlimited false) (unlimited true)),
    fun _ _ h => h, fun _ _ _ _ => rfl, yes, fun s => exclude sameHas s yes,
    complete, sep, exclude thisHas sep, ?_, ?_, ?_⟩, ?_⟩
  · intro v
    refine ⟨?_, fun h => h v (root v) (Sum.inr v) rfl⟩
    intro x _ d hp
    exact PureActRoot.controls.2.1.2.1 x (PureActRoot.twoRootsRoot x) d hp
  · intro v
    refine ⟨fun _ _ _ _ => trivial, ?_⟩
    intro h
    cases v
    · exact Bool.false_ne_true (h false (root false) (Sum.inr true) trivial)
    · exact Ne.symm Bool.false_ne_true (h true (root true) (Sum.inr false) trivial)
  · exact ⟨fun _ _ v _ => ⟨v, root v, fun _ => Iff.rfl⟩, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl, fun h => Bool.false_ne_true (h false true rfl),
      fun h => Ne.symm Bool.false_ne_true (h true (Or.inr trivial) true (root true))⟩
  · have one := PureActRoot.oneRootTrue
    have only := PureActRoot.oneRootOnly
    exact ⟨⟨true, one, only⟩, fun _ _ _ _ => rfl,
      fun _ _ _ _ => ⟨true, one, fun _ => Iff.rfl⟩,
      fun x _ y h => (only x h.2.1).trans (only y h.2.2.2.1).symm,
      fun h => Bool.false_ne_true (h false true (fun _ => Iff.rfl)),
      true, one, fun _ _ => trivial⟩

end TruthCore.Results.Causality.RootIndividuation
