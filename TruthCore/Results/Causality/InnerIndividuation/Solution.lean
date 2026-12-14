module

public import TruthCore.Causality.InnerIndividuation
import TruthCore.Results.Causality.IntentionalUnity.Solution
import TruthCore.Results.Causality.PowerIndividuation.Solution
import TruthCore.Results.Causality.RootIndividuation.Solution

@[expose] public section
namespace TruthCore.Results.Causality.InnerIndividuation

open TruthCore.Causality.InnerIndividuation
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Causality.IntentionalUnity
open TruthCore.Causality.RootIndividuation (Basis Matches Separates)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Latin.Aquinas.SummaTheologiae (IndividuatingBasisIsIncommunicableReading)

theorem necessary {W B T R O E A P C D : Type} (m : Profile W B) (w : W)
    (K : CausalityFrame W B T R) (occurs : W → O → Prop) (bearer : O → B)
    (exercise : O → E) (concerns : O → C → Prop) (real : B → A → Prop) (realize : O → A)
    (basis nature : B → P) (full : P → D ⊕ (C × C) → Prop)
    (start : ActualRootExistsAt m w)
    (individual : IndividuatingBasisIsIncommunicableReading basis)
    (adapter : Basis m w basis nature)
    (matchOne : Matches m w nature (singles full))
    (identify : Separates m w nature full)
    (record : RecordsPairs m w K occurs bearer exercise concerns nature full)
    (shared : SharedExercise m w K occurs bearer exercise concerns)
    (simple : SimpleRoots m w real)
    (intrinsic : IntrinsicAtRoots m w K occurs bearer exercise real realize)
    (complete : OperationProfileComplete bearer exercise realize) :
    NecessaryActualRootAt m w := by
  have square (v : W) (hv : v = w ∨ m.ontic.frame.access w v) (x : B)
      (hx : ActualRoot m v x) (c d : C) :
      full (nature x) (.inr (c,d)) ↔
        singles full (nature x) (.inr c) ∧ singles full (nature x) (.inr d) := by
    have entry := record v hv x hx
    constructor
    · intro h
      obtain ⟨e, o, ho, hc, hd⟩ := (entry c d).mp h
      exact ⟨(entry c c).mpr ⟨e, o, ho, hc, hc⟩, (entry d d).mpr ⟨e, o, ho, hd, hd⟩⟩
    · rintro ⟨hc, hd⟩
      obtain ⟨i, a, ha, ca, _⟩ := (entry c c).mp hc
      obtain ⟨j, b, hb, db, _⟩ := (entry d d).mp hd
      obtain ⟨e, ⟨p, hp, cp⟩, q, hq, dq⟩ :=
        shared v hv x hx c d ⟨i, a, ha, ca⟩ ⟨j, b, hb, db⟩
      have unique := IntentionalUnity.localOperationUnityLaws W B T R O E A
        (aligned m K) v occurs bearer exercise real realize x e
        (simple v hv x hx) (intrinsic v hv x hx e) complete
      have eq : p = q := congrArg Subtype.val (unique.elim ⟨p, hp⟩ ⟨q, hq⟩)
      exact (entry c d).mpr ⟨e, p, hp, cp, eq.symm ▸ dq⟩
  apply RootIndividuation.necessary m w basis nature full start individual adapter identify
  intro x hx v hv
  obtain ⟨y, hy, same⟩ := matchOne x hx v hv
  refine ⟨y, hy, ?_⟩
  rintro (d | ⟨c, d⟩)
  · exact same (.inl d)
  · exact (square w (Or.inl rfl) x hx c d).trans
      ((and_congr (same (.inr c)) (same (.inr d))).trans
        (square v (Or.inr hv) y hy c d).symm)

open TruthCore.Causality.InnerIndividuation.Control
open TruthCore.Causality.RetainedGround.Model (swap)
open TruthCore.Causality.RootMultiplication (HasLimitingPrinciple)
open TruthCore.Causality.RootPurity.Control (none1 none2)
open TruthCore.Causality.RootPerfectionExclusion (ActualProfile)

private theorem pairs : RecordsPairs swap false frame occurs Prod.fst Prod.snd concerns nature full := by
  intro v _ x hx c d
  have vx : v = x := hx.1.2
  subst v
  constructor
  · intro h
    change c = d ∨ x = false at h
    rcases h with rfl | rfl
    · exact ⟨some c, (x, some c), ⟨rfl, ⟨rfl, Or.inl (by simp)⟩, rfl, rfl⟩,
        Or.inr rfl, Or.inr rfl⟩
    · exact ⟨none, (false, none), ⟨rfl, ⟨rfl, Or.inr rfl⟩, rfl, rfl⟩,
        Or.inl rfl, Or.inl rfl⟩
  · rintro ⟨_, o, ⟨_, ⟨_, h⟩, _, _⟩, hc, hd⟩
    rcases h with ne | h
    · exact Or.inl (Option.some.inj ((hc.resolve_left ne).symm.trans (hd.resolve_left ne)))
    · exact Or.inr h

theorem tests : Control.Tests := by
  obtain ⟨_, roots, _, absent, ⟨_, _, seen, _⟩, _⟩ := PowerIndividuation.tests
  have root (x : Bool) := (roots x).1
  have free (x : Bool) : ¬ HasLimitingPrinciple none1 none2 nature nature x := by
    rintro (h | h | ⟨_, _, h⟩)
    · exact h
    · exact h rfl
    · exact h
  have missing : ¬ has true (.inr (false,true)) := by simp [has, full, nature]
  have present : has false (.inr (false,true)) := Or.inr rfl
  have distinct : nature false ≠ nature true := by
    intro eq
    apply missing
    unfold has
    rw [← eq]
    exact present
  have individ : IndividuatingBasisIsIncommunicableReading nature := by
    rintro (_ | _) (_ | _) h
    · rfl
    · exact (distinct h).elim
    · exact (distinct h.symm).elim
    · rfl
  have diagonal (x : Bool) (k : Bool ⊕ Bool) : singles full (nature x) k := by
    cases k
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  have identify : Separates swap false nature full := by
    intro x v y h
    funext cd
    exact propext (h.2.2.2.2 (.inr cd))
  have miss : ¬ Matches swap false nature full := by
    intro h
    obtain ⟨y, hy, agree⟩ := h false (root false) true trivial
    have eq : true = y := hy.1.2
    subst y
    exact missing ((agree (.inr (false,true))).mp present)
  have same : Matches swap false nature (singles full) :=
    fun x _ v _ => ⟨v, root v, fun k => ⟨fun _ => diagonal v k, fun _ => diagonal x k⟩⟩
  have simple : SimpleRoots swap false real := fun _ _ _ _ _ _ _ _ => rfl
  have intrinsic : IntrinsicAtRoots swap false frame occurs Prod.fst Prod.snd real realize :=
    fun _ _ _ _ _ _ _ => trivial
  have complete : OperationProfileComplete Prod.fst Prod.snd realize :=
    fun _ _ h => Prod.ext (congrArg (fun z : Bool × Option Bool × Unit => z.1) h)
      (congrArg (fun z : Bool × Option Bool × Unit => z.2.1) h)
  have adapter : Basis swap false nature nature := fun _ _ _ _ => rfl
  have start : ActualRootExistsAt swap false := ⟨false, root false⟩
  refine ⟨seen, start, individ, adapter, same, identify, pairs, simple, intrinsic, complete,
    fun h => absent (necessary swap false frame occurs Prod.fst Prod.snd concerns real realize
      nature nature full start individ adapter same identify pairs h simple intrinsic complete),
    miss, fun h => absent (RootIndividuation.necessary swap false nature nature _ start individ
      adapter h same), absent, fun h => distinct (h false true (free false) (free true)),
    fun _ _ _ h => ⟨rfl, Or.inl h⟩, ?_, fun _ h => h false (free false) _ present, ?_⟩
  · exact fun _ => ⟨fun h => h.2.resolve_left missing, fun h => ⟨rfl, Or.inr h⟩⟩
  · intro adm ha
    refine ⟨missing, ActualProfile has false, ha, ?_, present⟩
    rintro (d | cd) h
    · exact h
    · exact Or.inr rfl

end TruthCore.Results.Causality.InnerIndividuation
