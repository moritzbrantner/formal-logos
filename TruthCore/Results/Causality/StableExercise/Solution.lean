module

public import TruthCore.Causality.StableExercise
import TruthCore.Results.Causality.IntentionalUnity.Solution
import TruthCore.Results.Causality.PowerIndividuation.Solution

@[expose] public section
namespace TruthCore.Results.Causality.StableExercise

open TruthCore.Causality.StableExercise
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Causality.CapacityInterface (Capacity)
open TruthCore.Causality.IntentionalUnity
open TruthCore.Causality.InnerIndividuation (aligned SimpleRoots IntrinsicAtRoots RecordsPairs SharedExercise)

theorem byRecurrence {W B T R O E A P C D : Type} (m : Profile W B) (w : W)
    (K : CausalityFrame W B T R) (occurs : W → O → Prop) (bearer : O → B)
    (exercise : O → E) (concerns : O → C → Prop) (real : B → A → Prop) (realize : O → A)
    (able : Capacity W B (C × C)) (nature : B → P) (full : P → D ⊕ (C × C) → Prop)
    (inventory : Inventory m w able nature full)
    (trials : Trials m w K occurs bearer exercise concerns able)
    (recur : Recurs m w K occurs bearer exercise)
    (simple : SimpleRoots m w real)
    (intrinsic : IntrinsicAtRoots m w K occurs bearer exercise real realize)
    (complete : OperationProfileComplete bearer exercise realize) :
    RecordsPairs m w K occurs bearer exercise concerns nature full := by
  intro v hv x hx c d
  apply (inventory v hv x hx c d).trans
  apply (trials v hv x hx c d).trans
  refine ⟨?_, fun h => ⟨v, hv, hx, h⟩⟩
  rintro ⟨u, hu, hxu, e, p, hp, hc, hd⟩
  obtain ⟨q, hq⟩ := recur u hu v hv x hxu hx e ⟨p, hp⟩
  let pool := fun (_ : W) (o : O) =>
    ∃ z, (z = w ∨ m.ontic.frame.access w z) ∧ ActualRoot m z x ∧ occurs z o
  have inside : IntrinsicOperationRealizersAt (aligned m K) v pool bearer exercise
      real realize x e := by
    rintro o ⟨_, ⟨z, hz, hxz, ho⟩, hb, he⟩
    exact intrinsic z hz x hxz e o ⟨hxz.1.2, ho, hb, he⟩
  have unique := IntentionalUnity.localOperationUnityLaws W B T R O E A
    (aligned m K) v pool bearer exercise real realize x e (simple v hv x hx) inside complete
  have eq : p = q := congrArg Subtype.val (unique.elim
    ⟨p, hx.1.2, ⟨u, hu, hxu, hp.2.1⟩, hp.2.2⟩
    ⟨q, hx.1.2, ⟨v, hv, hx, hq.2.1⟩, hq.2.2⟩)
  exact ⟨e, p, eq.symm ▸ hq, hc, hd⟩

theorem bySingles {W B T R O E A P C D : Type} (m : Profile W B) (w : W)
    (K : CausalityFrame W B T R) (occurs : W → O → Prop) (bearer : O → B)
    (exercise : O → E) (concerns : O → C → Prop) (real : B → A → Prop) (realize : O → A)
    (able : Capacity W B (C × C)) (nature : B → P) (full : P → D ⊕ (C × C) → Prop)
    (inventory : Inventory m w able nature full)
    (trials : Trials m w K occurs bearer exercise concerns able)
    (single : SinglesActive m w K occurs bearer exercise concerns able)
    (shared : SharedExercise m w K occurs bearer exercise concerns)
    (simple : SimpleRoots m w real)
    (intrinsic : IntrinsicAtRoots m w K occurs bearer exercise real realize)
    (complete : OperationProfileComplete bearer exercise realize) :
    RecordsPairs m w K occurs bearer exercise concerns nature full := by
  intro v hv x hx c d
  apply (inventory v hv x hx c d).trans
  apply (trials v hv x hx c d).trans
  refine ⟨?_, fun h => ⟨v, hv, hx, h⟩⟩
  rintro ⟨u, hu, hxu, i, o, ho, hc, hd⟩
  have present (a : C) (ha : ObjectOf concerns o a) :=
    single v hv x hx a ((trials v hv x hx a a).mpr ⟨u, hu, hxu, i, o, ho, ha, ha⟩)
  obtain ⟨e, ⟨p, hp, cp⟩, q, hq, dq⟩ := shared v hv x hx c d (present c hc) (present d hd)
  have unique := IntentionalUnity.localOperationUnityLaws W B T R O E A
    (aligned m K) v occurs bearer exercise real realize x e (simple v hv x hx)
    (intrinsic v hv x hx e) complete
  have eq : p = q := congrArg Subtype.val (unique.elim ⟨p, hp⟩ ⟨q, hq⟩)
  exact ⟨e, p, hp, cp, eq.symm ▸ dq⟩

open TruthCore.Causality.StableExercise.Control
open TruthCore.Causality.InnerIndividuation.Control (frame real)
open TruthCore.Causality.PowerIndividuation.Control (fixed seen)

private theorem root (v : Bool) : ActualRoot model v false :=
  ⟨⟨trivial, rfl⟩, fun _ h => h.2.2.2.2⟩

private theorem inventoryOK : Inventory model false able id entries :=
  fun _ _ _ _ _ _ => Iff.rfl

private theorem simpleOK : SimpleRoots model false real := fun _ _ _ _ _ _ _ _ => rfl

private theorem fullIndex : OperationProfileComplete owner id whole :=
  fun _ _ h => congrArg (fun t : Bool × Operation × Unit => t.2.1) h

private theorem intrinsicOK {E : Type} (ix : Operation → E) (all : Prop) :
    IntrinsicAtRoots model false frame (active all) owner ix real whole :=
  fun _ _ _ _ _ _ _ => trivial

private theorem trialsOK {E : Type} (ix : Operation → E) (all : Prop) :
    Trials model false frame (active all) owner ix covers able := by
  intro v _ x hx c d
  have eq : x = false := hx.1.2
  subst x
  constructor
  · rintro ⟨_, row | col⟩
    · exact ⟨false, Or.inl rfl, root false, ix (false,c.1), (false,c.1),
        ⟨rfl, Or.inl rfl, rfl, rfl⟩, rfl, row.symm⟩
    · exact ⟨true, Or.inr trivial, root true, ix (true,c.2), (true,c.2),
        ⟨rfl, Or.inl rfl, rfl, rfl⟩, rfl, col.symm⟩
  · rintro ⟨_, _, _, _, ⟨axis,k⟩, _, hc, hd⟩
    change coord axis c = k at hc
    change coord axis d = k at hd
    have same := hc.trans hd.symm
    cases axis
    · exact ⟨rfl, Or.inl same⟩
    · exact ⟨rfl, Or.inr same⟩

private theorem singlesOK {E : Type} (ix : Operation → E) (all : Prop) :
    SinglesActive model false frame (active all) owner ix covers able := by
  intro v _ x hx c _
  have eq : x = false := hx.1.2
  subst x
  exact ⟨ix (v, coord v c), (v, coord v c), ⟨rfl, Or.inl rfl, rfl, rfl⟩, rfl⟩

private theorem mismatch {E P D : Type} (ix : Operation → E)
    (nature : Bool → P) (full : P → D ⊕ (Object × Object) → Prop) :
    ¬ RecordsPairs model false frame (active False) owner ix covers nature full := by
  intro h
  have entry := (h false (Or.inl rfl) false (root false) (false,false) (false,true)).mpr
    ⟨ix (false,false), (false,false), ⟨rfl, Or.inl rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨_, ⟨axis,k⟩, ⟨_, ha, _, _⟩, hc, hd⟩ :=
    (h true (Or.inr trivial) false (root true) _ _).mp entry
  have eq : axis = true := ha.resolve_right id
  subst axis
  exact Bool.false_ne_true (Eq.trans (show false = k from hc) (Eq.symm (show true = k from hd)))

theorem tests : Control.Tests := by
  have allOn : Recurs model false frame (active True) owner id := by
    rintro u _ v _ x _ hv e ⟨o, _, _, hb, he⟩
    exact ⟨o, hv.1.2, Or.inr trivial, hb, he⟩
  have yes := byRecurrence model false frame (active True) owner id covers real whole
    able id entries inventoryOK (trialsOK id True) allOn simpleOK (intrinsicOK id True) fullIndex
  have seenBoth (d : Bool) : seen fixed false (some d) :=
    (PowerIndividuation.tests.1 fixed false d).mpr (Or.inr (Or.inl rfl))
  refine ⟨root, seenBoth, inventoryOK, simpleOK, fullIndex,
    fun a => ⟨intrinsicOK id a, trialsOK id a, singlesOK id a⟩, ?_, ?_, ?_, ?_,
    fun _ _ => mismatch id, allOn, yes, ?_⟩
  · intro v c
    refine ⟨(v, coord v c), ⟨Or.inl rfl, rfl⟩, ?_⟩
    rintro ⟨a,k⟩ ⟨h, hc⟩
    have eq : a = v := h.resolve_right id
    subst a
    exact Prod.ext rfl (Eq.symm hc)
  · intro v k
    refine ⟨(v,k), ⟨Or.inl rfl, rfl⟩, ?_⟩
    exact fun _ h => Prod.ext (h.1.resolve_right id) h.2
  · intro u _ v _ x _ hx k _
    exact ⟨(v,k), hx.1.2, Or.inl rfl, Eq.symm hx.1.2, rfl⟩
  · intro E ix identifies
    have no := mismatch ix id entries
    exact ⟨fun h => no (byRecurrence model false frame (active False) owner ix covers
        real whole able id entries inventoryOK (trialsOK ix False) h simpleOK
        (intrinsicOK ix False) identifies),
      fun h => no (bySingles model false frame (active False) owner ix covers real whole
        able id entries inventoryOK (trialsOK ix False) (singlesOK ix False) h simpleOK
        (intrinsicOK ix False) identifies)⟩
  · intro h
    have meet := singlesOK id True false (Or.inl rfl) false (root false)
    obtain ⟨e, ⟨p, hp, cp⟩, q, hq, dq⟩ := h false (Or.inl rfl) false (root false)
      (false,false) (true,true) (meet _ ⟨rfl, Or.inl rfl⟩) (meet _ ⟨rfl, Or.inl rfl⟩)
    have eq : p = q := hp.2.2.2.trans hq.2.2.2.symm
    have impossible := (yes false (Or.inl rfl) false (root false)
      (false,false) (true,true)).mpr ⟨e, p, hp, cp, eq.symm ▸ dq⟩
    exact impossible.2.elim Bool.false_ne_true Bool.false_ne_true

end TruthCore.Results.Causality.StableExercise
