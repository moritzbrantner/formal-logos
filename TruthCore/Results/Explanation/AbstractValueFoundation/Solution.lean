module

public import TruthCore.Explanation.AbstractValueFoundation
public import TruthCore.Results.Explanation.PSRStrength.Solution
public import TruthCore.Results.Causality.PurityCriteria.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.AbstractValueFoundation
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.PSRStrength
open TruthCore.German.Kant.CosmologicalInference (Ontic NecessaryAt ContingentAt)
open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.Round2Grounding (EsseCausesAreConcrete)
open TruthCore.Explanation.BruteContingencyParity
  (NoBruteContingentExistenceAt ContingentExistenceNotSelfExplained)

variable {W B F X R : Type}

/-! ## Laws of a value order with a realization law -/

/-- Lean-only. Under the categorical law with existence through realization, no
being is contingent at any world. -/
theorem categoricalCollapse (V : ValueAccount W B X) (hC : CategoricalLaw V)
    (hT : ExistenceThroughRealization V) : ∀ w b, ¬ ContingentAt V.ontic w b := by
  rintro w b ⟨he, v, -, hv⟩
  obtain ⟨x, hx, hi⟩ := (hT w b).1 he
  exact hv ((hT v b).2 ⟨x, (hC v x).2 ((hC w x).1 hx), hi⟩)

/-- Lean-only. With no best candidate and an asymmetric order, the categorical law
realizes nothing and the permissive law fails at every world. -/
theorem noBestLaws (V : ValueAccount W B X) (hN : NoBest V) (hA : AsymmetricValue V) :
    (CategoricalLaw V → ∀ w x, ¬ V.realized w x) ∧ (PermissiveLaw V → W → False) := by
  refine ⟨fun hC w x hx => ?_, fun hP w => ?_⟩
  · obtain ⟨y, hy⟩ := hN x
    have hb := (hC w x).1 hx
    by_cases hyx : y = x
    · rw [hyx] at hy
      exact hA x x hy hy
    · exact hA y x hy (hb y hyx)
  · obtain ⟨x, hx⟩ := (hP w).1
    obtain ⟨y, hy⟩ := hN x
    exact (hP w).2 x hx y hy

/-- Lean-only. With no best candidate, an asymmetric order and exclusive
realization, whatever is realized is ranked below a candidate that is not realized
there. Composes the #2162 no-best control. -/
theorem realizedAgainstOrder (V : ValueAccount W B X) (hN : NoBest V)
    (hA : AsymmetricValue V) (hE : ExclusiveRealization V) :
    ∀ w x, V.realized w x → ∃ y, V.better y x ∧ ¬ V.realized w y := by
  intro w x hx
  obtain ⟨y, -, hy⟩ :=
    TruthCore.Results.Causality.PurityCriteria.noBestSelectionAgainstFavouring
      (fun (_ : W) a b => V.better a b) (fun _ a b => V.better a b) (fun _ _ _ => Iff.rfl) w
      Set.univ (fun x _ => let ⟨y, hy⟩ := hN x; ⟨y, trivial, hy⟩) x trivial
  refine ⟨y, hy, fun hry => ?_⟩
  rw [hE w y x hry hx] at hy
  exact hA x x hy hy

/-- Lean-only. Under the permissive law with existence through realization, a being
that belongs to every undominated candidate exists at every world. -/
theorem valueNecessitated (V : ValueAccount W B X) (hP : PermissiveLaw V)
    (hT : ExistenceThroughRealization V) (b : B)
    (hb : ∀ x, Undominated V x → V.inhabits x b) (w : W) :
    V.ontic.ExistsAt w b ∧ NecessaryAt V.ontic w b := by
  have key : ∀ v, V.ontic.ExistsAt v b := fun v =>
    let ⟨x, hx⟩ := (hP v).1
    (hT v b).2 ⟨x, hx, hb x ((hP v).2 x hx)⟩
  exact ⟨key w, fun v _ => key v⟩

/-- Lean-only. Every arena with factive well-founded reasons at `w` and a contingent
truth there has a non-necessitated stop there. -/
theorem existsStop (A : Arena W B F) (w : W) (f : F) (hS : FactiveWellFoundedAt A w)
    (hc : Contingent A w f) : ∃ s, NonNecessitatedStop A w s := by
  revert hc
  refine hS.2.induction (C := fun f => Contingent A w f → ∃ s, NonNecessitatedStop A w s) f ?_
  intro f ih hc
  by_cases h : ∃ r, A.explains w r f ∧ NecessitatesAt A w r f
  · obtain ⟨r, her, hn⟩ := h
    exact ih r her (failure_transport (Access A) w (fun v => A.holds v r)
      (fun v => A.holds v f) hn (hS.1 w r f her).1 hc.2)
  · exact ⟨f, hc, fun r her hn => h ⟨r, her, hn⟩⟩

/-! ## The producer derivation -/

/-- Lean-only. Under factive well-founded reasons, the necessitating existence
principle for contingents and the producer premise, a contingent existent at `w`
gives a being `b`, a being `x` and a truth `s` such that `s` is an exercise by `b`
of causing `x`'s being, `s` is a reason for `x`'s existence, `b` exists at `w` and
`b`'s existence is not contingent at `w`. -/
theorem producerOfExercises (A : Arena W B F) (CausesIn : B → B → R → Prop) (esse : R)
    (w : W) (hSound : FactiveWellFoundedAt A w)
    (hNec : ContingentExistenceNecessitatedAt A w)
    (hEx : ContingentExistenceReasonsAreExercisesAt A CausesIn esse w)
    (hSome : SomeContingentExistenceAt A w) :
    ∃ b x s, ExerciseOf A CausesIn esse w s b x ∧ A.explains w s (A.exist x) ∧
      A.holds w (A.exist b) ∧ ¬ Contingent A w (A.exist b) := by
  obtain ⟨x0, hx0⟩ := hSome
  refine hSound.2.transGen.induction
    (C := fun f => IsExistenceFact A f → Contingent A w f →
      ∃ b x s, ExerciseOf A CausesIn esse w s b x ∧ A.explains w s (A.exist x) ∧
        A.holds w (A.exist b) ∧ ¬ Contingent A w (A.exist b)) (A.exist x0) ?_ ⟨x0, rfl⟩ hx0
  intro f ih hf hc
  obtain ⟨x, rfl⟩ := hf
  obtain ⟨r, her, hnr⟩ := hNec x hc
  have hrc : Contingent A w r := failure_transport (Access A) w (fun v => A.holds v r)
    (fun v => A.holds v (A.exist x)) hnr (hSound.1 w r _ her).1 hc.2
  by_cases hE : IsExistenceFact A r
  · exact ih r (Relation.TransGen.single her) hE hrc
  · obtain ⟨b, hb, hcause⟩ := hEx r x hrc hE her
    by_cases hbc : Contingent A w (A.exist b)
    · exact ih (A.exist b) (Relation.TransGen.head hb (Relation.TransGen.single her))
        ⟨b, rfl⟩ hbc
    · exact ⟨b, x, r, ⟨hb, hcause⟩, her, (hSound.1 w _ _ hb).1, hbc⟩

/-- **A necessary concretum from exercises.** Let the existence facts of the arena
agree with existence in the profile, reasons be factive and well-founded at `w`,
every contingent existence fact at `w` have a necessitating reason there, every
contingent truth that is no existence fact and is a reason for a being's existence
be an exercise by a being that causes that being's esse, and whatever causes esse be
concrete. If some being's existence is contingent at `w`, some concretum exists at
`w` and at every accessible world. -/
theorem necessaryConcreteOfExercises (m : Profile W B) (holds : W → F → Prop)
    (exist : B → F) (explains : W → F → F → Prop) (CausesIn : B → B → R → Prop) (esse : R)
    (w : W) (hCoh : Coherent (arenaOn m holds exist explains))
    (hSound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (hNec : ContingentExistenceNecessitatedAt (arenaOn m holds exist explains) w)
    (hEx : ContingentExistenceReasonsAreExercisesAt (arenaOn m holds exist explains)
      CausesIn esse w)
    (hConc : EsseCausesAreConcrete m CausesIn esse)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w) :
    NecessaryConcreteAt m w := by
  obtain ⟨b, x, s, ⟨-, hcause⟩, -, hbw, hnc⟩ :=
    producerOfExercises (arenaOn m holds exist explains) CausesIn esse w hSound hNec hEx hSome
  refine ⟨b, hConc b x hcause, (hCoh w b).1 hbw, fun v hv => ?_⟩
  by_contra hne
  exact hnc ⟨hbw, v, hv, fun h => hne ((hCoh v b).1 h)⟩

/-! ## Controls -/

namespace Control
open TruthCore.Explanation.AbstractValueFoundation.Control

/-- A relation that strictly raises a natural-number rank is well-founded. -/
theorem wf_of_rank {α : Type} (r : α → α → Prop) (rank : α → Nat)
    (h : ∀ a b, r a b → rank a < rank b) : WellFounded r :=
  Subrelation.wf (fun {a b} hab => h a b hab) (InvImage.wf rank Nat.lt_wfRel.wf)

/-- The rank used for every control. -/
def rank : Fact → Nat
  | .law => 0
  | .ex true => 1
  | .act => 2
  | .ex false => 3

theorem rooted_coherent (conc : Bool → Prop) : Coherent (rootedArena conc) :=
  fun _ _ => Iff.rfl

theorem rooted_sound (conc : Bool → Prop) : FactiveWellFoundedAt (rootedArena conc) false := by
  refine ⟨?_, wf_of_rank _ rank ?_⟩
  · rintro w r f ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨Or.inl rfl, rfl⟩
    · exact ⟨rfl, Or.inr rfl⟩
  · rintro a b ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide

theorem rooted_act_necessitates (conc : Bool → Prop) :
    NecessitatesAt (rootedArena conc) false .act (.ex false) :=
  fun _ _ h => Or.inr h

theorem rooted_nec (conc : Bool → Prop) :
    ContingentExistenceNecessitatedAt (rootedArena conc) false := by
  rintro x ⟨-, v, -, hv⟩
  cases x with
  | true => exact absurd (Or.inl rfl) hv
  | false => exact ⟨.act, ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, rooted_act_necessitates conc⟩

theorem rooted_exercises (conc : Bool → Prop) :
    ContingentExistenceReasonsAreExercisesAt (rootedArena conc) rootCauses () false := by
  rintro s x - hne ⟨-, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
  · exact absurd ⟨true, rfl⟩ hne
  · cases h
    exact ⟨true, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, rfl, rfl⟩

theorem rooted_some (conc : Bool → Prop) : SomeContingentExistenceAt (rootedArena conc) false :=
  ⟨false, Or.inr rfl, true, trivial, fun h => by cases h <;> contradiction⟩

theorem rooted_stop (conc : Bool → Prop) :
    PrimitiveExerciseStop (rootedArena conc) false .act := by
  refine ⟨⟨⟨rfl, true, trivial, fun h => Bool.noConfusion h⟩, ?_⟩, true, rfl, Or.inl ⟨rfl, rfl⟩⟩
  rintro r ⟨-, ⟨rfl, -⟩ | ⟨-, h⟩⟩ hn
  · exact Bool.noConfusion (hn true trivial (Or.inl rfl))
  · cases h

theorem rooted_cpsr (conc : Bool → Prop) : ContingentPSR (rootedArena conc) false := by
  rintro f ⟨hf, v, -, hv⟩
  cases f with
  | ex b =>
    cases b with
    | true => exact absurd (Or.inl rfl) hv
    | false => exact ⟨.act, rfl, Or.inr ⟨rfl, rfl⟩⟩
  | act => exact ⟨.ex true, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | law => exact absurd trivial hv

theorem direct_sound : FactiveWellFoundedAt directArena false := by
  refine ⟨?_, wf_of_rank _ rank ?_⟩
  · rintro w r f ⟨rfl, rfl⟩
    exact ⟨trivial, rfl⟩
  · rintro a b ⟨rfl, rfl⟩
    cases (false : Bool) <;> decide

theorem direct_not_nec : ¬ ContingentExistenceNecessitatedAt directArena false := by
  intro h
  obtain ⟨r, ⟨rfl, -⟩, hn⟩ := h false ⟨rfl, true, trivial, fun h => Bool.noConfusion h⟩
  exact Bool.noConfusion (hn true trivial trivial)

theorem direct_exercises :
    ContingentExistenceReasonsAreExercisesAt directArena noCauses () false := by
  rintro s x ⟨-, v, -, hv⟩ - ⟨rfl, -⟩
  exact absurd trivial hv

theorem bare_no_necessary (conc : Bool → Prop) : ¬ NecessaryConcreteAt (prof bareE conc) false := by
  rintro ⟨x, -, he, hn⟩
  have h2 : true = x := hn true trivial
  have h1 : false = x := he
  rw [← h1] at h2
  exact Bool.noConfusion h2

theorem direct_stop : BearerlessStop directArena false (.ex false) := by
  refine ⟨⟨⟨rfl, true, trivial, fun h => Bool.noConfusion h⟩, ?_⟩, ?_⟩
  · rintro r ⟨rfl, -⟩ hn
    exact Bool.noConfusion (hn true trivial trivial)
  · rintro ⟨b, h, -⟩
    cases h

theorem direct_cpsr : ContingentPSR directArena false := by
  rintro f ⟨hf, v, -, hv⟩
  cases f with
  | ex b =>
    have hb : false = b := hf
    subst hb
    exact ⟨.law, rfl, rfl⟩
  | act => exact absurd hf id
  | law => exact absurd trivial hv

theorem real_sound : FactiveWellFoundedAt realizationArena false := by
  refine ⟨?_, wf_of_rank _ rank ?_⟩
  · rintro w r f ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨trivial, rfl⟩
    · exact ⟨rfl, rfl⟩
  · rintro a b ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide

theorem real_nec : ContingentExistenceNecessitatedAt realizationArena false := by
  rintro x ⟨hx, -⟩
  have hb : false = x := hx
  subst hb
  exact ⟨.act, ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, fun _ _ h => h⟩

theorem real_not_exercises :
    ¬ ContingentExistenceReasonsAreExercisesAt realizationArena noCauses () false := by
  intro h
  obtain ⟨b, -, hc⟩ := h .act false ⟨rfl, true, trivial, fun h => Bool.noConfusion h⟩
    (fun ⟨b, hb⟩ => Fact.noConfusion hb) ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  exact hc

theorem real_stop : BearerlessStop realizationArena false .act := by
  refine ⟨⟨⟨rfl, true, trivial, fun h => Bool.noConfusion h⟩, ?_⟩, ?_⟩
  · rintro r ⟨-, ⟨rfl, -⟩ | ⟨-, h⟩⟩ hn
    · exact Bool.noConfusion (hn true trivial trivial)
    · cases h
  · rintro ⟨b, -, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> cases h

theorem real_cpsr : ContingentPSR realizationArena false := by
  rintro f ⟨hf, v, -, hv⟩
  cases f with
  | ex b =>
    have hb : false = b := hf
    subst hb
    exact ⟨.act, rfl, Or.inr ⟨rfl, rfl⟩⟩
  | act => exact ⟨.law, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | law => exact absurd trivial hv

theorem bare_some (actAt : Bool → Prop) (ex : Bool → Fact → Fact → Prop) :
    SomeContingentExistenceAt
      (arenaOn (prof bareE fun _ => True) (holdsOf bareE actAt) .ex ex) false :=
  ⟨false, rfl, true, trivial, fun h => Bool.noConfusion h⟩

end Control

open TruthCore.Explanation.AbstractValueFoundation.Control in
/-- The certificate of `ValueFoundationProfile`. -/
theorem valueFoundationProfile : ValueFoundationProfile := by
  refine ⟨fun _ _ _ V => categoricalCollapse V, fun _ _ _ V => noBestLaws V,
    fun _ _ _ V => realizedAgainstOrder V, ?_, ?_, ?_, ?_, fun _ _ _ A w f hS hc => existsStop A w f hS hc,
    ?_, ?_, ?_, ?_⟩
  · intro W B X V concrete
    refine ⟨fun hP hT b hb w => valueNecessitated V hP hT b hb w, ?_, ?_⟩
    · rintro ⟨hP, hT, b, hc, hb⟩ w
      exact ⟨b, hc, (valueNecessitated V hP hT b hb w).1, (valueNecessitated V hP hT b hb w).2⟩
    · rintro w ⟨hP, hT, -, hall⟩ ⟨-, -, b, hc, hb⟩
      have h := valueNecessitated V hP hT b hb w
      obtain ⟨-, v, hv, hne⟩ := hall b hc h.1
      exact hne (h.2 v hv)
  · intro W B X V hP hT w
    refine ⟨fun x hx => ?_, fun ⟨x, hx⟩ h => ?_⟩
    · obtain ⟨c, hc, hi⟩ := (hT w x).1 hx.1
      exact ⟨.intrinsic x, rfl, c, hc, hi, (hP w).2 c hc⟩
    · obtain ⟨c, hc, hi⟩ := (hT w x).1 hx.1
      exact h x (.intrinsic x) hx ⟨rfl, c, hc, hi, (hP w).2 c hc⟩ rfl
  · rintro W B R m CausesIn esse w ⟨⟨x, hxc, hxe⟩, p, hp, hall⟩ h
    exact hp (h p x (hall x hxc hxe))
  · intro W B F A w x r her hne hT
    exact hne (hT.2 r her)
  · refine ⟨⟨iff_of_true trivial (Control.rooted_coherent _), iff_of_true trivial (Control.rooted_sound _),
      iff_of_true trivial (Control.rooted_nec _), iff_of_true trivial (Control.rooted_exercises _),
      iff_of_true trivial (fun _ _ _ => trivial), iff_of_true trivial (Control.rooted_some _),
      iff_of_true trivial ⟨true, trivial, Or.inl rfl, fun _ _ => Or.inl rfl⟩⟩,
      Control.rooted_stop _, Control.rooted_cpsr _⟩
  · refine ⟨⟨iff_of_true trivial (Control.rooted_coherent _), iff_of_true trivial (Control.rooted_sound _),
      iff_of_true trivial (Control.rooted_nec _), iff_of_true trivial (Control.rooted_exercises _),
      iff_of_false id (fun h => Bool.noConfusion (h true false ⟨rfl, rfl⟩)),
      iff_of_true trivial (Control.rooted_some _), iff_of_false id ?_⟩, Control.rooted_stop _⟩
    rintro ⟨x, hx, -, hn⟩
    have hx' : x = false := hx
    subst hx'
    cases hn true trivial <;> contradiction
  · exact ⟨⟨iff_of_true trivial (fun _ _ => Iff.rfl), iff_of_true trivial Control.direct_sound,
      iff_of_false id Control.direct_not_nec, iff_of_true trivial Control.direct_exercises,
      iff_of_true trivial (fun _ _ h => h.elim), iff_of_true trivial (Control.bare_some _ _),
      iff_of_false id (Control.bare_no_necessary _)⟩, Control.direct_stop, Control.direct_cpsr⟩
  · exact ⟨⟨iff_of_true trivial (fun _ _ => Iff.rfl), iff_of_true trivial Control.real_sound,
      iff_of_true trivial Control.real_nec, iff_of_false id Control.real_not_exercises,
      iff_of_true trivial (fun _ _ h => h.elim), iff_of_true trivial (Control.bare_some _ _),
      iff_of_false id (Control.bare_no_necessary _)⟩, Control.real_stop, Control.real_cpsr⟩

end TruthCore.Results.Explanation.AbstractValueFoundation
