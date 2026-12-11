module

public import TruthCore.Explanation.ExistenceAncestry
public import TruthCore.Results.Explanation.AbstractValueFoundation.Solution
public import TruthCore.Results.Explanation.ValueSelection.Maxima.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.ExistenceAncestry

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.Round2Grounding (EsseCausesAreConcrete)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.AbstractValueFoundation.Control
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.ExistenceAncestry.Control
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ValueSelection.Example (changing isolatedD)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)

theorem ofProducers {W B F R : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop)
    (CausesIn : B → B → R → Prop) (esse : R) (w : W)
    (hSound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (hNec : ContingentExistenceNecessitatedAt (arenaOn m holds exist explains) w)
    (hEx : ContingentExistenceReasonsAreExercisesAt (arenaOn m holds exist explains)
      CausesIn esse w)
    (hConc : EsseCausesAreConcrete m CausesIn esse) :
    ContingentExistenceHasAncestor m holds exist explains w := by
  intro x hx
  let A := arenaOn m holds exist explains
  obtain ⟨r, hr, hcarry⟩ := hNec x hx
  have hc : Contingent A w r := failure_transport (Access A) w
    (fun v => holds v r) (fun v => holds v (exist x)) hcarry (hSound.1 w _ _ hr).1 hx.2
  by_cases he : IsExistenceFact A r
  · obtain ⟨y, rfl⟩ := he
    exact ⟨y, .single hr, Or.inr hc⟩
  · obtain ⟨y, hy, hcause⟩ := hEx r x hc he hr
    exact ⟨y, .head hy (.single hr), Or.inl (hConc y x hcause)⟩

/-- Pull the reason paths back to individuals, preserving their direction.
The start of every nonempty path is true by factivity on its first edge. -/
private theorem minimal {W B F : Type} (A : Arena W B F) (w : W)
    (hSound : FactiveWellFoundedAt A w) (P : B → Prop)
    (start : ∃ x, A.holds w (A.exist x) ∧ P x) :
    ∃ x, A.holds w (A.exist x) ∧ P x ∧
      ∀ y, Relation.TransGen (A.explains w) (A.exist y) (A.exist x) →
        A.holds w (A.exist y) ∧ ¬ P y := by
  obtain ⟨z, hz⟩ := start
  let before := fun y x => Relation.TransGen (A.explains w) (A.exist y) (A.exist x)
  have acc : Acc before z := TruthCore.Logic.RootDescent.acc_of_map A.exist
    (fun _ _ hp => hp) (hSound.2.transGen.apply (A.exist z))
  obtain ⟨x, ⟨hx, hpx⟩, hmin⟩ := TruthCore.Logic.RootDescent.acc_exists_minimal
    (P := fun y => A.holds w (A.exist y) ∧ P y) (fun _ _ => Classical.em _) acc hz
  refine ⟨x, hx, hpx, ?_⟩
  intro y hp
  have fact : ∀ r f, Relation.TransGen (A.explains w) r f → A.holds w r := by
    intro r f h
    induction h with
    | single hr => exact (hSound.1 w _ _ hr).1
    | tail _ _ ih => exact ih
  have hy := fact _ _ hp
  exact ⟨hy, fun hpy => hmin y hp ⟨hy, hpy⟩⟩

private theorem stable {W B F : Type} (A : Arena W B F) (w : W)
    (hCoh : Coherent A) (x : B) (hx : A.holds w (A.exist x))
    (hnc : ¬ Contingent A w (A.exist x)) : NecessaryAt A.ontic w x := by
  intro v hv
  by_contra hn
  exact hnc ⟨hx, v, hv, fun h => hn ((hCoh v x).1 h)⟩

private theorem firstConcrete {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hSound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w) :
    ∃ x, m.concrete x ∧ m.ontic.ExistsAt w x ∧ NecessaryAt m.ontic w x ∧
      ∀ y, m.concrete y → ¬ Relation.TransGen (explains w) (exist y) (exist x) := by
  let A := arenaOn m holds exist explains
  obtain ⟨z, hz⟩ := hSome
  obtain ⟨x, hx, hp, hmin⟩ := minimal A w hSound
    (fun y => m.concrete y ∨ Contingent A w (exist y)) ⟨z, hz.1, Or.inr hz⟩
  have hnc : ¬ Contingent A w (exist x) := by
    intro hc
    obtain ⟨y, path, hy⟩ := hEarlier x hc
    exact (hmin y path).2 hy
  exact ⟨x, hp.resolve_right hnc, (hCoh w x).1 hx, stable A w hCoh x hx hnc,
    fun y hy path => (hmin y path).2 (Or.inl hy)⟩

theorem necessaryConcrete {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hSound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w) :
    NecessaryConcreteAt m w := by
  obtain ⟨x, hc, he, hn, _⟩ :=
    firstConcrete m holds exist explains w hCoh hSound hEarlier hSome
  exact ⟨x, hc, he, hn⟩

theorem actualRoot {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hSound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (hPath : NecessarySupportHasReasonPath m w exist explains) :
    NecessaryActualRootAt m w := by
  obtain ⟨x, hc, he, hn, hmin⟩ :=
    firstConcrete m holds exist explains w hCoh hSound hEarlier hSome
  refine ⟨x, ⟨⟨hc, he⟩, ?_⟩, hn⟩
  intro y hy
  obtain ⟨b, hb, path⟩ := hPath x ⟨hc, he⟩ hn ⟨y, hy⟩
  exact hmin b hb.1 path

theorem bareGap {W B F X : Type} (V : ValueAccount W B X) (concrete : B → Prop)
    (grounds : W → B → B → Prop) (holds : W → F → Prop) (exist : B → F)
    (explains : W → F → F → Prop) (w : W)
    (hBare : BareValueFoundationAt V concrete w)
    (hCoh : Coherent (arenaOn ⟨V.ontic, concrete, grounds⟩ holds exist explains))
    (hSound : FactiveWellFoundedAt (arenaOn ⟨V.ontic, concrete, grounds⟩ holds exist explains) w) :
    AncestryGap ⟨V.ontic, concrete, grounds⟩ holds exist explains w := by
  let A := arenaOn (B := B) ⟨V.ontic, concrete, grounds⟩ holds exist explains
  obtain ⟨_, _, ⟨z, hcz, hez⟩, hall⟩ := hBare
  obtain ⟨_, v, hv, hnv⟩ := hall z hcz hez
  have hz : Contingent A w (exist z) :=
    ⟨(hCoh w z).2 hez, v, hv, fun h => hnv ((hCoh v z).1 h)⟩
  obtain ⟨x, _, hc, hmin⟩ := minimal A w hSound (fun y => Contingent A w (exist y))
    ⟨z, hz.1, hz⟩
  refine ⟨x, hc, ?_⟩
  intro y path
  obtain ⟨hy, hnc⟩ := hmin y path
  have hey := (hCoh w y).1 hy
  have hn := stable A w hCoh y hy hnc
  refine ⟨?_, hey, hn⟩
  intro hcy
  obtain ⟨_, u, hu, hnu⟩ := hall y hcy hey
  exact hnu (hn u hu)

/-- Worked application of the gap on any coherent profile. -/
theorem excludesAncestry {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hGap : AncestryGap m holds exist explains w) :
    ¬ ContingentExistenceHasAncestor m holds exist explains w := by
  intro h
  obtain ⟨x, hx, prior⟩ := hGap
  obtain ⟨y, path, hy⟩ := h x hx
  obtain ⟨habs, _, hn⟩ := prior y path
  obtain ⟨_, v, hv, hvn⟩ := hy.resolve_left habs
  exact hvn ((hCoh v y).2 (hn v hv))

private theorem sound (b : Bool) : FactiveWellFoundedAt (test b) false := by
  cases b
  · refine ⟨?_, AbstractValueFoundation.Control.wf_of_rank _
      AbstractValueFoundation.Control.rank ?_⟩
    · rintro w r f ⟨rfl, rfl, rfl⟩
      exact ⟨Or.inl rfl, Or.inr rfl⟩
    · rintro r f ⟨_, rfl, rfl⟩
      decide
  · exact AbstractValueFoundation.Control.rooted_sound (fun _ => True)

private theorem coverage (b : Bool) : ContingentPSR (test b) false := by
  cases b
  · rintro f ⟨hf, v, _, hv⟩
    cases f with
    | ex x =>
      cases x
      · exact ⟨.ex true, rfl, rfl, rfl⟩
      · exact absurd (Or.inl rfl) hv
    | act => exact False.elim hf
    | law => exact absurd trivial hv
  · exact AbstractValueFoundation.Control.rooted_cpsr (fun _ => True)

private theorem ancestry (b : Bool) :
    ContingentExistenceHasAncestor rooted (facts b) .ex (links b) false := by
  rintro x ⟨_, v, _, hv⟩
  cases x
  · refine ⟨true, ?_, Or.inl trivial⟩
    cases b
    · exact .single ⟨rfl, rfl, rfl⟩
    · exact .head (b := Fact.act) ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        (.single ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
  · exact absurd (Or.inl rfl) hv

theorem checks : AncestryControls := by
  refine ⟨?_, ⟨AbstractValueFoundation.Control.rooted_nec (fun _ => True), ?_⟩,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · intro b
    have hc : Coherent (test b) := fun _ _ => Iff.rfl
    have hs : SomeContingentExistenceAt (test b) false :=
      ⟨false, Or.inr rfl, true, trivial, fun h => by cases h <;> contradiction⟩
    have hp : NecessarySupportHasReasonPath rooted false .ex (links b) := by
      rintro x _ _ ⟨y, _, _, h⟩
      exact False.elim h
    exact ⟨hc, sound b, hs, coverage b, ancestry b, hp,
      actualRoot rooted (facts b) .ex (links b) false hc (sound b) (ancestry b) hs hp⟩
  · intro h
    obtain ⟨_, _, hc⟩ := h .act false ⟨rfl, true, trivial, fun h => Bool.noConfusion h⟩
      (fun ⟨b, hb⟩ => Fact.noConfusion hb) ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    exact hc
  · intro h
    obtain ⟨r, ⟨_, hr, _⟩, hn⟩ := h false
      ⟨Or.inr rfl, true, trivial, fun he => by cases he <;> contradiction⟩
    subst r
    have bad : rootedE true false := hn true trivial (Or.inl rfl)
    cases bad <;> contradiction
  · rintro s x _ hn ⟨_, hs, _⟩
    exact (hn ⟨true, hs⟩).elim
  · have hbare := ValueSelection.Maxima.maximaCertificate.2.2.2.1.2.1
    have hc : Coherent realizationArena := fun _ _ => Iff.rfl
    have hs := AbstractValueFoundation.Control.real_sound
    have hgap := bareGap (changing isolatedD) (fun _ => True) (fun _ _ _ => False)
      (holdsOf bareE (· = false)) .ex realizationReasons false hbare hc hs
    exact ⟨hbare, hc, hs, AbstractValueFoundation.Control.bare_some _ _,
      AbstractValueFoundation.Control.real_cpsr, AbstractValueFoundation.Control.real_nec,
      hgap, excludesAncestry _ _ _ _ _ hc hgap,
      AbstractValueFoundation.Control.bare_no_necessary _⟩
  · have hc : Coherent regress := fun _ _ => Iff.rfl
    have hf : Factive regress := fun _ _ _ h => ⟨h.1, h.1⟩
    have hs : SomeContingentExistenceAt regress false :=
      ⟨0, rfl, true, trivial, fun h => Bool.noConfusion h⟩
    have ha : ContingentExistenceHasAncestor chain causeOnly.holds id step false :=
      fun x _ => ⟨x + 1, .single ⟨rfl, rfl⟩, Or.inl trivial⟩
    have hn : ¬ NecessaryConcreteAt chain false := by
      rintro ⟨_, _, _, hall⟩
      exact Bool.noConfusion (show true = false from hall true trivial)
    exact ⟨hc, hf, hs, fun x _ => ⟨x + 1, ⟨rfl, rfl⟩, fun _ _ h => h⟩, ha,
      fun hw => hn (necessaryConcrete chain causeOnly.holds id step false hc ⟨hf, hw⟩ ha hs),
      hn⟩

end TruthCore.Results.Explanation.ExistenceAncestry
