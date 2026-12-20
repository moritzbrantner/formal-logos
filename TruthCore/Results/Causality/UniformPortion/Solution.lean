module

public import TruthCore.Causality.UniformPortion
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace TruthCore.Results.Causality.UniformPortion
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.ComponentFirstness
open TruthCore.Causality.ComponentDependence
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Mereology.UniversalFusionBoundary
open TruthCore.Ontology.Spatiotemporal (Frame PartOfSpacetime Located)
open TruthCore.Ontology.Naturalism
open TruthCore.Ontology.NaturalismContrasts
open TruthCore.Ontology.NaturalismConsequences
open TruthCore.Causality.UniformPortion
open TruthCore.Causality.ActPriorityThetaEight (ActInBeingAndPotencyMakeComposite)
open TruthCore.Causality.Round2Grounding (ParticipatedEsseHasDistinctCause)
open TruthCore.German.Kant.CosmologicalInference (Ontic)

/-- Move a proper positive interval a little towards a free end. Its
translate overlaps it but omits some of it. No ontology is used here. -/
private theorem slide {p x : Span} (hp : Within p x) (proper : p ≠ x) :
    ∃ y, Within y x ∧ y.2 - y.1 = p.2 - p.1 ∧
      (∃ i, Within i p ∧ Within i y) ∧ ¬ Within p y := by
  obtain ⟨a, b⟩ := p
  obtain ⟨l, r⟩ := x
  obtain ⟨ha, hab, hb⟩ := hp
  change l ≤ a at ha
  change a < b at hab
  change b ≤ r at hb
  rcases ha.eq_or_lt with e | gap
  · have gap : b < r := hb.lt_of_ne (fun h => proper (Prod.ext e.symm h))
    obtain ⟨u, hu, small⟩ := exists_between (lt_min (sub_pos.mpr hab) (sub_pos.mpr gap))
    obtain ⟨size, room⟩ := lt_min_iff.mp small
    refine ⟨(a + u, b + u), ?_, ?_, ⟨(a + u,b), ?_, ?_⟩, ?_⟩
    · exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
    · dsimp; linarith
    · exact ⟨by dsimp; linarith, by dsimp; linarith, le_rfl⟩
    · exact ⟨le_rfl, by dsimp; linarith, by dsimp; linarith⟩
    · exact fun h => (not_le_of_gt (lt_add_of_pos_right a hu)) h.1
  · obtain ⟨u, hu, small⟩ := exists_between (lt_min (sub_pos.mpr hab) (sub_pos.mpr gap))
    obtain ⟨size, room⟩ := lt_min_iff.mp small
    refine ⟨(a - u, b - u), ?_, ?_, ⟨(a,b - u), ?_, ?_⟩, ?_⟩
    · exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
    · dsimp; linarith
    · exact ⟨le_rfl, by dsimp; linarith, by dsimp; linarith⟩
    · exact ⟨by dsimp; linarith, by dsimp; linarith, le_rfl⟩
    · exact fun h => (not_le_of_gt (sub_lt_self b hu)) h.2.2

theorem crossing {B : Type} (part : B → B → Prop) (atSpan : B → Span)
    (material : CommonMaterial part atSpan) (p x : B) (hp : part p x)
    (uniform : Uniform part atSpan p x) : ∃ z, part z p ∧ z ≠ p := by
  obtain ⟨y, hy, width, overlap, misses⟩ := slide uniform.1 uniform.2.1
  obtain ⟨q, hq, rfl⟩ := uniform.2.2 y hy width
  obtain ⟨z, hz, _, _, h⟩ := material p q x hp hq overlap
  have ne : z ≠ p := fun e => misses (e ▸ h)
  exact ⟨z, hz.resolve_left ne, ne⟩

theorem dependence {W B T R : Type} (G : GradesFrame W B T R)
    (part : B → B → Prop) (atSpan : B → Span) (pot : B → R → Prop)
    (received composite : B → Prop)
    (cover : Coverage part atSpan pot received)
    (material : CommonMaterial part atSpan)
    (make : PartMakesComposite part composite)
    (take : ParticipatedEsseHasDistinctCause received G.CausesIn G.esse)
    (mixed : ActInBeingAndPotencyMakeComposite G.InAct pot G.esse composite)
    (unite : CompositeHasAUnitingCauseReading composite G.CausesIn G.esse) :
    DependentComponents G part := by
  intro p x hp ha
  rcases cover p x hp with ((⟨r, hr⟩ | taken) | uniform)
  · exact unite p (mixed p r ha hr)
  · exact take p taken
  · obtain ⟨z, hz, ne⟩ := crossing part atSpan material p x hp uniform
    exact unite p (make z p hz ne)

theorem witness {W B T R : Type} (m : Profile W B) (w : W)
    (G : GradesFrame W B T R) (part : B → B → Prop) (composite : B → Prop)
    (existsRoot : ActualRootExistsAt m w)
    (existing : ExistingInActAt m.ontic G.InAct G.esse w)
    (ground : EsseCauseIsActualConcreteGround m w G.CausesIn G.esse)
    (unite : CompositeHasAUnitingCauseReading composite G.CausesIn G.esse)
    (dep : DependentComponents G part) :
    ExistingSimpleRemote m.ontic part composite w := by
  obtain ⟨s, root⟩ := existsRoot
  have no : ¬ DistinctCause (fun c y => G.CausesIn c y G.esse) s :=
    fun ⟨c, ne, h⟩ => root.2 c (ground c s ne root.1 h)
  exact ⟨s, root.1.2, fun h => no (unite s h),
    fun x hp => no (dep s x hp (existing s root.1.2))⟩

theorem againstPart {W B : Type} (o : Ontic W B) (F : Frame B) (w : W)
    (part : B → B → Prop) (composite : B → Prop)
    (candidate : ExistingSimpleRemote o part composite w)
    (proper : ExistingProperPartsAreComponents o F part w)
    (internal : ExistingComponentsMakeWholeComposite o F part composite w)
    (two : TwoExist o w) :
    ExistenceNaturalismFails o (PartOfSpacetime F) w := by
  intro allParts
  exact TruthCore.Results.Ontology.NaturalismContrasts.Exclusion.noExistingSimpleRemote
    o F part composite w allParts proper internal two candidate

open TruthCore.Causality.UniformPortion.Control

theorem continuousCase : Control.ContinuousCase := by
  have positive : ∀ {p x : Item}, Within p.val x.val → Within x.val (0,2) := by
    intro p x h
    rcases x.property with hx | hx
    · exact hx
    · rw [hx] at h
      simp only [Within] at h
      obtain ⟨hl, hm, hr⟩ := h
      linarith
  have inside : ∀ {p x : Span}, Within p x → Within x (0,2) → Within p (0,2) :=
    fun h k => ⟨le_trans k.1 h.1, h.2.1, le_trans h.2.2 k.2.2⟩
  have material : CommonMaterial sub Subtype.val := by
    rintro p q x hp _ ⟨i, ip, iq⟩
    let z : Item := ⟨i, .inl (inside ip (inside hp.1 (positive hp.1)))⟩
    exact ⟨z, (eq_or_ne z p).imp_right fun ne => ⟨ip, ne⟩,
      (eq_or_ne z q).imp_right fun ne => ⟨iq, ne⟩, ip, iq⟩
  have make : PartMakesComposite sub made := fun z _ h _ => ⟨z,h⟩
  have cv : Coverage sub Subtype.val (fun _ (_ : Bool) => False) (fun _ => False) := by
    intro p x hp
    refine .inr ⟨hp.1, fun h => hp.2 (Subtype.ext h), ?_⟩
    intro y hy size
    let q : Item := ⟨y, .inl (inside hy (positive hp.1))⟩
    refine ⟨q, ⟨hy, ?_⟩, rfl⟩
    intro e
    change q.val.2 - q.val.1 = p.val.2 - p.val.1 at size
    rw [e] at size
    obtain ⟨h, _, k⟩ := hp.1
    exact hp.2 (Subtype.ext (Prod.ext (by linarith) (by linarith)))
  have unite : CompositeHasAUnitingCauseReading made supply.CausesIn supply.esse := by
    rintro x ⟨p,hp⟩
    have ne : x ≠ outside := fun e => by
      have h := positive hp.1
      rw [e] at h
      exact (lt_irrefl (0 : ℝ)) h.2.1
    exact ⟨outside, Ne.symm ne, rfl, ne⟩
  have dep := dependence supply sub Subtype.val _ _ made cv material make
    (fun _ h => False.elim h) (fun _ _ _ h => False.elim h) unite
  have root : ActualRoot scene () outside :=
    ⟨⟨trivial, trivial⟩, fun _ h => h.2.2.2 rfl⟩
  have existing : ExistingInActAt scene.ontic supply.InAct supply.esse () := fun _ _ => trivial
  have ground : EsseCauseIsActualConcreteGround scene () supply.CausesIn supply.esse :=
    fun _ _ _ _ h => ⟨trivial, trivial, h⟩
  have candidate := witness scene () supply sub made ⟨outside,root⟩ existing ground unite dep
  let u : Item := ⟨(0,2), .inl (by norm_num [Within])⟩
  let a : Item := ⟨(0,1), .inl (by norm_num [Within])⟩
  let c : Item := ⟨(1/2,3/2), .inl (by norm_num [Within])⟩
  have ha : sub a u := ⟨by norm_num [a,u,Within], by norm_num [a,u]⟩
  have hc : sub c u := ⟨by norm_num [c,u,Within], by norm_num [c,u]⟩
  have proper : ExistingProperPartsAreComponents scene.ontic (world u) sub () :=
    fun _ _ h ne => Or.resolve_left h ne
  have internal : ExistingComponentsMakeWholeComposite scene.ontic (world u) sub made () :=
    fun x _ h _ => ⟨x,h⟩
  have two : TwoExist scene.ontic () := ⟨a,u,trivial,trivial,ha.2⟩
  refine ⟨material, make, cv, ?_, unite, dep, root, existing, ground, candidate,
    u, a, c, rfl, rfl, rfl, ha, hc, proper, internal, two,
    againstPart scene.ontic (world u) () sub made candidate proper internal two, ?_⟩
  · intro split
    rcases split a u ha with ⟨_, h⟩ | h <;> exact h
  · exact fun _ _ => ⟨_, rfl⟩

theorem atomicCase : Control.AtomicCase := by
  have left : site (atom false) = (0,1) := by simp [site,atom]
  have right : site (atom true) = (1,2) := by simp [site,atom]
  have both : site whole = (0,2) := by simp [site,whole]
  have missed : ∀ p : Body, site p ≠ (1/2,3/2) := by
    intro p e
    have fst := congrArg Prod.fst e
    by_cases h : false ∈ p.val <;> norm_num [site,h] at fst
  have classify : ∀ p x : Body, p < x → p = atom false ∨ p = atom true := by
    intro p x h
    have single (b : Bool) (hb : b ∈ p.val) (other : (!b) ∉ p.val) :
        p = atom b := by
      apply Subtype.ext
      apply Set.ext
      intro c
      change c ∈ p.val ↔ c = b
      cases b <;> cases c <;> simp_all
    by_cases hf : false ∈ p.val
    · by_cases ht : true ∈ p.val
      · exact (h.2 (fun b _ => by cases b <;> assumption)).elim
      · exact .inl (single false hf ht)
    · refine .inr (single true ?_ hf)
      obtain ⟨b,hb⟩ := p.property
      cases b
      · exact (hf hb).elim
      · exact hb
  have material : CommonMaterial (fun p x : Body => p < x) site := by
    rintro p q x hp hq ⟨i, ip, iq⟩
    have eq : p = q := by
      rcases classify p x hp with rfl | rfl <;> rcases classify q x hq with rfl | rfl
      · rfl
      · rw [left] at ip
        rw [right] at iq
        exact (not_lt_of_ge (le_trans ip.2.2 iq.1) ip.2.1).elim
      · rw [right] at ip
        rw [left] at iq
        exact (not_lt_of_ge (le_trans iq.2.2 ip.1) ip.2.1).elim
      · rfl
    subst q
    have self : Within (site p) (site p) :=
      ⟨le_rfl, lt_of_le_of_lt ip.1 (lt_of_lt_of_le ip.2.1 ip.2.2), le_rfl⟩
    exact ⟨p, .inl rfl, .inl rfl, self, self⟩
  have lt := TruthCore.Results.Causality.ComponentDependence.comparison.2.1
  refine ⟨TruthCore.Results.Causality.ComponentDependence.repair, left, right, both,
    Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num), missed, material,
    fun z _ h _ => ⟨z,h⟩, ?_, fun _ _ _ _ => trivial, fun _ _ => ⟨_,rfl⟩,
    fun _ _ h n => lt_of_le_of_ne h n, fun p _ h _ => ⟨p,h⟩,
    ⟨atom false,whole,trivial,trivial,ne_of_lt lt⟩,
    ⟨atom false,trivial,rfl,Ne.symm (ne_of_lt lt)⟩, ?_, fun _ h => h, ?_⟩
  · intro uni
    obtain ⟨p, _, eq⟩ := uni.2.2 (1/2,3/2) (by rw [both]; norm_num [Within])
      (by rw [left]; norm_num)
    exact missed p eq
  · exact fun _ _ h => h.2 h.1
  · intro all
    exact (all (atom false) (atom false) ⟨rfl, Ne.symm (ne_of_lt lt)⟩ lt.le).2 rfl

end TruthCore.Results.Causality.UniformPortion
