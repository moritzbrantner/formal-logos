module

public import TruthCore.Results.Causality.UniformPortion.Applications

/-! A check on what the middle-unit test distinguishes in the worked
example. The observer retains both halves, the middle and their host.
A common part of the two overlapping units need not itself divide. -/
@[expose] public section

namespace TruthCore.Results.Causality.UniformPortion.Decisions
open TruthCore.Causality.UniformPortion
open TruthCore.Causality.UniformPortion.Control
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Ontology.Spatiotemporal (Frame)
open TruthCore.Explanation.InquiryPresence (Permitted)

/-- The same reported parts and endpoints in each interpretation. -/
def Study.observation (d : Study) : Prop :=
  d.bounds d.F.whole = (0,2) ∧ d.middle ∧
  (∃ x, d.part x d.F.whole ∧ d.bounds x = (0,1)) ∧
  (∃ x, d.part x d.F.whole ∧ d.bounds x = (1,2))

/-- For any such study, the actual middle component already suffices
for the local exclusion. No uniformity or coverage hypothesis. -/
theorem excludeLeft (d : Study) (bg : d.background) (obs : d.observation)
    (p : d.B) (hp : d.part p d.F.whole) (left : d.bounds p = (0,1)) :
    ¬ ActualRoot d.m () p := by
  obtain ⟨_, _, ground, unite, _, _, _, material, make, _⟩ := bg
  obtain ⟨_, ⟨c, hc, middle⟩, _⟩ := obs
  have shared : ∃ i, Within i (d.bounds p) ∧ Within i (d.bounds c) := by
    refine ⟨(1/2,1), ?_⟩
    rw [left,middle]
    norm_num [Within]
  obtain ⟨z, hz, _, _, inside⟩ := material p c _ hp hc shared
  have ne : z ≠ p := by
    intro eq
    rw [eq,left,middle] at inside
    norm_num [Within] at inside
  obtain ⟨y, distinct, cause⟩ := unite p (make z p (hz.resolve_left ne) ne)
  exact fun root => root.2 y (ground y p distinct root.1 cause)

namespace Quarter

def mark (v : ℝ) : Prop :=
  v = 0 ∨ v = 1/2 ∨ v = 1 ∨ v = 3/2 ∨ v = 2

abbrev Piece := { p : Span // Within p (0,2) ∧ mark p.1 ∧ mark p.2 }
def inside (p x : Piece) := Within p.val x.val ∧ p ≠ x
def complex (p : Piece) := ∃ z, inside z p
noncomputable def first : Piece := ⟨(0,1/2), by norm_num [Within, mark]⟩
noncomputable def host : Piece := ⟨(0,2), by norm_num [Within, mark]⟩

noncomputable def order : GradesFrame Unit Piece Unit Bool :=
  TruthCore.Causality.CartesianAdequacy.gradesOf (fun _ _ => True)
    (fun _ y x => y = first ∧ x ≠ first) (fun c x _ => c = first ∧ x ≠ first) false

noncomputable def picture : Profile Unit Piece where
  ontic := ⟨⟨fun _ _ => True⟩, fun _ _ => True, fun _ c x => c = first ∧ x ≠ first⟩
  concrete := fun _ => True
  grounds := fun _ c x => c = first ∧ x ≠ first

noncomputable def frame : Frame Piece where
  Region := Span
  locatedAt x r := x.val = r
  related x y := x = y
  partOf x y := x = y ∨ inside x y
  whole := host

noncomputable def trial : Study :=
  ⟨Piece, picture, order, frame, inside, complex, Subtype.val, fun _ _ => False, fun _ => False⟩

private theorem atom : ¬ complex first := by
  rintro ⟨z, ⟨l,m,r⟩, ne⟩
  change 0 ≤ z.val.1 at l
  change z.val.2 ≤ 1/2 at r
  obtain ⟨_, hl, hr⟩ := z.property
  apply ne
  apply Subtype.ext
  apply Prod.ext
  · change z.val.1 = 0
    rcases hl with h|h|h|h|h <;> linarith
  · change z.val.2 = 1/2
    rcases hr with h|h|h|h|h <;> linarith

private theorem common : CommonMaterial inside Subtype.val := by
  rintro p q x _ _ ⟨i, ⟨lp, mi, rp⟩, lq, _, rq⟩
  let a := max p.val.1 q.val.1
  let b := min p.val.2 q.val.2
  have ab : a < b := lt_of_le_of_lt (max_le lp lq) (lt_of_lt_of_le mi (le_min rp rq))
  have ma : mark a := by
    rcases le_total p.val.1 q.val.1 with h|h
    · simpa only [a, max_eq_right h] using q.property.2.1
    · simpa only [a, max_eq_left h] using p.property.2.1
  have mb : mark b := by
    rcases le_total p.val.2 q.val.2 with h|h
    · simpa only [b, min_eq_left h] using p.property.2.2
    · simpa only [b, min_eq_right h] using q.property.2.2
  let z : Piece := ⟨(a,b), ⟨le_trans p.property.1.1 (le_max_left _ _), ab,
    le_trans (min_le_left _ _) p.property.1.2.2⟩, ma, mb⟩
  have hp : Within z.val p.val := ⟨le_max_left _ _, ab, min_le_left _ _⟩
  have hq : Within z.val q.val := ⟨le_max_right _ _, ab, min_le_right _ _⟩
  exact ⟨z, (eq_or_ne z p).imp_right fun n => ⟨hp,n⟩,
    (eq_or_ne z q).imp_right fun n => ⟨hq,n⟩, hp, hq⟩

theorem control :
    trial.background ∧ trial.observation ∧ trial.locatedN1 ∧ trial.partN1 ∧
    ActualRoot picture () first ∧ inside first host ∧ ¬ trial.dependent ∧
    ¬ trial.sufficient ∧ ¬ trial.covered := by
  let l : Piece := ⟨(0,1), by norm_num [Within,mark]⟩
  let c : Piece := ⟨(1/2,3/2), by norm_num [Within,mark]⟩
  let r : Piece := ⟨(1,2), by norm_num [Within,mark]⟩
  have ih : inside first host := ⟨first.property.1, by norm_num [first,host]⟩
  have root : ActualRoot picture () first :=
    ⟨⟨trivial,trivial⟩, fun _ h => h.2.2.2 rfl⟩
  have top : ∀ r x, IsMaximumIn order.InAct order.MoreIn r x → x = first :=
    fun _ _ h => Classical.byContradiction fun ne => h.2 first ⟨rfl,ne⟩
  have bg : trial.background := by
    refine ⟨⟨first,root⟩, fun _ _ => trivial, fun _ _ _ _ h => ⟨trivial,trivial,h⟩,
      ?_, fun _ _ h ne => Or.resolve_left h ne, fun p _ h _ => ⟨p,h⟩,
      ⟨first,host,trivial,trivial,ih.2⟩, common, fun z _ h _ => ⟨z,h⟩,
      fun _ h => False.elim h, fun _ _ _ h => False.elim h,
      ?_, fun _ => ⟨first, trivial, fun _ h => h.2 rfl⟩, fun _ _ _ => trivial,
      fun _ _ _ _ _ h _ => h⟩
    · intro p h
      have ne : p ≠ first := fun e => atom (e ▸ h)
      exact ⟨first,Ne.symm ne,rfl,ne⟩
    · intro k y hy x ne _
      exact ⟨top k y hy, fun e => ne (e.trans (top k y hy).symm)⟩
  have fail : ¬ trial.dependent := fun h => by
    obtain ⟨_,_,cause⟩ := h first host ih trivial
    exact cause.2 rfl
  refine ⟨bg, ⟨rfl, ⟨c, ⟨c.property.1, by change c ≠ host; norm_num [host,c]⟩, rfl⟩,
    ⟨l, ⟨l.property.1, by change l ≠ host; norm_num [host,l]⟩, rfl⟩,
    ⟨r, ⟨r.property.1, by change r ≠ host; norm_num [host,r]⟩, rfl⟩⟩,
    fun _ _ => ⟨_,rfl⟩, fun x _ => (eq_or_ne x host).imp_right fun n => ⟨x.property.1,n⟩,
    root, ih, fail, ?_, fun cv => fail (trial.consequences bg cv).1⟩
  intro h
  obtain ⟨_, impossible⟩ := h (fun _ => False)
    (fun y hy _ _ remote _ => remote host (show inside y host from (top _ y hy).symm ▸ ih))
  exact impossible

end Quarter

/-- The extra observation now agrees. The same three decisions remain
open on the two studies even after admitting actual halves
and middle, common material and an actual root. -/
theorem beyondThePair :
    ∃ d : Bool → Study,
      (∀ s, (d s).background ∧ (d s).observation ∧ (d s).locatedN1) ∧
      (∀ a, Permitted Set.univ (fun s => (d s).dependent) a) ∧
      (∀ a, Permitted Set.univ (fun s => (d s).sufficient) a) ∧
      (∀ a, Permitted Set.univ (fun s => (d s).partN1) a) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, u, l, c, hu, hl, hc,
    lp, cp, proper, internal, _, _, _⟩ := continuousCase
  obtain ⟨⟨_, ⟨root, act, ground, unite, _, _, rest⟩, _, cover, _⟩, _⟩ := samples
  have bg : (intervals u).background :=
    ⟨root,act,ground,unite,proper,internal,rest⟩
  let r : Item := ⟨(1,2), .inl (by norm_num [Within])⟩
  have rp : sub r u := by
    refine ⟨?_,fun h => ?_⟩
    · rw [hu]
      norm_num [r,Within]
    · rw [← h] at hu
      norm_num [r] at hu
  have obs : (intervals u).observation := ⟨hu, ⟨c,cp,hc⟩, ⟨l,lp,hl⟩, ⟨r,rp,rfl⟩⟩
  obtain ⟨dep, suff, no⟩ := (intervals u).consequences bg cover
  obtain ⟨other, same, located, all, _, _, noDep, noName, _⟩ := Quarter.control
  let d : Bool → Study := fun s => if s then intervals u else Quarter.trial
  have mixed := TruthCore.Results.Explanation.InquiryPresence.inquiry.2.1
  refine ⟨d, ?_, mixed _ _ _ ⟨true,trivial,dep⟩ ⟨false,trivial,noDep⟩,
    mixed _ _ _ ⟨true,trivial,suff⟩ ⟨false,trivial,noName⟩,
    mixed _ _ _ ⟨false,trivial,all⟩ ⟨true,trivial,no⟩⟩
  rintro (_|_)
  · exact ⟨other,same,located⟩
  · exact ⟨bg,obs,fun _ _ => ⟨_,rfl⟩⟩

end TruthCore.Results.Causality.UniformPortion.Decisions
