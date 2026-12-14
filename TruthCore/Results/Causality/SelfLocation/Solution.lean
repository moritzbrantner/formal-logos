module

public import TruthCore.Causality.SelfLocation
public import TruthCore.Results.Causality.EndSetting.Applications

@[expose] public section
namespace TruthCore.Results.Causality.SelfLocation
open TruthCore.Causality.SelfLocation
open TruthCore.Causality.EndSetting (Direction Conflicts Uptake)
open TruthCore.Causality.EsseCauseEfficiency (EfficiencyProfile)
open TruthCore.Causality.GiverAccess (givers Access)
open TruthCore.Logic.CorrectionCriterion (AdmitsCriterion)

private theorem track {B P R : Type} {q : EfficiencyProfile B P R}
    {pa : B → Prop} {tot : B → B → R → Prop} {trial : B → Set B → Prop}
    {plan : Plan B} {choose : B → B → Set B → Prop}
    (dir : Direction q pa tot trial choose) (probes : Protocol q pa trial plan)
    {x g : B} (hx : q.InAct x q.esse) (hp : pa x) (hg : g ∈ givers q tot x)
    (a d : B) (i : Bool) :
    a ∈ response plan choose x d i ↔ g ∈ changes (plan x a i) := by
  obtain ⟨before, after, _⟩ := probes x hx hp a i
  have h := dir x hx hp g hg d
  exact and_congr (h _ after).symm (not_congr (h _ before).symm)

theorem accessByChanges {B P R D C : Type}
    (q : EfficiencyProfile B P R) (Participated : B → Prop)
    (Total : B → B → R → Prop) (Has : B → D → Prop) (wisdom : D)
    (InPotency : B → R → Prop) (trial : B → Set B → Prop)
    (plan : Plan B) (choose : B → B → Set B → Prop)
    (only : B → Set B → C) (App Ground : B → C → Prop)
    (hDir : Direction q Participated Total trial choose)
    (hPlan : Protocol q Participated trial plan)
    (hIso : Isolation q Participated Total plan)
    (hRead : Reading q Participated Total Has wisdom InPotency plan choose only App Ground) :
    Access q Participated Total Has wisdom InPotency only App Ground := by
  -- Treat each set of switchers in a giver's comparisons as one
  -- derived assignment. Every giver belongs to it.
  let derived (x : B) (S : Set B) :=
    ∃ a ∈ givers q Total x, ∃ i, S = changes (plan x a i)
  let yes (_ _ : B) (_ : Set B) := True
  have follows : Direction q Participated Total derived yes := by
    intro x hx hp g hg d S hS
    obtain ⟨a, ha, i, rfl⟩ := hS
    have switched := (track hDir hPlan hx hp ha a d i).mpr (hPlan x hx hp a i).2.2
    exact iff_true_intro ((track hDir hPlan hx hp hg a d i).mp switched)
  have separates : Conflicts q Participated Total derived := by
    intro x hx hp g hg
    refine ⟨_, _, ⟨g, hg, false, rfl⟩, ⟨g, hg, true, rfl⟩, ?_⟩
    intro b l r
    apply hIso x hx hp g hg b
    intro i
    cases i
    · exact l.mpr (hPlan x hx hp g false).2.2
    · exact r.mpr (hPlan x hx hp g true).2.2
  apply EndSetting.accessFromDirection q Participated Total Has wisdom InPotency derived yes
    only App Ground follows separates
  intro g x act wise hx hp hg
  obtain ⟨d, read⟩ := hRead g x act wise hx hp hg
  refine ⟨d, ?_⟩
  intro S hS _
  obtain ⟨a, ha, i, rfl⟩ := hS
  have eq := EndSetting.uniqueBeforeUptake q Participated Total derived yes
    follows separates x hx hp ha hg
  subst a
  have simplify (U : Set B) : TruthCore.Causality.EndSetting.matchesEnd U (yes x d U) = U :=
    Set.ext fun _ => ⟨fun h => h.mpr trivial, fun h => iff_true_intro h⟩
  rw [simplify]
  exact read i ((track hDir hPlan hx hp hg g d i).mpr (hPlan x hx hp g i).2.2)

theorem location : LocationLaw := by
  intro B P R E q pa tot trial plan choose passive App Ground dir probes x hx hp g hg d ans
  have answerAt (a : B) (i : Bool) : a ∈ ans i ↔ g ∈ changes (plan x a i) :=
    track dir probes hx hp hg a d i
  have yes (i : Bool) := (answerAt g i).mpr (probes x hx hp g i).2.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro admits a same changesAll
    have inv := (Logic.CorrectionCriterion.characterization.1 _ _ _ _).mp admits
    have eq : (fun i => a ∈ ans i) = (fun i => g ∈ ans i) :=
      funext fun i => propext (iff_of_true ((answerAt a i).mpr (changesAll i)) (yes i))
    exact (inv a g (Prod.ext same eq)).mpr rfl
  · intro unique
    refine ⟨fun p => p.1 = passive g ∧ ∀ i, p.2 i, ?_⟩
    intro a
    exact ⟨fun h => unique a h.1 (fun i => (answerAt a i).mp (h.2 i)),
      fun e => by subst a; exact ⟨rfl, yes⟩⟩
  · exact fun h a eq sw => h a eq fun i ap gr => (answerAt a i).mpr (sw i ap gr)
  · exact fun h a eq ok => h a eq fun i ap gr => (answerAt a i).mp (ok i ap gr)

open TruthCore.Causality.GiverAccess.Control
open TruthCore.Causality.EndSetting.Control
open TruthCore.Causality.SelfLocation.Control
open TruthCore.Case.Catholicism (TransferRole)

private theorem edge : TransferRole.source ∈ givers q total .producer :=
  ⟨⟨rfl, Or.inl ⟨rfl, by decide⟩⟩, rfl, rfl, rfl⟩

private theorem dir : directs .source admitted := by
  intro _ _ _ g hg _ _ _
  have eq : g = .source := hg.2.1
  subst g
  exact Iff.rfl

private theorem planOK (r : Bool) :
    Protocol q participates (fun _ => admitted) (probes r) := by
  have single (a : Role) (h : a ≠ .source) : admitted {a} := ⟨a, h, Or.inl rfl⟩
  have withoutProducer : admitted ({TransferRole.producer} : Set Role)ᶜ := ⟨.producer, by decide, Or.inr rfl⟩
  have s := single .supporter (by decide)
  have t := single .recipient (by decide)
  have p := single .producer (by decide)
  intro x _ _ a i
  cases r <;> cases a <;> cases i <;>
    simp [probes, first, second, changes, withoutProducer, s, t, p]

private theorem iso (r : Bool) : Isolation q participates total (probes r) := by
  intro x _ _ g hg b sw
  have eq : g = .source := hg.2.1
  subst g
  have l := sw false
  have h := sw true
  cases b <;> simp [probes, first, second, changes] at l h ⊢

private theorem grasp (r : Bool) :
    Reading q participates total (has joint) () potency (probes r) (policy .source)
      claim (app joint) (basis joint) := by
  intro g x _ _ _ hx hg
  have eq : g = .source := hg.2.1
  change x = .producer at hx
  subst g x
  have L : changes first = left := by
    ext a
    change a ∈ changes first ↔ left a
    cases a <;> simp [changes, first, left]
  have R : changes second = right := by
    ext a
    change a ∈ changes second ↔ right a
    cases a <;> simp [changes, second, right]
  refine ⟨.recipient, ?_⟩
  intro i _
  cases i
  · rw [show probes r .producer .source false = first from rfl, L]
    have ha : app joint .source (claim .producer left) := ⟨rfl, Prod.fst, fun _ => Iff.rfl⟩
    exact ⟨ha, ha, Or.inl rfl⟩
  · rw [show probes r .producer .source true = second from rfl, R]
    have ha : app joint .source (claim .producer right) := ⟨rfl, Prod.snd, fun _ => Iff.rfl⟩
    exact ⟨ha, ha, Or.inl rfl⟩

private theorem noPair : ¬ conflicts admitted := by
  intro h
  obtain ⟨S, T, ⟨u, hu, hs⟩, ⟨v, hv, ht⟩, one⟩ :=
    h .producer trivial rfl .source edge
  have other : ∃ a : Role, a ≠ .source ∧ a ≠ u ∧ a ≠ v := by
    cases u <;> cases v <;>
      first | exact ⟨.producer, by decide⟩ | exact ⟨.recipient, by decide⟩ |
        exact ⟨.supporter, by decide⟩
  obtain ⟨a, ha, au, av⟩ := other
  apply ha
  apply one a
  · rcases hs with rfl | rfl <;> simp [au, Ne.symm hu]
  · rcases ht with rfl | rfl <;> simp [av, Ne.symm hv]

theorem tests : Control.Tests := by
  have jointCase := GiverAccess.tests.2.2.2
  have take (r i : Bool) : grounded r true .source (answer r i) := by
    cases i
    · exact ⟨Or.inl rfl, by simp [answer, response, probes, first, policy]⟩
    · exact ⟨Or.inr ⟨rfl, rfl⟩, by simp [answer, response, probes, second, policy]⟩
  have criterion (r : Bool) :=
    location q participates total (fun _ => admitted) (probes r) (policy .source)
      descriptions (grasps r true) (grounded r true) dir (planOK r)
      .producer trivial rfl .source edge .recipient
  have unique : ∀ a : Role, (∀ i, TransferRole.source ∈ changes (probes false .producer a i)) →
      a = .source := by
    intro a sw
    have l := sw false
    have h := sw true
    cases a <;> simp [probes, first, second, changes] at l h ⊢
  have amb (i : Bool) : TransferRole.source ∈ changes (probes true .producer .supporter i) := by
    cases i <;> simp [changes, probes, first]
  have diff : TransferRole.supporter ≠ .source := by decide
  refine ⟨GiverAccess.tests.1, edge, dir, noPair, jointCase.1, jointCase.2.2.1,
    accessByChanges q participates total (has joint) () potency (fun _ => admitted)
      (probes false) (policy .source) claim (app joint) (basis joint)
      dir (planOK false) (iso false) (grasp false), jointCase.2.2.2,
    fun r => ⟨planOK r, iso r, grasp r, ⟨Or.inl rfl, ?_⟩, take r⟩,
    fun _ => rfl, ?_, fun h => diff ((criterion true).1.mp h .supporter rfl amb),
    fun h => diff ((criterion true).2.mp h .supporter rfl (fun i _ _ => amb i)),
    (criterion false).1.mpr (fun a _ => unique a), ?_,
    (criterion false).2.mpr (fun a _ h => unique a (fun i =>
      h i (take false i).1 (take false i)))⟩
  · exact (take r false).2
  · refine Prod.ext ?_ ?_
    · rfl
    funext i
    cases i <;> simp [data, answer, response, probes, first, second, policy]
  · intro h
    apply diff
    apply h .supporter rfl
    intro i read _
    rcases read with eq | ⟨bad, _⟩
    · rw [eq]
      simp [answer, response, probes, first, policy]
    · cases bad

end TruthCore.Results.Causality.SelfLocation
