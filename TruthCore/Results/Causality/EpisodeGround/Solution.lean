module

public import TruthCore.Causality.EpisodeGround
public import TruthCore.Results.Causality.DirectRootSupply.Solution
public import TruthCore.Results.Causality.RootSupplyInterface.Solution
public import TruthCore.Results.Causality.GradesAtBeingRoutes.Solution
public import TruthCore.Results.Causality.WholeRosterFoundation.Solution
public import TruthCore.Results.Explanation.RepresentedOccurrence.Solution
public import TruthCore.Results.Logic.AssertionRetorsion.Solution

@[expose] public section
namespace TruthCore.Results.Causality.EpisodeGround
open TruthCore.Causality.EpisodeGround
open TruthCore.Causality.BruteFoundationBoundary (Profile EveryContingentGroundedAt)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.NecessaryRootFork
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.DirectRootSupply (EsseCauseHasPath)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing restrictGenus)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.WholeRosterFoundation (WholeRosterNotTrapped)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

theorem grounded {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (path : EsseCauseHasPath m w G) : EffectGrounded m w G := by
  intro c x ne hx hc
  obtain ⟨y, _, last⟩ := Relation.TransGen.tail'_iff.mp (path c x ne hx hc)
  exact ⟨y, last⟩

theorem protectedRoot {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (h : EffectGrounded m w G) : NecessaryRootUncaused m w G := by
  intro n root _ c ne cause
  obtain ⟨y, ground⟩ := h c n ne root.1 cause
  exact root.2 y ground

theorem underDependence {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (em : ExcludedMiddle) (dep : EveryContingentGroundedAt m w) :
    NecessaryRootUncaused m w G ↔ EffectGrounded m w G := by
  refine ⟨?_, protectedRoot m w G⟩
  intro safe c x ne hx hc
  rcases em (∃ g, ActualConcreteGround m w g x) with h | h
  · exact h
  have root : ActualRoot m w x := ⟨hx, fun g hg => h ⟨g, hg⟩⟩
  rcases em (NecessaryAt m.ontic w x) with hn | hn
  · exact (safe x root hn c ne hc).elim
  exact ((everyContingentGrounded_iff_noContingentRoot m w em).mp dep
    (contingentRootOfNonnecessary m w em ⟨x, root, hn⟩)).elim

private theorem viaTokens {B V T R E : Type} (G : GradesFrame V B T R)
    (effect : B → R → E) (em : ExcludedMiddle) (covered : Covered G effect)
    (credit : UniversalCredit G effect) :
    UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse := by
  intro c all x r ne cause active
  rcases em (r = G.esse) with e | e
  · exact e.symm ▸ cause
  obtain ⟨t, ht⟩ := covered c all x r ne active e
  exact credit c all x r t ne active e ht (all t ht.2.1 ht.2.2.1)

theorem attribution {B V T R E : Type} (G : GradesFrame V B T R) (effect : B → R → E)
    (em : ExcludedMiddle) (covered : Covered G effect)
    (being : ActualityOnlyInsofarAsBeingReading G.InAct G.esse) :
    UniversalCredit G effect ↔ UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse := by
  refine ⟨viaTokens G effect em covered, ?_⟩
  intro transfers c all x r _ ne active _ _ _
  exact transfers c all x r ne (all x ne (being x r active)) active

theorem transfer {B V T R E : Type} (G : GradesFrame V B T R) (effect : B → R → E)
    (em : ExcludedMiddle) (covered : Covered G effect) (credit : GeneralCredit G effect) :
    UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse := by
  exact viaTokens G effect em covered (fun c _ => credit c)

theorem godExists {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (ComponentOf : B → B → Prop) (IsGod : B → Prop)
    (hRoot : NecessaryActualRootAt m w) (hEM : ExcludedMiddle)
    (hPrior : SimplyPriorIsActualConcreteGround m w G.PriorSimply)
    (hGenus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (hExisting : ExistingInActAt m.ontic G.InAct G.esse w)
    (hSafe : NecessaryRootUncaused m w G)
    (hApproach : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (hTransfer : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf G.PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse
      ComponentOf IsGod) :
    GodExists IsGod := by
  obtain ⟨n, root, necessary⟩ := hRoot
  have first : IsFirstBeing G.PriorSimply n := by
    intro y prior
    exact (hEM (y = n)).resolve_right fun ne => root.2 y (hPrior y n ne prior)
  have identify : ∀ y, IsMaximumIn G.InAct G.MoreIn G.esse y → y = n := by
    intro y top
    exact (hEM (y = n)).resolve_right fun ne =>
      hSafe n root necessary y ne (hGenus y top n (Ne.symm ne) (hExisting n root.1.2))
  obtain ⟨y, hy⟩ := GradesAtBeingRoutes.maximumExistsOfExistingRootAtBeing
    m w G.InAct G.MoreIn G.esse n root hExisting hApproach hEM
  have top : IsMaximumIn G.InAct G.MoreIn G.esse n := (identify y hy) ▸ hy
  have firstMax : MaximumInBeingIsFirstBeing G.InAct G.MoreIn G.esse G.PriorSimply :=
    fun z hz => (identify z hz).symm ▸ first
  exact ⟨n, TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer.reducedDescription
    G.InAct G.MoreIn G.CausesIn G.esse ComponentOf G.PriorSimply IsGod
    hBeing hTransfer hNoComponent firstMax hFull n top (hGenus n top) identify⟩

theorem parent {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (ComponentOf : B → B → Prop) (IsGod : B → Prop)
    (pop : InhabitedConcreteAt m.ontic m.concrete w)
    (whole : WholeRosterNotTrapped m w)
    (dep : EveryContingentGroundedAt m w) (em : ExcludedMiddle)
    (prior : SimplyPriorIsActualConcreteGround m w G.PriorSimply)
    (genus : MaximumInGenusCausesAllInGenusReading G.InAct G.MoreIn G.CausesIn)
    (existing : ExistingInActAt m.ontic G.InAct G.esse w)
    (ground : EffectGrounded m w G)
    (grades : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse)
    (being : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (transfers : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (parts : NoComponentIsFirstBeingReading ComponentOf G.PriorSimply)
    (naming : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse
      ComponentOf IsGod) :
    GodExists IsGod := by
  exact godExists m w G ComponentOf IsGod
    (WholeRosterFoundation.necessaryActualRoot m w pop whole dep em) em prior
    (restrictGenus _ _ _ _ genus) existing (protectedRoot m w G ground)
    grades being transfers parts naming

open TruthCore.Causality.EpisodeGround.Control
open TruthCore.Causality.EpisodeGround.Control.Item
open TruthCore.Logic.FirstPersonWitness.Control (marked)
open TruthCore.Logic.AssertionRetorsion (OccurringThoughtIsRepresentedAsExisting)

private theorem here (f : Bool) (x : Item) : ActualConcrete (scene f) true x :=
  ⟨Or.inl rfl, Or.inl rfl⟩

private theorem ground {f : Bool} {a b : Item} (h : edge f a b) :
    ActualConcreteGround (scene f) true a b :=
  ⟨(here f a).1, (here f a).2, rfl, h⟩

private theorem root (f : Bool) : ActualRoot (scene f) true source := by
  refine ⟨here f _, ?_⟩
  rintro y ⟨_, _, _, ⟨_, h⟩ | ⟨_, _, h | h⟩⟩ <;> cases h

private theorem wf (f : Bool) : ActualGroundingWF (scene f) true := by
  let rank : Item → Nat
    | source => 0
    | episode => 2
    | _ => 1
  apply Subrelation.wf (r := (measure fun a : {x // ActualConcrete (scene f) true x} =>
    rank a.val).rel) _ (measure _).wf
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  change rank x < rank y
  have g : edge f x y := h.2
  rcases g with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl | rfl⟩ <;> decide

private theorem inventory (f : Bool) : Inventory f := by
  have rep : OccurringThoughtIsRepresentedAsExisting marked ((scene f).ontic.ExistsAt true)
      (fun _ => episode) := fun _ _ => Or.inl rfl
  have existsHere := TruthCore.Results.Logic.AssertionRetorsion.existenceFromOccurrence
    marked _ _ ⟨(), trivial⟩ rep
  let m : TruthCore.Explanation.ExistencePSR.Model Bool Item :=
    ⟨(scene f).ontic, fun _ _ _ => False⟩
  exact ⟨rep, TruthCore.Results.Explanation.RepresentedOccurrence.concretePopulation
      m true active false existsHere (fun _ _ => Or.inl rfl),
    RootSupplyInterface.wholeRosterOfActualRootExists (scene f) true ⟨source, root f⟩,
    ⟨source, root f, fun _ _ => Or.inr rfl⟩, wf f⟩

private theorem noIntoSource (c : Item) : ¬ supplies c source := by
  rintro (⟨_, h⟩ | ⟨_, h⟩)
  · exact h rfl
  · cases h

private theorem onlyTop {f a b : Bool} {x : Item}
    (h : IsMaximumIn (frame f a b).InAct (frame f a b).MoreIn false x) : x = source :=
  (Classical.em (x = source)).resolve_right fun ne => h.2 source ⟨rfl, rfl, ne⟩

private theorem onlyUniversal {f a b : Bool} {x : Item}
    (h : CausesAllInGenus (frame f a b).InAct (frame f a b).CausesIn false x) : x = source :=
  (Classical.em (x = source)).resolve_right fun ne =>
    noIntoSource x (h source (Ne.symm ne) (Or.inl rfl))

private theorem scope (f a b : Bool) :
    CausesAllInGenus (frame f a b).InAct (frame f a b).CausesIn false source :=
  fun _ ne _ => Or.inl ⟨rfl, ne⟩

private theorem isToken (f a b : Bool) {c : Item} (ne : episode ≠ c) :
    Token (frame f a b) effect c subject true episode :=
  ⟨by decide, ne, Or.inl rfl, rfl⟩

private theorem exercise {x : Item} {r : Bool} (h : active x r) (ne : r ≠ false) :
    x = subject ∧ r = true := by
  refine ⟨h.resolve_left ne, ?_⟩
  cases r
  · exact (ne rfl).elim
  · rfl

private theorem shared (f a b : Bool) : Shared f (frame f a b) := by
  have dead : ∀ x, ¬ edge f stimulus x := by
    rintro x (⟨h, _⟩ | ⟨_, h, _⟩) <;> cases h
  have hit : supplies stimulus episode := Or.inr ⟨Or.inr rfl, rfl⟩
  refine ⟨fun _ _ _ h => ground h, ?_, fun _ _ => Or.inl rfl,
    fun _ => ⟨source, Or.inl rfl, fun _ h => h.2.2 rfl⟩,
    fun _ _ _ => Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _) x hx y ne hy
    · exact Or.inl ⟨onlyTop hx, (onlyTop hx) ▸ ne⟩
    · have h₁ := (exercise hx.1 (by decide)).1
      have h₂ := (exercise hy (by decide)).1
      exact (ne (h₂.trans h₁.symm)).elim
  · rintro x y ⟨rfl, _⟩ first
    cases first subject (Or.inl ⟨rfl, rfl⟩)
  · exact fun _ h _ _ _ _ => onlyTop h
  · intro c ha x r _ hx ne
    obtain rfl := onlyUniversal ha
    obtain ⟨rfl, rfl⟩ := exercise hx ne
    exact ⟨episode, isToken f a b (by decide)⟩
  · intro n _ hn c _ hc
    have eq : n = source := (hn false trivial).resolve_left (by decide)
    subst n
    exact noIntoSource c hc
  · intro paths
    obtain ⟨x, step, _⟩ := Relation.TransGen.head'_iff.mp
      (paths stimulus episode (by decide) (here _ _) hit)
    exact dead x step.2.2.2
  · exact fun prior => dead episode (prior stimulus episode (by decide) (here _ _) hit)

private theorem general (f : Bool) : GeneralCredit (frame f true true) effect := by
  intro c x r t ne hx nr ht cause
  obtain ⟨rfl, rfl⟩ := exercise hx nr
  have eq : t = episode := ht.2.2.2
  subst t
  refine ⟨rfl, ?_⟩
  rcases (show supplies c episode from cause) with ⟨e, _⟩ | ⟨e | e, _⟩
  · exact Or.inl ⟨rfl, e⟩
  · exact (ne e.symm).elim
  · exact Or.inr ⟨rfl, e⟩

private theorem firstCredit (f b : Bool) : Transfer (frame f true b) := by
  intro c all x r ne hx hr
  obtain rfl := onlyUniversal all
  cases r with
  | false => exact hx
  | true => exact ⟨(exercise hr (by decide)).1, Or.inl ⟨rfl, rfl⟩⟩

private theorem missing (f : Bool) : ¬ Transfer (frame f false true) := by
  intro h
  have bad := h source (scope f false true) subject true (by decide)
    (Or.inl ⟨rfl, by decide⟩) (Or.inr rfl)
  rcases bad.2 with ⟨e, _⟩ | ⟨_, e⟩ <;> cases e

theorem tests : Control.Tests := by
  have targets (x : Item) (ne : x ≠ source) :
      ∃ y, ActualConcreteGround (scene true) true y x := by
    cases x with
    | source => exact (ne rfl).elim
    | subject => exact ⟨source, ground (Or.inr ⟨rfl, rfl, Or.inl rfl⟩)⟩
    | stimulus => exact ⟨source, ground (Or.inr ⟨rfl, rfl, Or.inr rfl⟩)⟩
    | episode => exact ⟨subject, ground (Or.inl ⟨rfl, rfl⟩)⟩
  have bare : ¬ ∃ y, ActualConcreteGround (scene false) true y subject := by
    rintro ⟨_, _, _, _, ⟨_, e⟩ | ⟨e, _⟩⟩ <;> cases e
  refine ⟨Classical.em, fun f => ⟨inventory f, shared f⟩, ?_, ?_, ?_, ?_, ?_,
    ⟨source, rfl⟩, ?_⟩
  · rintro x _ _ ⟨_, v, _, absent⟩
    exact targets x (fun e => absent (Or.inr e))
  · intro a b c x _ _ hc
    exact targets x (by rintro rfl; exact noIntoSource c hc)
  · intro dep
    exact bare (dep subject (here _ _).1 (here _ _).2
      ⟨(here _ _).2, false, trivial, by rintro (e | e) <;> cases e⟩)
  · intro h
    exact bare (h source subject (by decide) (here _ _) (Or.inl ⟨rfl, by decide⟩))
  · intro f
    refine ⟨general f, firstCredit f true, ⟨firstCredit f false, ?_⟩, missing f, ?_⟩
    · intro h
      have bad := h stimulus subject true episode (by decide) (Or.inr rfl) (show true ≠ false by decide)
        (isToken _ _ _ (by decide)) (Or.inr ⟨Or.inr rfl, rfl⟩)
      rcases bad.2 with ⟨_, e⟩ | ⟨e, _⟩ <;> cases e
    · intro h
      have covered := (shared f false true).2.2.2.2.2.2.2.1
      exact missing f (viaTokens _ _ Classical.em covered h)
  · refine ⟨?_, fun ⟨_, h⟩ => h⟩
    intro x h _ each _ _
    obtain rfl := onlyTop h
    have bad := each subject true (by decide) (Or.inr rfl)
    rcases bad.2 with ⟨e, _⟩ | ⟨_, e⟩ <;> cases e

end TruthCore.Results.Causality.EpisodeGround
