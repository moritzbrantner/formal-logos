module

public import TruthCore.Results.Causality.RootReplacement.Solution
public import TruthCore.Results.Causality.SelfQuestion.FromGrounding

/-! Worked applications of the subtraction test. -/
@[expose] public section
namespace TruthCore.Results.Causality.RootReplacement
open TruthCore.Causality.RootReplacement
open TruthCore.Causality.NecessaryRootFork (ActualRoot ContingentRootAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Causality.SubtractionArgument (SubtractableAt SubtractableThroughout)
open TruthCore.Causality.RetainedGround (SharedStart Retention)
open TruthCore.Causality.RetainedGround.Model (table pair)
open TruthCore.Causality.RootCoexistence (Local Stable)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.SourceForest (WeaklyConnected)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

/-- Reuse the stronger premises of the coexistence and subtraction
arguments. No premise of pairwise coexistence is needed. -/
theorem fromLocal {W B : Type} (m : Profile W B) (w : W)
    (em : ExcludedMiddle) (refl : m.ontic.frame.access w w)
    (roots : Local m w) (stable : Stable m w) (sub : SubtractableThroughout m w) :
    NecessaryActualRootAt m w :=
  necessary m w em (roots w refl) (supply m w roots)
    (fun v hv small y hy => stable v (.inr hv) y hy w refl (small y hy.1).2) (sub w refl)

/-- Supply the two modal inputs of SelfQuestion.fromGrounding, with
the same existence, esse and graph assumptions it already uses. -/
theorem inputs {W B P R : Type} (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B P R) (T : TopologicalSpace W)
    (hEM : ExcludedMiddle) (refl : m.ontic.frame.access w w)
    (hs : Supplied m w) (hb : Reflected m w)
    (ha : Avoid m w) (hc : CompactLoss m w T) (ho : OpenArrival m w T)
    (ex : ExistingInActAt m.ontic p.InAct p.esse w)
    (edge : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (compose : ActualEsseCauseComposes p) (connected : WeaklyConnected (graph p))
    (join : LocalForksJoin (graph p)) :
    SharedStart m w ∧ Retention m w := by
  have common := SourceGrades.common m w p (hs w refl (fun _ h => h))
    ex edge compose connected join
  have unique := ActualCommonRoot.uniqueRoot m w common
  have result := necessary m w hEM unique hs hb (subtract m w T ha hc ho)
  exact (RetainedGround.comparisons.1 _ _ m w common).mp result

def emptyAlternative : Profile Bool Unit :=
  table (fun v _ => v = true) (fun _ _ => False)

/-- In the first model even the actual population is inhabited and
has roots, but neither is unique. The second permits an empty world. -/
theorem omissions :
    (Supplied (pair false) none ∧ Reflected (pair false) none ∧
      SubtractableAt (pair false) none ∧ ¬ UniqueActualRootAt (pair false) none ∧
      ¬ NecessaryActualRootAt (pair false) none) ∧
    (UniqueActualRootAt emptyAlternative true ∧ Reflected emptyAlternative true ∧
      SubtractableAt emptyAlternative true ∧ ¬ Supplied emptyAlternative true ∧
      ¬ NecessaryActualRootAt emptyAlternative true) := by
  obtain ⟨_, _, _, multiple, absent⟩ := RetainedGround.omissions.2.1
  refine ⟨⟨?_, ?_, ?_, multiple, absent⟩, ?_⟩
  · intro v _ _
    cases v with
    | none => exact ⟨false, ⟨trivial, .inl rfl⟩, fun _ h => Bool.noConfusion h.2.2.2.2.1⟩
    | some b => exact ⟨b, ⟨trivial, .inr rfl⟩, fun _ h => Bool.noConfusion h.2.2.2.2.1⟩
  · exact fun _ _ _ _ _ => ⟨⟨trivial, .inl rfl⟩, fun _ h => Bool.noConfusion h.2.2.2.2.1⟩
  · exact fun _ _ ⟨v, hv, h⟩ => ⟨v, hv, h, fun _ _ => ⟨trivial, .inl rfl⟩⟩
  · have r : ActualRoot emptyAlternative true () := ⟨⟨trivial, rfl⟩, fun _ h => h.2.2.2.2⟩
    refine ⟨⟨(), r, fun _ _ => rfl⟩, fun _ _ _ _ _ => r, ?_, ?_, ?_⟩
    · exact fun _ _ ⟨v, hv, h⟩ => ⟨v, hv, h, fun _ _ => ⟨trivial, rfl⟩⟩
    · intro h
      obtain ⟨_, hr⟩ := h false trivial (fun _ _ => ⟨trivial, rfl⟩)
      exact Bool.noConfusion hr.1.2
    · rintro ⟨_, _, h⟩
      exact Bool.noConfusion (h false trivial)

/-- A finite disjunction can be compulsory with no single compulsory
member. Each possible loss of 0 brings in 1 or 2. -/
def three : Profile (Fin 3) (Fin 3) := table (· = ·) (fun _ _ => False)

theorem disjunction :
    UniqueActualRootAt three 0 ∧ Supplied three 0 ∧ Reflected three 0 ∧
    CompactLoss three 0 ⊥ ∧ OpenArrival three 0 ⊥ ∧
    (∃ s : Set (Fin 3), s ⊆ outsiders three 0 ∧ s.Finite ∧
      ∀ v ∈ missing three 0 0, ∃ y ∈ s, three.ontic.ExistsAt v y) ∧
    ∀ y, ∃ v ∈ missing three 0 0, ¬ three.ontic.ExistsAt v y := by
  have root (x) : ActualRoot three x x := ⟨⟨trivial, rfl⟩, fun _ h => h.2.2.2.2⟩
  have unique : UniqueActualRootAt three 0 := ⟨0, root 0, fun _ h => h.1.2.symm⟩
  have supp : Supplied three 0 := fun v _ _ => ⟨v, root v⟩
  have back : Reflected three 0 :=
    fun _ _ small y hy => ⟨small y hy.1, fun _ h => h.2.2.2.2⟩
  have hc : CompactLoss three 0 ⊥ := fun _ _ => @Set.Finite.isCompact _ ⊥ _ (Set.toFinite _)
  have ho : OpenArrival three 0 ⊥ := fun _ _ => trivial
  have h1 : (1 : Fin 3) ∈ missing three 0 0 :=
    ⟨trivial, show (1 : Fin 3) ≠ 0 by decide⟩
  refine ⟨unique, supp, back, hc, ho,
    cover three 0 ⊥ unique supp back hc ho 0 (root 0) ⟨1, h1⟩, ?_⟩
  intro y
  by_cases eq : y = 1
  · subst y
    exact ⟨2, ⟨trivial, show (2 : Fin 3) ≠ 0 by decide⟩, show (2 : Fin 3) ≠ 1 by decide⟩
  · exact ⟨1, h1, Ne.symm eq⟩

namespace Example
open TruthCore.Causality.NecessaryClassicalGodRoot (NecessaryClassicalGodRootAt)
open TruthCore.Causality.SpineRivalsRootEsse
  (BottomlessActualGroundingAt EveryActualGradeExceededAtBeing)
open TruthCore.Causality.SpineRivalsAttributes (IntellectOnlyInMaterialCompositesReading)
open TruthCore.Causality.WholePowerPerfection.WisdomSelfUnderstanding (IntrinsicSelfKnowledge)
open TruthCore.Causality.AppraisalInclination (Rest)
open TruthCore.Causality.Frame (CausalityFrame)
open SelfQuestion.Example (q topic right gets evidence wisdom has answer responses table responsive)
open TruthCore.Causality.CapacityModes.Control (Kind act cause given)

local notation "grade" => TruthCore.Causality.CapacityModes.Control.capacity
open TruthCore.Causality.CapacityModes.Control.Kind
open TruthCore.Causality.AppraisalInclination.Control (assessment)
open SourceGrades.Example (derived parts extra eternal)
open CapacityModes.Example (p above prior potency named level degree calibration)

/-- At the base every candidate exists. At the second world only zero
exists. The act dictionary is for the base. -/
def scene : Profile Bool Nat where
  ontic := {
    frame := ⟨fun _ _ => True⟩
    ExistsAt := fun v x => v = true ∨ x = 0
    Causes := fun _ _ _ => False
  }
  concrete := fun _ => True
  grounds := fun v c x => v = true ∧ c = 0 ∧ x ≠ 0

def frame : CausalityFrame Bool Nat Unit Kind where
  history := ⟨scene.ontic, fun v x _ => scene.ontic.ExistsAt v x, ()⟩
  GivesAt := fun _ _ _ _ => False
  CausesIn := cause
  MovesIn := fun _ _ _ => False
  DependsForBeing := fun _ _ => False
  PriorSimply := prior
  esse := esse

theorem modal :
    Supplied scene true ∧ Reflected scene true ∧ Avoid scene true ∧
    CompactLoss scene true ⊥ ∧ OpenArrival scene true ⊥ ∧
    (missing scene true 1).Nonempty := by
  have root (v) : ActualRoot scene v 0 :=
    ⟨⟨trivial, .inr rfl⟩, fun _ h => h.2.2.2.2 rfl⟩
  refine ⟨fun v _ _ => ⟨0, root v⟩, ?_, ?_,
    (fun _ _ => @Set.Finite.isCompact _ ⊥ _ (Set.toFinite _)), fun _ _ => trivial,
    ⟨false, trivial, fun h => h.elim (by decide) (by decide)⟩⟩
  · rintro (_|_) _ _ y hy
    · exact (hy.1.2.resolve_left (by decide)).symm ▸ root true
    · exact hy
  · exact finite _ _ (fun _ _ ⟨v, hv, h⟩ => ⟨v, hv, h, fun _ _ => ⟨trivial, .inl rfl⟩⟩)

theorem application :
    NecessaryClassicalGodRootAt (named True (Rest assessment)) scene true p act potency above
      prior parts derived derived extra eternal (grade True) (grade (Rest assessment)) ∧
    GodExists extra ∧ GodHasIntellect extra (grade True) ∧
    GodHasWill extra (grade (Rest assessment)) ∧
    (∃ g, extra g ∧ ActualRoot scene true g ∧ IntrinsicSelfKnowledge topic right gets evidence g) ∧
    ¬ BottomlessActualGroundingAt scene true ∧ ¬ ContingentRootAt scene true ∧
    ¬ EveryActualGradeExceededAtBeing act above esse ∧
    ¬ IntellectOnlyInMaterialCompositesReading derived (grade True) parts := by
  have maximum : IsMaximumIn act above esse 0 :=
    ⟨Or.inl rfl, fun _ h => h.2.2 rfl⟩
  have only (x : Nat) (hx : IsMaximumIn act above esse x) : x = 0 :=
    Classical.byContradiction fun nx => hx.2 0 ⟨rfl, rfl, nx⟩
  have gives : given esse := fun h => Kind.noConfusion h
  have genus : MaximumInBeingCausesAllBeingsReading act above cause esse := by
    intro x h y ne _
    exact ⟨only x h, (only x h) ▸ ne, gives⟩
  obtain ⟨connected, join⟩ := MaximumCausation.converse p above 0 maximum genus
  have grounded : SimplyPriorIsActualConcreteGround scene true prior :=
    fun _ _ _ h => ⟨trivial, .inl rfl, rfl, h.1, h.2.1⟩
  obtain ⟨hs, hb, ha, hc, ho, _⟩ := modal
  obtain ⟨start, keep⟩ := inputs scene true p ⊥ Classical.em trivial hs hb ha hc ho
    (fun _ _ => Or.inr gives) (fun c x ne _ => grounded c x ne)
    (fun _ _ _ _ h k => (h.2.1 k.2.2.2.1).elim) connected join
  obtain ⟨app, respects, will⟩ := responses assessment responsive.1 responsive.2.1
  refine SelfQuestion.fromGrounding (named True (Rest assessment)) scene true q frame above act potency parts
    derived derived extra eternal (grade True) (grade (Rest assessment))
    extra derived cause wisdom (fun _ => True) () Prod.mk topic right gets gets evidence
    understanding gets evidence (fun _ => True) answer (table assessment) _ level degree
    (fun _ _ _ h => Or.inl h.2.1) ?_ calibration trivial start keep Classical.em
    (fun x hx _ _ h => h.2.1 (only x hx))
    (fun _ _ _ _ h k => (h.2.1 k.2.2.2.1).elim)
    connected join (fun _ _ => Or.inr gives) (fun c x ne _ => grounded c x ne)
    (fun _ _ _ => Or.inr gives) CapacityModes.tests.2.2.2.1 (fun _ _ => Iff.rfl) CapacityModes.tests.2.2.1
    (fun _ h => ⟨(0 : Nat), Ne.symm h, rfl, h, gives⟩)
    (fun _ => ⟨id, fun h eq => h eq⟩) grounded (fun _ _ h => h.elim)
    (fun x h => Classical.byContradiction fun ne => h (.inl ne)) ?_
    (fun c _ _ _ _ _ _ _ _ => has c) trivial ?_
    (fun _ _ _ => ⟨true, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ h => .inl h) (fun _ _ _ _ hc ha => ⟨ha, hc⟩)
    (fun _ _ _ => .inr trivial) app respects (fun _ _ => responsive.2.2) will
    (fun _ _ h => h.elim) (fun _ _ h => h.2) (fun _ h => h) (fun _ _ => trivial)
    (fun _ _ _ _ _ hu => (hu (0 : Nat) maximum).symm)
    (fun x h => (show (0 : Nat) = x from Eq.symm h) ▸ maximum)
    (fun _ a b c d e f g h j => ⟨a, b, c, d, e, f, g, h, j⟩)
  · intro r x y h
    simp [degree, h.2.1, h.2.2]
  · intro (g : Nat) hg
    have eq : g = 0 := Classical.byContradiction fun ne =>
      hg.2 (0 : Nat) ⟨trivial, .inl rfl, rfl, rfl, ne⟩
    subst g
    exact ⟨(1 : Nat), Nat.succ_ne_zero 0, ⟨trivial, .inl rfl⟩, .inr gives, Nat.succ_ne_zero 0,
      ⟨rfl, Nat.succ_ne_zero 0, gives⟩, ⟨rfl, Nat.succ_ne_zero 0, gives⟩, has 1⟩
  · intro (x : Nat) b
    refine ⟨rfl, ?_⟩
    change ((!b) = decide (x ≠ 0) ↔ ¬ b = decide (x ≠ 0))
    cases b <;> cases decide (x ≠ 0) <;> decide

end Example
end TruthCore.Results.Causality.RootReplacement
