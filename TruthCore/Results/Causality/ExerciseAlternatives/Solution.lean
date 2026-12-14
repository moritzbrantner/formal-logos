module

public import TruthCore.Causality.ExerciseAlternatives
public import TruthCore.Results.Causality.ExerciseContributionGround.Solution

@[expose] public section

namespace TruthCore.Results.Causality.ExerciseAlternatives

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.BorrowedFullGround
open TruthCore.Causality.BorrowedRegionEntry (supply_of_restrict)
open TruthCore.Causality.ExerciseBorrowing
open TruthCore.Causality.ExerciseContribution (Step)
open TruthCore.Causality.ExerciseContributionGround
open TruthCore.Causality.ExerciseAlternatives
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Causality.JointGroups (Groups Exercise)
open TruthCore.Causality.ParticularActuality (restrict)
open TruthCore.Causality.ProductiveDeletion (withoutInputs SuppliedStep)
open TruthCore.Explanation.ExistenceIngredient (Fact positive essential other)
open TruthCore.Logic.Regress (Graph)
open TruthCore.Modern.Fine.PureLogicOfGround
open TruthCore.Modern.Fine.PureLogicOfGround.Sequent
open TruthCore.Results.Modern.Fine.InfiniteDescent (HoldsAtRank holdsAtRank_of_derivable)
open TruthCore.Causality.ExerciseBorrowing.Control
open TruthCore.Causality.ExerciseContributionGround.Test
open TruthCore.Causality.ExerciseAlternatives.Example

private theorem marked_iff_path {E G : Type} {h : Groups E G} {I : E → Prop} {u t : E} :
    Marked h I u t ↔ Relation.ReflTransGen (SuppliedStep h I) u t := by
  constructor
  · intro hm
    apply hm {x | Relation.ReflTransGen (SuppliedStep h I) u x}
    ext x
    change (x = u ∨ ∃ y, SuppliedStep h I y x ∧ Relation.ReflTransGen (SuppliedStep h I) u y) ↔ _
    constructor
    · rintro (rfl | ⟨y, step, path⟩)
      · exact Relation.ReflTransGen.refl
      · exact path.tail step
    · intro p
      rcases Relation.ReflTransGen.cases_tail p with hxu | ⟨y, path, step⟩
      · exact .inl hxu
      · exact .inr ⟨y, step, path⟩
  · intro p A eq
    induction p with
    | refl => rw [← eq]; exact Or.inl rfl
    | tail _ step ih => rw [← eq]; exact Or.inr ⟨_, step, ih⟩

private theorem weakOfMark {E G : Type} {h : Groups E G} {I : E → Prop}
    {u t : E} {S : Set (Sequent E)} (mark : Marked h I u t)
    (steps : ∀ x y, SuppliedStep h I x y → Derivable S (weakPartial x y)) :
    Derivable S (weakPartial u t) := by
  have p := marked_iff_path.mp mark
  clear mark
  induction p with
  | refl => exact mem_borrowedRegion_self S _
  | tail _ s ih => exact Derivable.transWeakWeak ih (steps _ _ s)

theorem boundary : Boundary := by
  classical
  intro E G h I u t exports
  have reversal : ¬ Marked h I u t → ∃ S, Consistent S ∧ exports S ∧
      Derivable S (strictFull {t} u) ∧ ¬ Derivable S (weakPartial u t) := by
    intro miss
    unfold Marked TruthCore.Explanation.ContributionDescent.Forced at miss
    push Not at miss
    obtain ⟨A, eq, ht⟩ := miss
    have hu : u ∈ A := by rw [← eq]; exact Or.inl rfl
    have closed (x y) (step : SuppliedStep h I x y) (hx : x ∈ A) : y ∈ A := by
      rw [← eq]
      exact Or.inr ⟨x, step, hx⟩
    let rank (x : E) : Nat := if x ∈ A then 1 else 0
    let S : Set (Sequent E) :=
      {s | s = strictFull {t} u ∨ ∃ x y, SuppliedStep h I x y ∧ s = weakPartial x y}
    have sound : ∀ s ∈ S, HoldsAtRank rank s := by
      rintro s (rfl | ⟨x, y, step, rfl⟩)
      · intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        simp [rank, ht, hu]
      · change rank x ≤ rank y
        by_cases hx : x ∈ A
        · simp [rank, hx, closed x y step hx]
        · simp [rank, hx]
    have no : ¬ Derivable S (weakPartial u t) := by
      intro r
      have bad : rank u ≤ rank t := holdsAtRank_of_derivable rank sound r
      simp [rank, hu, ht] at bad
    exact ⟨S, ⟨_, no⟩, fun x y step => Derivable.assumption (Or.inr ⟨x, y, step, rfl⟩),
      Derivable.assumption (Or.inl rfl), no⟩
  refine ⟨marked_iff_path, ⟨fun mark _ _ ex => weakOfMark mark ex, ?_⟩, reversal, ?_⟩
  · intro all
    by_contra miss
    obtain ⟨S, hc, ex, _, no⟩ := reversal miss
    exact no (all S hc ex)
  · rintro ⟨S, _, ex, _, no⟩ mark
    exact no (weakOfMark mark ex)


private theorem cutMono {E G : Type} {h : Groups E G} {I : E → Prop} {u t : E}
    {p q : G → Prop} (weaken : ∀ g, p g → q g)
    (hs : Supply (withoutInputs (restrict h p) {u}) I t) :
    Supply (withoutInputs (restrict h q) {u}) I t := by
  induction hs with
  | intrinsic x hi => exact .intrinsic x hi
  | joint g hg _ ih => exact .joint g ⟨⟨hg.1.1, weaken g hg.1.2⟩, hg.2⟩ ih

/-- Drop every record producing a stop before tracing loss. A stop
still provides that label, so no supplied joint input is lost. -/
private theorem trace {E G : Type} {h : Groups E G} {I : E → Prop} {u t : E}
    (iso : Isolates h I u t) :
    Relation.TransGen (fun x y => SuppliedStep h I x y ∧ ¬ I y) u t := by
  obtain ⟨keep, preserves, orig, lost⟩ := iso
  let p := fun g => keep g ∧ ¬ I (h.effect g)
  have prune {x} (hs : Supply (restrict h keep) I x) : Supply (restrict h p) I x := by
    induction hs with
    | intrinsic x hi => exact .intrinsic x hi
    | joint g hg _ ih =>
      by_cases hi : I (h.effect g)
      · exact .intrinsic _ hi
      · exact .joint g ⟨hg.1, hg.2, hi⟩ ih
  have loss : ¬ Supply (withoutInputs (restrict h p) {u}) I t :=
    fun hs => lost (cutMono (fun _ hp => hp.1) hs)
  obtain ⟨v, hv, path⟩ := ProductiveDeletion.pathOfLoss (prune (preserves t orig)) loss
  rw [Set.mem_singleton_iff.mp hv] at path
  refine Relation.TransGen.mono ?_ _ _ path
  rintro x y ⟨g, hg, rfl, hx, all⟩
  exact ⟨⟨g, hg.1, rfl, hx, fun a ha => supply_of_restrict (all a ha)⟩, hg.2.2⟩

/-- Keep alternatives at all effects except those already encountered.
Then a later step can always be selected in the same restriction. -/
private theorem selectPath {E G : Type} {h : Groups E G} {I : E → Prop} {u t : E}
    (acyclic : (Graph.mk (SuppliedStep h I)).NoCycles)
    (path : Relation.TransGen (fun x y => SuppliedStep h I x y ∧ ¬ I y) u t) :
    Isolates h I u t := by
  let R := SuppliedStep h I
  let ready (x : E) := ∃ keep : G → Prop,
    (∀ a, Supply h I a → Supply (restrict h keep) I a) ∧
    (∀ k, ¬ Relation.ReflTransGen R (h.effect k) x → keep k) ∧
    (x = u ∨ ¬ Supply (withoutInputs (restrict h keep) {u}) I x)
  have start : ready u := by
    refine ⟨fun _ => True, ?_, fun _ _ => trivial, Or.inl rfl⟩
    intro a hs
    induction hs with
    | intrinsic a hi => exact .intrinsic a hi
    | joint k hk _ ih => exact .joint k ⟨hk, trivial⟩ ih
  have advance {x y} (prev : ready x) (step : R x y ∧ ¬ I y) :
      ready y ∧ Isolates h I u y := by
    obtain ⟨keep, preserves, ahead, prior⟩ := prev
    obtain ⟨⟨g, hg, rfl, hx, inputs⟩, outside⟩ := step
    have next (z) (hz : z ∈ h.contributors g) : R z (h.effect g) := ⟨g, hg, rfl, hz, inputs⟩
    have before (z) (hz : z ∈ h.contributors g) :
        ¬ Relation.ReflTransGen R (h.effect g) z :=
      fun p => acyclic _ (Relation.TransGen.tail' p (next z hz))
    let pick := fun k => keep k ∧ (h.effect k = h.effect g → k = g)
    have untouched {a} (hs : Supply (restrict h keep) I a)
        (far : ¬ Relation.ReflTransGen R (h.effect g) a) : Supply (restrict h pick) I a := by
      induction hs with
      | intrinsic a hi => exact .intrinsic a hi
      | joint k hk ins ih =>
        refine Supply.joint k ⟨hk.1, hk.2, fun eq => (far (eq ▸ .refl)).elim⟩ ?_
        intro z hz
        exact ih z hz fun p => far (p.tail
          ⟨k, hk.1, rfl, hz, fun a ha => supply_of_restrict (ins a ha)⟩)
    have chosen : Supply (restrict h pick) I (h.effect g) :=
      Supply.joint g ⟨hg, ahead g (before _ hx), fun _ => rfl⟩
        fun z hz => untouched (preserves _ (inputs z hz)) (before z hz)
    have kept (a) (hs : Supply h I a) : Supply (restrict h pick) I a := by
      have old := preserves _ hs
      clear hs
      induction old with
      | intrinsic a hi => exact .intrinsic a hi
      | joint k hk _ ih =>
        by_cases same : h.effect k = h.effect g
        · exact same.symm ▸ chosen
        · exact .joint k ⟨hk.1, hk.2, fun eq => (same eq).elim⟩ ih
    have lost : ¬ Supply (withoutInputs (restrict h pick) {u}) I (h.effect g) := by
      intro hs
      generalize eq : h.effect g = y at hs
      cases hs with
      | intrinsic _ hi => exact outside (eq.symm ▸ hi)
      | joint k hk ins =>
        have same : k = g := hk.1.2.2 eq.symm
        subst k
        rcases prior with rfl | miss
        · exact hk.2 _ hx rfl
        · exact miss (cutMono (fun _ hp => hp.1) (ins x hx))
    refine ⟨⟨pick, kept, ?_, .inr lost⟩, pick, kept, .joint g hg inputs, lost⟩
    intro k far
    exact ⟨ahead k (fun p => far (p.tail (next x hx))), fun eq => (far (eq ▸ .refl)).elim⟩
  suffices ready t ∧ Isolates h I u t from this.2
  induction path with
  | single step => exact advance start step
  | tail _ step ih => exact advance ih.1 step

theorem isolation : IsolationTest := by
  intro E G h I u t
  exact ⟨trace, selectPath⟩

theorem contributionOfLoss {W B E O G : Type} (m : Profile W B)
    (h : W → Groups (Fact B O) G) (I : W → Fact B O → Prop)
    (Occurs : E → Prop) (bearer : E → B) (world : E → W) (label : E → O)
    (hLoss : ExerciseContributorLoss m h I Occurs bearer world label) :
    BearerContribution m h I Occurs bearer world label := by
  intro e occurs existsAt
  obtain ⟨supplied, lost⟩ := hLoss e occurs existsAt
  obtain ⟨u, hu, path⟩ := ProductiveDeletion.pathOfLoss supplied lost
  rw [Set.mem_singleton_iff.mp hu] at path
  exact marked_iff_path.mpr path.to_reflTransGen

theorem borrowsOfContribution {W B E O G : Type} (m : Profile W B) (w : W)
    (S : W → Set (Sequent (Fact B O))) (source : W → B → Fact B O)
    (h : W → Groups (Fact B O) G) (I : W → Fact B O → Prop)
    (Occurs : E → Prop) (bearer : E → B) (world : E → W) (label : E → O)
    (hSource : SelectedSourceExercise m w source Occurs bearer world label)
    (hContribution : BearerContribution m h I Occurs bearer world label)
    (hExport : ContributionToGround h I S) :
    SelfEdgeSourceBorrows m w S source := by
  intro a v hc hn hv he
  obtain ⟨e, ho, hb, hw, hs⟩ := hSource a v hc hn hv he
  have hex : m.ontic.ExistsAt (world e) (bearer e) := by simpa only [hw, hb] using hv
  have mark := hContribution e ho hex
  rw [hw, hb] at mark
  rw [hs]
  exact weakOfMark mark (hExport v)

private theorem survives (b : Bool) :
    Supply (withoutInputs (table b ()) {positive ()}) (stop ()) (other ()) := by
  apply Supply.joint (h := withoutInputs (table b ()) {positive ()}) none
  · refine ⟨⟨trivial, fun eq => by cases eq⟩, ?_⟩
    rintro x (rfl | ⟨_, bad, _⟩)
    · intro same
      cases Set.mem_singleton_iff.mp same
    · cases bad
  · rintro x (rfl | ⟨_, bad, _⟩)
    · exact .intrinsic _ rfl
    · cases bad

/-- Each supplied step in a row is already covered by its corresponding
two-record export. In the first row the enabler record contributes only
the essential label, which also contributes in the other exercise record. -/
private theorem oldExport (b : Bool) (S : Unit → Set (Sequent (Fact Unit Unit)))
    (ex : ContributionToGround (records b) stop S) : ContributionToGround (table b) stop S := by
  have hp : Supply (records b ()) (stop ()) (positive ()) := by
    apply Supply.joint (h := records b ()) false trivial
    rintro x (rfl | ⟨bad, _⟩)
    · exact .intrinsic _ rfl
    · cases bad
  rintro ⟨⟩ x y ⟨g, hg, rfl, hx, _⟩
  apply ex
  refine ⟨g.getD true, trivial, rfl, ?_, ?_⟩
  · rcases hx with hx | ⟨ht, hs, hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨ht, hg.2 (by cases g with
        | none => cases hs
        | some a => exact congrArg some ht), hx⟩
  · rintro z (rfl | ⟨_, _, rfl⟩)
    · exact .intrinsic _ rfl
    · exact hp

private theorem exposed
    (loss : ExerciseContributorLoss profile (records true) stop occurs id id id) :
    Isolates (table true ()) (stop ()) (positive ()) (other ()) := by
  obtain ⟨original, lost⟩ := loss () trivial trivial
  let keep := fun g : Option Bool => g.isSome = true
  have embed {x} (hs : Supply (records true ()) (stop ()) x) :
      Supply (restrict (table true ()) keep) (stop ()) x := by
    induction hs with
    | intrinsic x hi => exact .intrinsic x hi
    | joint g _ _ ih => exact .joint (some g) ⟨⟨trivial, fun _ => rfl⟩, rfl⟩ ih
  refine ⟨keep, ?_, supply_of_restrict (embed original), ?_⟩
  · intro x hs
    induction hs with
    | intrinsic x hi => exact .intrinsic x hi
    | joint g hg _ ih =>
      cases g with
      | none => exact embed original
      | some a => exact .joint (some a) ⟨hg, rfl⟩ ih
  · intro hs
    apply lost
    generalize (other () : Fact Unit Unit) = y at hs ⊢
    induction hs with
    | intrinsic x hi => exact .intrinsic x hi
    | joint g hg _ ih =>
      cases g with
      | none => cases hg.1.2
      | some a => exact .joint a ⟨trivial, hg.2⟩ ih

theorem comparison : Example.Comparison := by
  obtain ⟨edge, matched, _, _, loss, _, consistent, actual, _, otherConsistent, reserve,
    strict, noReturn⟩ := ExerciseContributionGround.roleControls
  have iso := exposed loss
  have reached : BearerContribution profile (table true) stop occurs id id id := by
    rintro ⟨⟩ _ _
    have path := (isolation _ _ _ _ _ _).1 iso
    exact marked_iff_path.mpr
      (Relation.TransGen.mono (fun _ _ h => h.1) _ _ path).to_reflTransGen
  have actualExport := oldExport true _ actual
  have backupExport := oldExport false _ reserve
  refine ⟨edge, matched, rfl, rfl, ?_, ?_, iso, reached, consistent, actualExport,
    borrowsOfContribution profile () _ source _ stop occurs id id id matched reached actualExport,
    ?_, ?_, otherConsistent, backupExport, strict, noReturn⟩
  · intro b
    exact ⟨⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial, trivial⟩⟩,
      survives b, fun h => (h () trivial trivial).2 (survives b)⟩
  · exact ⟨trivial, trivial, some true, ⟨trivial, fun _ => rfl⟩, rfl,
      Or.inr ⟨rfl, rfl, rfl⟩⟩
  · rintro ⟨_, _, g, hg, _, (bad | ⟨ht, hs, _⟩)⟩
    · cases bad
    cases g with
    | none => cases hs
    | some a => cases hg.2 (congrArg some ht)
  · intro mark
    exact noReturn (borrowsOfContribution profile () _ source _ stop occurs id id id
      matched mark backupExport)

/-- Restore records while retaining the same selected input cut. -/
private theorem restore {E G : Type} {h : Groups E G} {I : E → Prop} {u t : E}
    {keep : G → Prop} (hs : Supply (withoutInputs (restrict h keep) {u}) I t) :
    Supply (withoutInputs h {u}) I t := by
  induction hs with
  | intrinsic x hi => exact .intrinsic x hi
  | joint g hg _ ih => exact .joint g ⟨hg.1.1, hg.2⟩ ih

/-- An isolated contributor must be supplied without consuming its target.
The result uses only supply of the target inside the restriction. -/
private theorem independentInput {E G : Type} {h : Groups E G} {I : E → Prop} {u t : E}
    (iso : Isolates h I u t) : Supply (withoutInputs h {t}) I u := by
  obtain ⟨keep, preserves, orig, lost⟩ := iso
  have base := ProductiveDeletion.selfInputSurvives (preserves t orig)
  rcases TruthCore.Causality.BorrowedRegionEntry.supplyOrEntry _ _ {u} base with
    survives | ⟨d, ⟨hd, supplied⟩, _⟩
  · exact (lost (restore survives)).elim
  · rw [Set.mem_singleton_iff.mp hd] at supplied
    exact restore (supply_of_restrict supplied)

theorem feedbackTest : Example.FeedbackBoundary := by
  have init : Supply (feedback ()) (stop ()) (other ()) := by
    apply Supply.joint (h := feedback ()) none ⟨trivial, fun _ => rfl⟩
    rintro x (rfl | ⟨_, bad, _⟩)
    · exact .intrinsic _ rfl
    · cases bad
  have base : Supply (feedback ()) (stop ()) (positive ()) := by
    apply Supply.joint (h := feedback ()) (some false) ⟨trivial, fun _ => rfl⟩
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact init
  have step : SuppliedStep (feedback ()) (stop ()) (positive ()) (other ()) := by
    refine ⟨some true, ⟨trivial, fun _ => rfl⟩, rfl, Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩
    rintro x (rfl | ⟨_, _, rfl⟩)
    · exact .intrinsic _ rfl
    · exact base
  have back : SuppliedStep (feedback ()) (stop ()) (other ()) (positive ()) := by
    refine ⟨some false, ⟨trivial, fun _ => rfl⟩, rfl, rfl, ?_⟩
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact init
  have lost : ¬ Supply (withoutInputs (feedback ()) {other ()}) (stop ()) (positive ()) := by
    intro hs
    generalize eq : (positive () : Fact Unit Unit) = y at hs
    cases hs with
    | intrinsic x hi => cases eq.trans (show y = essential () from hi)
    | joint g hg _ =>
      rcases g with _ | (_ | _)
      · cases eq
      · exact hg.2 _ rfl rfl
      · cases eq
  have ex : ContributionToGround feedback stop weakSteps :=
    fun _ x y s => Derivable.assumption ⟨x, y, s, rfl⟩
  have noStrict : ¬ StrictlyGrounds (weakSteps ()) (other ()) (positive ()) := by
    have sound : ∀ s ∈ weakSteps (), HoldsAtRank (fun _ => (0 : Nat)) s := by
      rintro s ⟨_, _, _, rfl⟩
      exact Nat.le_refl _
    exact fun p => Nat.lt_irrefl 0 (holdsAtRank_of_derivable _ sound p)
  refine ⟨fun _ _ _ _ _ _ => independentInput, (fun bad => by cases bad), step, back, lost,
    fun iso => lost (independentInput iso), fun _ => ⟨strictPartial (other ()) (positive ()), noStrict⟩, ex, ?_, ex () _ _ back, ?_⟩
  · rintro ⟨⟩ ⟨⟩ _ _ _ _
    exact ex () _ _ step
  · intro strict
    exact noStrict (strict () () trivial (fun _ _ => trivial) trivial trivial)

end TruthCore.Results.Causality.ExerciseAlternatives
