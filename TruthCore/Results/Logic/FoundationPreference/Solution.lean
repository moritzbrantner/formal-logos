module

public import TruthCore.Logic.FoundationPreference
public import TruthCore.Results.Logic.StoppingRuleDominance.Solution
public import TruthCore.Results.Logic.BeliefReasonWitness.Solution
public import TruthCore.Results.Explanation.ContingentPSRProjection.Solution

@[expose] public section

namespace TruthCore.Results.Logic.FoundationPreference

open TruthCore.Logic.FoundationPreference
open TruthCore.Logic.FoundationPreference.Existence
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.ParetoDominance
open TruthCore.Logic.StoppingRuleDominance
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.StoppingPoints (Foundation NecessaryFact Terminal)
open TruthCore.Explanation.PSRSelfApplication (BruteAt)

set_option synthInstance.maxSize 4096

private theorem maximal_of_le {R : Type} [Preorder R] {x y : R} (h : x ≤ y) :
    Maximal (· ∈ ({x,y} : Set R)) y := by
  refine ⟨Or.inr rfl, ?_⟩
  rintro z (rfl | rfl) _
  · exact h
  · exact le_rfl

private theorem not_maximal_of_lt {R : Type} [Preorder R] {x y : R} (h : y < x) :
    ¬ Maximal (· ∈ ({x,y} : Set R)) y :=
  fun hm => h.not_ge (hm.2 (Or.inl rfl) h.le)

theorem license (f : Frame) (role : OrdinaryDefinition f)
    (link : ConsiderationPresentation f) : Licensed f := by
  intro X P I R _ _ _ a content against available profile rank survey
  obtain ⟨⟨j⟩, step, cal⟩ := survey
  let _ : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  have respects (i : I) : StrictRanking (rank i) :=
    (strictMono_iff_forall_covBy _).mpr (step i)
  have bridge : DominanceReasonBridge profile available (ForBelief f a content against) := by
    intro y hy x hx gain
    obtain ⟨assess, applies, favors⟩ := cal x hx y hy
    refine (role _ _ _).mpr ⟨?_, applies, favors.mpr (fun i => ?_)⟩
    · rwa [f.beliefAbout]
    · exact not_maximal_of_lt (rank_lt_of_dominates (respects i) gain)
  have block (x) (hx : x ∈ available) (y) (hy : y ∈ available)
      (h : rank j (profile x) ≤ rank j (profile y)) :
      ¬ ForBelief f a content against x y := by
    intro counts
    have favors := ((role _ _ _).mp counts).2.2
    exact (cal x hx y hy).2.2.mp favors j (maximal_of_le h)
  refine ⟨bridge, ?_, ?_⟩
  · intro x hx y hy gain
    exact ⟨TruthCore.Results.Logic.BeliefReasonWitness.reasonAtBelief f a (against y)
      (content x) (bridge y hy x hx gain) (link _ _).mpr,
      block y hy x hx (rank_lt_of_dominates (respects j) gain).le⟩
  · intro x hx y hy tied
    exact block x hx y hy (congrArg (rank j) tied).le

open TruthCore.Results.Logic.StoppingRuleDominance.Detail
open Foundations Foundations.Item

theorem ranking : OriginalRanks := by
  intro R _ rank respects
  exact ⟨rank_lt_of_dominates respects part1.1, congrArg rank part5.1, congrArg rank part4.1⟩

theorem original (f : Frame) (standard : Licensed f) : Original f := by
  intro I R _ a p c r available hp hi hb
  constructor
  · intro hs
    obtain ⟨prefer, thin, tied⟩ := standard _ _ _ _ a p c available (prof rule1) r hs
    have other : StrictlyDominates (prof rule1 {ni}) (prof rule1 {b}) :=
      by rw [← part5.1]; exact part1.1
    exact ⟨prefer _ hb _ hp part1.1, prefer _ hb _ hi other,
      (thin _ hp _ hb part1.1).1, (thin _ hi _ hb other).1,
      tied _ hp _ hi part5.1, tied _ hi _ hp part5.1.symm⟩
  · intro hs
    have tied := (standard _ _ _ _ a p c available (prof rule3) r hs).2.2
    exact ⟨tied _ hp _ hb part4.1, tied _ hb _ hp part4.1.symm⟩

open TruthCore.Explanation.ContingentExistenceScope
open TruthCore.Explanation.PSRSelfApplication (Supported)
open TruthCore.Explanation.ContingentPSRProjection (ExistenceProjectionAt)

private theorem downstream (i : Bool) :
    coverage (scene i) .a (fun _ => True) {true} {false} = {true} := by
  ext x
  refine ⟨fun h => h.1, ?_⟩
  rintro (rfl : x = true)
  refine ⟨rfl, false, rfl, trivial, ?_, ?_, ?_⟩
  · cases i
    · exact trivial
    · exact Or.inl rfl
  · cases i <;> exact ⟨rfl, rfl, rfl⟩
  · intro _ h
    cases i
    · exact (h .b trivial).mp trivial
    · exact ((h .b trivial).mp (Or.inl rfl)).elim Bool.noConfusion id

private theorem regular (i : Bool) :
    Foundation (scene i) .a false true ∧ ¬ Explained (scene i) .a false := by
  have work (r t) : (scene i).explains .a r t ↔ r = false ∧ t = true := by
    cases i <;> exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  have none : ¬ Explained (scene i) .a false := fun ⟨_, h⟩ =>
    Bool.noConfusion ((work _ _).mp h).2
  refine ⟨⟨⟨?_, fun r h => (none ⟨r,h⟩).elim⟩,
    ⟨false, (work _ _).mpr ⟨rfl,rfl⟩, .base rfl⟩, ?_⟩, none⟩
  · cases i
    · exact trivial
    · exact Or.inl rfl
  · intro h
    cases h with
    | base ht => exact Bool.noConfusion (ht.1.2 false ((work _ _).mpr ⟨rfl,rfl⟩))
    | @step r _ he hs =>
      have hr := ((work _ _).mp he).1
      subst r
      cases hs with
      | base hb => exact hb.2 rfl
      | step he' _ => exact none ⟨_, he'⟩

private theorem hasSupport : Supported primitiveInquiry .a false :=
  ⟨true, rfl, rfl, rfl⟩

private theorem profiles (full i : Bool) :
    assessment full i = ({true}, OrderDual.toDual (if i then ∅ else {false}),
      OrderDual.toDual (if full = true ∨ i = false then ∅ else {false})) := by
  unfold assessment profileBy
  dsimp only
  rw [downstream]
  have no : ¬ WarrantedExplains (scene i) .a (fun _ => True) {false} false :=
    fun ⟨r, _, _, _, h, _⟩ => (regular i).2 ⟨r, h⟩
  have test : Contingent (scene i) .a false ↔ i = false := by
    cases i
    · exact ⟨fun _ => rfl, fun _ => ⟨trivial, .c, trivial, id⟩⟩
    · exact ⟨fun ⟨_, _, _, h⟩ => (h (Or.inl rfl)).elim, Bool.noConfusion⟩
  simp only [Prod.mk.injEq, OrderDual.toDual_inj, true_and, Set.ext_iff]
  cases full <;> cases i <;>
    simp_all [unresolvedBy, unsupported, contingentOnly, hasSupport]

private theorem own (i : Bool) :
    byOwn i = ({true}, OrderDual.toDual ∅, OrderDual.toDual ∅) := by
  have stop : (if i then NecessaryFact (scene i) .a else Terminal (scene i) .a) false := by
    cases i
    · exact (regular false).1.1
    · exact fun _ _ => Or.inl rfl
  unfold byOwn profileBy
  dsimp only
  rw [downstream]
  simp [Set.ext_iff, unresolvedBy, unsupported, ownCriterion, hasSupport, stop]
theorem comparison : TruthCore.Logic.FoundationPreference.Existence.Comparison := by
  obtain ⟨coh, _, _, _, bearer, detector, _, _, _, datum, _, tracks, _⟩ :=
    TruthCore.Results.Explanation.ContingentExistenceScope.bruteBearerControl
  have projection (i : Bool) : ExistenceProjectionAt (scene i) tokens .a := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases i <;> exact fun _ h => h
    · cases i <;> exact fun _ _ _ h => h
    · rintro x _ ⟨r, hr⟩
      have hx : x = true := by cases i <;> exact hr.2.2
      subst x
      exact ⟨.circumstance false, rfl, rfl, rfl⟩
  have nec : NecessaryFact (scene true) .a false := fun _ _ => Or.inl rfl
  have psr : ContingentPSR (scene true) .a := by
    intro x h
    cases x
    · obtain ⟨_, v, hv, hn⟩ := h
      exact (hn (nec v hv)).elim
    · exact ⟨false, rfl, rfl, rfl⟩
  refine ⟨?_, nec, ⟨bearer, (regular false).2⟩,
    TruthCore.Results.Explanation.ContingentPSRProjection.localExistenceOfContingentFacts
      _ _ _ psr (projection true), ?_, ?_, (own true).trans (own false).symm, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_, ?_, projection i, downstream i, ?_, ?_⟩
    · cases i
      · exact coh
      · exact fun _ _ => Iff.rfl
    · cases i
      · exact detector
      · exact ⟨Or.inr trivial, .b, trivial, fun h => h.elim Bool.noConfusion id⟩
    · cases i
      · exact (regular false).1
      · exact (regular true).1
    · cases i
      · exact (regular false).2
      · exact (regular true).2
    · cases i <;> exact datum
    · cases i
      · exact tracks
      · exact fun _ _ _ => Or.inl rfl
  · intro h
    obtain ⟨_, _, _, contra⟩ := h false bearer
    cases contra
  · rw [profiles, profiles]
    exact ⟨⟨le_rfl, Set.empty_subset _, le_rfl⟩, fun h => h.2.1 (show false ∈
      ({false} : Set Bool) from rfl)⟩
  · rw [profiles, profiles]
    exact fun h => h.2.1 (show false ∈ ({false} : Set Bool) from rfl)
  · rw [profiles, profiles]
    exact fun h => h.2.2 (show false ∈ ({false} : Set Bool) from rfl)

theorem matched : Advantage := comparison.2.2.2.2.2.1

theorem preference {I R : Type} [Preorder R] (f : Frame) (a : f.Agent)
    (content : Bool ↪ f.Content) (against : Bool ↪ f.Consideration)
    (rank : I → Profile Bool → R) (standard : Licensed f)
    (casesData : Advantage) (survey : Application f a content against rank) :
    Verdict f a content against := by
  obtain ⟨prefer, rest, _⟩ := standard _ _ _ _ a content against Set.univ (assessment true)
    rank survey
  exact ⟨prefer false trivial true trivial casesData, rest true trivial false trivial casesData⟩

private theorem priorityRank (i : Bool) : StrictRanking (priority i) := by
  intro p q h
  apply Prod.Lex.toLex_strictMono
  refine lt_iff_le_not_ge.mpr ⟨⟨?_, h.le⟩, fun h' => h.not_ge h'.2⟩
  cases i
  · exact h.le.2.1
  · exact h.le.2.2

private theorem table (winner actual : Bool) :
    OrdinaryDefinition (investigator winner actual) ∧
    ConsiderationPresentation (investigator winner actual) := by
  constructor
  · intro _ _ _
    exact ⟨fun h => ⟨trivial, trivial, h⟩, fun h => h.2.2⟩
  · intro _ _
    exact ⟨fun h => ⟨!winner, h, by cases winner <;> decide⟩, fun ⟨_, h, _⟩ => h⟩

private theorem tableSurvey {I : Type} [Nonempty I] (winner actual full : Bool)
    (which : I → Bool)
    (better : ∀ i, priority (which i) (assessment full (!winner)) <
      priority (which i) (assessment full winner)) :
    Survey (investigator winner actual) () (.refl _) (.refl _) Set.univ (assessment full)
      (fun i => priority (which i)) := by
  refine ⟨inferInstance, fun i _ _ h => priorityRank _ h.lt, ?_⟩
  intro x _ y _
  refine ⟨trivial, trivial, ?_⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  constructor
  · rintro ⟨hx, hy⟩ j
    change x = winner at hx
    change y ≠ winner at hy
    have e : y = !winner := by cases y <;> cases winner <;> simp_all <;> rfl
    rw [hx, e]
    exact not_maximal_of_lt (better j)
  · intro h
    by_cases same : x = y
    · subst y
      exact (h i (maximal_of_le le_rfl)).elim
    by_cases win : x = winner
    · exact ⟨win, fun hy => same (win.trans hy.symm)⟩
    have e : x = !winner ∧ y = winner := by
      cases x <;> cases y <;> cases winner <;> simp_all <;> exact ⟨rfl,rfl⟩
    rw [e.1, e.2] at h
    exact (h i (maximal_of_le (better i).le)).elim

theorem sensitivity : Sensitivity := by
  have gap : OrderDual.toDual ({false} : Set Bool) < OrderDual.toDual ∅ :=
    lt_iff_le_not_ge.mpr ⟨Set.empty_subset _, fun h => h (show false ∈
       ({false} : Set Bool) from rfl)⟩
  have lower : priority true (assessment false true) < priority true (assessment false false) := by
    rw [profiles, profiles]
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl gap)
  refine ⟨?_, ?_, lower, ?_⟩
  · intro actual
    obtain ⟨role, link⟩ := table true actual
    have app : Application (investigator true actual) () (.refl _) (.refl _) priority :=
      tableSurvey true actual true id fun i => rank_lt_of_dominates (priorityRank i) matched
    exact ⟨role, link, app, preference _ _ _ _ _ (license _ role link) matched app⟩
  · rw [profiles, profiles]
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl gap)
  · intro actual
    obtain ⟨role, link⟩ := table false actual
    exact ⟨role, link, tableSurvey false actual false (fun _ : Unit => true) (fun _ => lower),
      ⟨rfl, Bool.noConfusion⟩, Bool.noConfusion⟩

open TruthCore.Logic.EpistemicReasons

/-- Transcription to the thin existential. The witness comes from the
verdict and carries no claim of independent warrant. -/
theorem reasonWitness (f : Frame) (a : f.Agent) (content : Bool ↪ f.Content)
    (against : Bool ↪ f.Consideration) (h : Verdict f a content against) :
    ThereAreEpistemicReasons f.Reason := by
  exact ⟨a, content true, h.2.1⟩

/-- The original comparison also has a witness when its own input is supplied. -/
theorem originalWitness {I R : Type} [Preorder R] (f : Frame) (a : f.Agent)
    (content : Set Item ↪ f.Content) (against : Set Item ↪ f.Consideration)
    (available : Set (Set Item)) (rank : I → Profile Item → R) (h : Original f)
    (hs : OriginalApplication f a content against available rank) :
    ThereAreEpistemicReasons f.Reason := by
  obtain ⟨hp, hi, hb, survey⟩ := hs
  have result := (h I R a content against rank available hp hi hb).1 survey
  exact ⟨a, content {np}, result.2.2.1⟩

end TruthCore.Results.Logic.FoundationPreference
