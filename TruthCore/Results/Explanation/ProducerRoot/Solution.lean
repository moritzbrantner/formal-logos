module

public import TruthCore.Explanation.ProducerRoot
public import TruthCore.Results.Causality.GradesAtBeingRoutes.Solution
public import TruthCore.Results.Explanation.AbstractValueFoundation.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.ProducerRoot

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.NecessaryRootUniqueness
open TruthCore.Causality.NecessaryConcreteUnderived
open TruthCore.Causality.NecessarySupportCoverage
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.Round2Grounding (EsseCausesAreConcrete)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism

/-- Descend among existence facts to an actual concrete root necessary at w. -/
theorem actualRoot {W B R F : Type} (m : Profile W B) (holds : W → F → Prop)
    (exist : B → F) (explains : W → F → F → Prop) (CausesIn : B → B → R → Prop) (esse : R)
    (w : W) (hCoh : Coherent (arenaOn m holds exist explains))
    (hSound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (hNec : ContingentExistenceNecessitatedAt (arenaOn m holds exist explains) w)
    (hEx : ContingentExistenceReasonsAreExercisesAt (arenaOn m holds exist explains)
      CausesIn esse w)
    (hConc : EsseCausesAreConcrete m CausesIn esse)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (hPath : NecessarySupportHasReasonPath m w exist explains) :
    NecessaryActualRootAt m w := by
  let A := arenaOn m holds exist explains
  let eligible : F → Prop := fun f =>
    ∃ x, f = exist x ∧ holds w f ∧ (m.concrete x ∨ Contingent A w f)
  obtain ⟨z, hz⟩ := hSome
  obtain ⟨_, ⟨x, rfl, hx, hor⟩, hmin⟩ :=
    TruthCore.Logic.RootDescent.acc_exists_minimal (P := eligible)
      (fun _ _ => Classical.em _) (hSound.2.transGen.apply (exist z))
      ⟨z, rfl, hz.1, Or.inr hz⟩
  have stable : ¬ Contingent A w (exist x) := by
    intro hc
    obtain ⟨r, hr, hcarry⟩ := hNec x hc
    have hrc : Contingent A w r := failure_transport (Access A) w
      (fun v => holds v r) (fun v => holds v (exist x)) hcarry (hSound.1 w _ _ hr).1 hc.2
    by_cases he : IsExistenceFact A r
    · obtain ⟨y, hy⟩ := he
      exact hmin r (.single hr) ⟨y, hy, hrc.1, Or.inr hrc⟩
    · obtain ⟨y, hy, hcause⟩ := hEx r x hrc he hr
      exact hmin (exist y) (.head hy (.single hr))
        ⟨y, rfl, (hSound.1 w _ _ hy).1, Or.inl (hConc y x hcause)⟩
  have hactual : TruthCore.Causality.NecessaryRootFork.ActualConcrete m w x :=
    ⟨hor.resolve_right stable, (hCoh w x).1 hx⟩
  have hn : TruthCore.German.Kant.CosmologicalInference.NecessaryAt m.ontic w x := by
    intro v hv
    by_contra h
    exact stable ⟨hx, v, hv, fun ht => h ((hCoh v x).1 ht)⟩
  refine ⟨x, ⟨hactual, ?_⟩, hn⟩
  intro y hy
  obtain ⟨b, hb, hpath⟩ := hPath x hactual hn ⟨y, hy⟩
  exact hmin (exist b) hpath ⟨b, rfl, (hCoh w b).2 hb.2.1, Or.inl hb.1⟩

/-- Restrict both the grades and genus assumptions to esse. -/
theorem uniqueRoot {W B R : Type} (m : Profile W B) (w : W)
    (InAct : B → R → Prop) (MoreIn : R → B → B → Prop)
    (CausesIn : B → B → R → Prop) (esse : R)
    (hRoot : NecessaryActualRootAt m w) (hEM : ExcludedMiddle)
    (hGenus : MaximumInBeingCausesAllBeingsReading InAct MoreIn CausesIn esse)
    (hExisting : ExistingInActAt m.ontic InAct esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w CausesIn esse)
    (hApproach : GradesToMaximumAtBeing InAct MoreIn esse) :
    UniqueNecessaryActualRootAt m w := by
  obtain ⟨n, hr, hn⟩ := hRoot
  obtain ⟨_, _, hcommon⟩ := TruthCore.Causality.DirectEsseRootRoute.necessaryRootCommonGround
    m w (fun x (_ : Unit) => InAct x esse) (fun (_ : Unit) => MoreIn esse)
    (fun c x (_ : Unit) => CausesIn c x esse) () n hr hn hEM (fun _ => hGenus)
    hExisting hEsse (fun _ => hApproach)
  refine ⟨n, hr, hn, ?_⟩
  intro x hx
  rcases hEM (x = n) with heq | hne
  · exact heq
  · exact (hx.2 n (hcommon x hx.1 hne)).elim

/-- Coverage extends the exclusion of existing concrete grounds to every world. -/
theorem underived {W B : Type} (m : Profile W B) (w : W)
    (hRoot : NecessaryActualRootAt m w) (hCov : NecessarySupportActuallyCovered m w) :
    NecessaryConcreteUnderivedAt m w := by
  obtain ⟨n, hr, hn⟩ := hRoot
  refine ⟨n, hr.1.1, hr.1.2, hn, ?_⟩
  intro v a ha hv hg
  obtain ⟨b, hb⟩ := hCov v a n ha hr.1.1 hn hv hg
  exact hr.2 b hb

/-- The selected necessary root supplies the witness for the open naming rule. -/
theorem godExists {W B R : Type} (m : Profile W B) (w : W)
    (InAct : B → R → Prop) (MoreIn : R → B → B → Prop)
    (CausesIn : B → B → R → Prop) (esse : R)
    (PriorSimply ComponentOf : B → B → Prop) (IsGod : B → Prop)
    (hRoot : NecessaryActualRootAt m w) (hEM : ExcludedMiddle)
    (hPrior : SimplyPriorIsActualConcreteGround m w PriorSimply)
    (hGenus : MaximumInBeingCausesAllBeingsReading InAct MoreIn CausesIn esse)
    (hExisting : ExistingInActAt m.ontic InAct esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w CausesIn esse)
    (hApproach : GradesToMaximumAtBeing InAct MoreIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hTransfer : UniversalCauseTransfersPerfections InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf IsGod) :
    GodExists IsGod := by
  obtain ⟨n, hr, _⟩ := hRoot
  have hFirst : IsFirstBeing PriorSimply n := by
    intro y hy
    rcases hEM (y = n) with heq | hne
    · exact heq
    · exact (hr.2 y (hPrior y n hne hy)).elim
  have hIdent : ∀ y, IsMaximumIn InAct MoreIn esse y → y = n :=
    TruthCore.Causality.DirectEsseRootRoute.maximumEqualsRoot
      m w (fun x (_ : Unit) => InAct x esse) (fun (_ : Unit) => MoreIn esse)
      (fun c x (_ : Unit) => CausesIn c x esse) () n hr hEM (fun _ => hGenus) hExisting hEsse
  obtain ⟨y, hy⟩ := TruthCore.Results.Causality.GradesAtBeingRoutes.maximumExistsOfExistingRootAtBeing
    m w InAct MoreIn esse n hr hExisting hApproach hEM
  have hnMax : IsMaximumIn InAct MoreIn esse n := (hIdent y hy) ▸ hy
  have hFirstMax : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply := by
    intro z hz
    exact (hIdent z hz) ▸ hFirst
  have hName :=
    TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer.reducedDescription
      InAct MoreIn CausesIn esse ComponentOf PriorSimply IsGod
      hBeing hTransfer hNoComponent hFirstMax hFull
  exact ⟨n, hName n hnMax (hGenus n hnMax) hIdent⟩

open TruthCore.Causality.NecessarySupportCoverage.Control (Tri)
open TruthCore.Explanation.ProducerRoot.Example

private def rank : Option Tri → Nat
  | some .t0 => 0
  | none => 1
  | some .t1 => 2
  | some .t2 => 3

private def groundRank : Tri → Nat
  | .t1 => 0
  | _ => 1

/-- A contingent supporter is compatible with the path premise.
Removing a single correspondence requirement can leave no necessary root. -/
theorem pathControls : PathControls := by
  have both : ∀ e, Coherent (arena e) ∧ FactiveWellFoundedAt (arena e) false ∧
      ContingentExistenceNecessitatedAt (arena e) false ∧
      ContingentExistenceReasonsAreExercisesAt (arena e) causes () false ∧
      TruthCore.Causality.Round2Grounding.EsseCausesAreConcrete (model e) causes () ∧
      SomeContingentExistenceAt (arena e) false := by
    intro e
    refine ⟨fun _ _ => Iff.rfl, ⟨?_, ?_⟩, ?_, ?_, fun _ _ _ => trivial,
      .t1, rfl, true, trivial, by intro h; cases h⟩
    · rintro w r f ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨trivial, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, trivial⟩
    · apply TruthCore.Results.Explanation.AbstractValueFoundation.Control.wf_of_rank _ rank
      rintro r f ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide
    · rintro x ⟨_, v, _, hv⟩
      cases x with
      | t0 | t2 => exact absurd trivial hv
      | t1 => exact ⟨none, ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, fun _ _ h => h⟩
    · rintro r x _ hne ⟨_, ⟨rfl, _⟩ | ⟨rfl, hx⟩ | ⟨rfl, _⟩⟩
      · exact absurd ⟨.t0, rfl⟩ hne
      · cases hx
        exact ⟨.t0, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, rfl, rfl⟩
      · exact absurd ⟨.t1, rfl⟩ hne
  have via : ∀ e, NecessarySupportHasReasonPath (model e) false some reasons →
      NecessaryActualRootAt (model e) false := by
    intro e
    obtain ⟨hc, hs, hn, he, hk, hp⟩ := both e
    exact actualRoot (model e) holds some reasons causes () false hc hs hn he hk hp
  have path : NecessarySupportHasReasonPath (model false) false some reasons := by
    rintro x _ _ ⟨y, _, _, _, _, rfl | ⟨h, _⟩⟩
    · exact ⟨.t1, ⟨trivial, rfl, rfl, rfl, Or.inl rfl⟩,
        .single ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩
    · cases h
  have absent : ¬ NecessaryActualRootAt (model true) false := by
    rintro ⟨x, hr, hn⟩
    cases x with
    | t0 => exact hr.2 .t1 ⟨trivial, rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
    | t1 => cases hn true trivial
    | t2 => exact hr.2 .t1 ⟨trivial, rfl, rfl, rfl, Or.inl rfl⟩
  refine ⟨?_, path, via false path, fun h => absent (via true h), absent⟩
  intro e
  obtain ⟨hc, hs, hn, he, hk, hp⟩ := both e
  refine ⟨hc, hs, hn, he, hk, hp, ?_, ?_, ?_⟩
  · apply TruthCore.Results.Explanation.AbstractValueFoundation.Control.wf_of_rank _
      (fun x => groundRank x.val)
    rintro ⟨a, _⟩ ⟨b, _⟩ ⟨_, ha, hb | ⟨_, hb⟩⟩ <;>
      change a = .t1 at ha <;> subst a
    · change b = .t2 at hb
      subst b
      exact Nat.zero_lt_succ 0
    · change b = .t0 at hb
      subst b
      exact Nat.zero_lt_succ 0
  · rintro v a b ha _ _ hv hg
    obtain ⟨rfl, hrest⟩ := hg
    exact ⟨a, ha, hv, rfl, hrest⟩
  · intro h
    have impossible := h false ⟨.t1, trivial⟩ ⟨.t2, trivial⟩ rfl (fun _ _ => trivial)
      ⟨rfl, rfl, Or.inl rfl⟩ true trivial
    cases impossible

end TruthCore.Results.Explanation.ProducerRoot
