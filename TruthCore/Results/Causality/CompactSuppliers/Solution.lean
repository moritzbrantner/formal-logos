module

public import TruthCore.Causality.CompactSuppliers
public import TruthCore.Results.Causality.ActualUnderivedEssenceEsse.Solution
public import TruthCore.Results.Causality.NecessarySupportCoverage.Solution

@[expose] public section
namespace TruthCore.Results.Causality.CompactSuppliers
open TruthCore.Causality.CompactSuppliers
open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryRootFork (ActualGroundingWF)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.SubtractionArgument (ConcretePresence)
open TruthCore.Causality.CompactAncestry (CompactPopulation)
open TruthCore.Causality.RetainedGround (Shared Retention)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual (AccessibleSuccessor AbsenceAmalgamation)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.NecessaryConcreteUnderived (concreteOntic concreteSupport)
open TruthCore.Causality.ActualUnderivedEssenceEsse (ActualNecessaryWellFounded)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Results.Causality.NecessarySupportCoverage (wf_of_rank presentSupportWF)

theorem witness {W B : Type} (m : Profile W B) (w : W) (T : TopologicalSpace B)
    (hAccess : AccessibleSuccessor m.ontic.frame w)
    (hMeet : AbsenceAmalgamation m.ontic.frame (ConcretePresence m) w)
    (hClosed : ClosedPresence m w T) : CompactWitness m w T := by
  let _ := T
  obtain ⟨v, hv⟩ := hAccess
  let V := {u // m.ontic.frame.access w u}
  let _ : Nonempty V := ⟨⟨v, hv⟩⟩
  let pop (u : V) := {x | ConcretePresence m x u.val}
  have directed : Directed (· ⊇ ·) pop := by
    intro a b
    obtain ⟨c, hc, h⟩ := hMeet _ _ a.property b.property
    exact ⟨⟨c, hc⟩, fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩
  intro s compact hit
  by_contra absent
  have disjoint : Disjoint s (⋂ u, pop u) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx h
    have holds := Set.mem_iInter.mp h
    exact absent ⟨x, hx, (holds ⟨v, hv⟩).1, fun a ha => (holds ⟨a, ha⟩).2⟩
  obtain ⟨u, hu⟩ := IsCompact.elim_directed_family_closed compact pop
    (fun a => hClosed _ a.property) disjoint directed
  obtain ⟨x, hx, present⟩ := hit _ u.property
  exact Set.disjoint_left.mp hu hx present

theorem individual {W B : Type} (m : Profile W B) (w : W) (T : TopologicalSpace B)
    (hFind : CompactWitness m w T) (hPop : CompactPopulation m w T)
    (hShared : Shared m w) : NecessaryConcreteAt m w := by
  obtain ⟨x, hx, hc, hn⟩ := hFind {x | ActualConcrete m w x} hPop (by
    intro v hv
    obtain ⟨y, hy, he⟩ := hShared v hv
    exact ⟨y, hy, hy.1, he⟩)
  exact ⟨x, hc, hx.2, hn⟩

theorem supply {W B : Type} (m : Profile W B) (w : W) (T : TopologicalSpace B)
    (hFind : CompactWitness m w T) (hSup : CompactSupplies m w T)
    (hKeep : Retention m w) : NecessarySupply m w := by
  intro x hx hn grounds
  obtain ⟨y, hy, _, necessary⟩ :=
    hFind {y | ActualConcreteGround m w y x} (hSup x hx hn) (by
      intro v hv
      obtain ⟨z, hz, he⟩ := hKeep x hx grounds v hv (hn v hv)
      exact ⟨z, hz, hz.1, he⟩)
  exact ⟨y, hy, necessary⟩

theorem restrict {W B : Type} (m : Profile W B) (w : W) (hWF : ActualGroundingWF m w) :
    SupplierDescent m w := by
  exact Subrelation.wf (fun {_ _} h => h.2.2) (presentSupportWF m w hWF)

theorem root {W B : Type} (m : Profile W B) (w : W) (hEM : ExcludedMiddle)
    (hSome : NecessaryConcreteAt m w) (hSupply : NecessarySupply m w)
    (hDesc : SupplierDescent m w) : NecessaryActualRootAt m w := by
  obtain ⟨x, hc, he, hn⟩ := hSome
  let o := concreteOntic m
  let R := fun v a b => NecessaryAt o w a ∧ concreteSupport m v a b
  have wf : ActualNecessaryWellFounded o R w :=
    Subrelation.wf (fun {_ _} h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) hDesc
  have double := ActualUnderivedEssenceEsse.actual_source_not_not o R w
    ⟨⟨x, hc⟩, he, hn⟩ wf (fun _ _ _ _ h => h.1)
  rcases hEM (NecessaryActualRootAt m w) with yes | no
  · exact yes
  apply False.elim
  apply double
  rintro ⟨a, ha, necessary, minimal⟩
  apply no
  refine ⟨a.val, ⟨⟨a.property, ha⟩, ?_⟩, necessary⟩
  intro y hy
  obtain ⟨z, hz, nz⟩ := hSupply _ ⟨a.property, ha⟩ necessary ⟨y, hy⟩
  exact minimal ⟨z, hz.1⟩ hz.2.1 ⟨nz, hz.2.2⟩

open Model

private theorem here (r x : Option Nat) : ActualConcrete (scene r) 0 x := by
  refine ⟨trivial, Or.inr ?_⟩
  cases x with
  | none => exact trivial
  | some k => exact Nat.zero_le k

private theorem common (r : Option Nat) (hr : r = none ∨ r = some 0) : Common r := by
  have dep (n : Nat) : (scene r).ontic.ExistsAt n r := Or.inl rfl
  have hits (n : Nat) : (scene r).ontic.ExistsAt n (some (n + 1)) :=
    Or.inr (Nat.le_succ n)
  have diff (n : Nat) : some (n + 1) ≠ r := by
    rcases hr with rfl | rfl <;> simp
  have edge (n : Nat) : ActualConcreteGround (scene r) 0 (some (n + 1)) r :=
    ⟨trivial, (here _ _).2, (here _ _).2, dep 0, diff n, rfl⟩
  have sub (a b : Nat) (h : a ≤ b) (x : Option Nat)
      (hx : ConcretePresence (scene r) x b) : ConcretePresence (scene r) x a := by
    refine ⟨trivial, ?_⟩
    rcases hx.2 with he | hb
    · exact Or.inl he
    right
    cases x with
    | none => exact trivial
    | some k => exact Nat.le_trans h hb
  refine ⟨⟨0, trivial⟩, ?_, ?_, ?_, fun v _ => ⟨r, here r r, dep v⟩, ?_, ?_,
    fun n _ => dep n, ?_, ?_⟩
  · exact fun a b _ _ => ⟨max a b, trivial, fun x hx =>
      ⟨sub _ _ (le_max_left a b) x hx, sub _ _ (le_max_right a b) x hx⟩⟩
  · intro n _
    have limit : ConcretePresence (scene r) none n := ⟨trivial, Or.inr trivial⟩
    exact (OnePoint.isClosed_iff_of_mem (X := Nat)
      (s := {x | ConcretePresence (scene r) x n}) limit).mpr (isClosed_discrete _)
  · unfold CompactPopulation
    rw [show {x | ActualConcrete (scene r) 0 x} = Set.univ from Set.eq_univ_of_forall (here r)]
    exact isCompact_univ (X := OnePoint Nat)
  · rintro x _ ⟨y, hy⟩ n _ _
    have eq : x = r := hy.2.2.2.2.2
    subst x
    exact ⟨_, edge n, hits n⟩
  · apply wf_of_rank _ (fun x => if x.val = r then 1 else 0)
    rintro a b ⟨_, _, ha, hb⟩
    rw [ite_eq_right ha, ite_eq_left hb]
    exact Nat.zero_lt_one
  · exact fun n => ⟨_, trivial, hits n, hits n, dep n, diff n, rfl⟩
  · intro k
    refine ⟨⟨here _ _, fun _ g => diff k g.2.2.2.2.2⟩, edge k, ?_⟩
    intro necessary
    rcases necessary (k + 2) trivial with h | h
    · exact diff k h
    · exact Nat.not_succ_le_self (k + 1) h

theorem comparison : Model.Comparison := by
  have ⟨access, meet, _, _, _, keep, _, _, actual, _⟩ := common none (Or.inl rfl)
  have ⟨a, h, closedPop, pop, overlap, retains, wf, _⟩ := common (some 0) (Or.inr rfl)
  have only (x : Option Nat) (hx : NecessaryAt (scene none).ontic 0 x) : x = none := by
    cases x with
    | none => rfl
    | some n =>
      rcases hx (n + 1) trivial with h | h
      · exact h
      · exact (Nat.not_succ_le_self n h).elim
  have missing : ¬ NecessarySupply (scene none) 0 := by
    intro supplies
    obtain ⟨y, hy, hn⟩ := supplies none (here _ _) (fun _ _ => Or.inl rfl)
      (actual 0)
    exact hy.2.2.2.2.1 (only y hn)
  have compact : CompactSupplies (scene (some 0)) 0 topology := by
    intro x _ _
    by_cases h : x = some 0
    · subst x
      have limit : ActualConcreteGround (scene (some 0)) 0 none (some 0) :=
        ⟨trivial, Or.inr trivial, Or.inr trivial, Or.inl rfl, nofun, rfl⟩
      have closed := (OnePoint.isClosed_iff_of_mem (X := Nat)
        (s := {a | ActualConcreteGround (scene (some 0)) 0 a (some 0)}) limit).mpr
          (isClosed_discrete _)
      exact closed.isCompact
    · rw [show {y | ActualConcreteGround (scene (some 0)) 0 y x} = ∅ from
        Set.eq_empty_of_forall_notMem (fun _ g => h g.2.2.2.2.2)]
      exact @isCompact_empty _ topology
  have hr : ActualRoot (scene (some 0)) 0 none :=
    ⟨here _ _, fun _ g => nomatch g.2.2.2.2.2⟩
  have hn : NecessaryAt (scene (some 0)).ontic 0 none := fun _ _ => Or.inr trivial
  have selectGood := witness _ _ _ a h closedPop
  have supplied := supply _ _ _ selectGood compact retains
  have start := individual _ _ _ selectGood pop overlap
  have desc := restrict _ _ wf
  refine ⟨⟨common none (Or.inl rfl), missing, ?_, ?_⟩,
    common (some 0) (Or.inr rfl), compact, supplied,
    root _ _ Classical.em start supplied desc, hr, hn⟩
  · rintro ⟨x, hx, nx⟩
    obtain rfl := only x nx
    obtain ⟨y, hy⟩ := actual 0
    exact hx.2 y hy
  · rintro T ⟨closed, supplies⟩
    exact missing (supply _ _ T (witness _ _ T access meet closed) supplies keep)

theorem fromAll {W B : Type} (m : Profile W B) (w : W)
    (hAll : TruthCore.Causality.NecessarySupportActualScope.ActualNoContingentConcreteSupport m w) :
    NecessarySupply m w := by
  rintro x hx hn ⟨y, hy⟩
  exact ⟨y, hy, hAll ⟨y, hy.1⟩ ⟨x, hx.1⟩ hy.2.1 hn hy.2.2⟩

theorem difference : Model.Difference := by
  obtain ⟨_, good, _, supplies, _⟩ := comparison
  obtain ⟨_, _, _, _, _, _, _, hn, _, h⟩ := good
  obtain ⟨_, edge, absent⟩ := h 0
  exact ⟨supplies, fun all => absent (all ⟨_, edge.1⟩ ⟨some 0, trivial⟩ edge.2.1 hn edge.2.2)⟩

end TruthCore.Results.Causality.CompactSuppliers
