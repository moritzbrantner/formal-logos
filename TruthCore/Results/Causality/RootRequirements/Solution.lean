module

public import TruthCore.Causality.RootRequirements
public import TruthCore.Results.Modal.PopulationRequirements.Solution
public import TruthCore.Results.Causality.RetainedGround.Solution

@[expose] public section
namespace TruthCore.Results.Causality.RootRequirements
open TruthCore.Modal.PopulationRequirements
open TruthCore.Results.Modal.PopulationRequirements (follow amalgamate)
open TruthCore.Causality.RootRequirements
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.SubtractionArgument (ConcretePresence)
open TruthCore.Causality.RetainedGround.Model (fork Role)
open TruthCore.Causality.RetainedGround.Model.Role

private theorem alone {W B : Type} {m : Profile W B} {w : W} {n : B}
    (hn : ActualRoot m w n) : Admissible (actual m w) {n} := by
  constructor
  · intro x hx A hA
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain ⟨_, ⟨y, hy⟩, rfl⟩ := hA
    exact (hn.2 y hy).elim
  · intro A hA
    rw [Set.mem_singleton_iff.mp hA]
    exact ⟨n, rfl, hn.1⟩

private theorem terminal {W B : Type} {m : Profile W B} {w : W} {n z : B}
    (hn : ActualRoot m w n) (p : Forces (actual m w) n z) : n = z :=
  (Set.mem_singleton_iff.mp (follow (alone hn).1 (show n ∈ ({n} : Set B) from rfl) p)).symm

theorem calibration : Calibration := by
  intro W B m w
  have sound : Sound (actual m w) m.ontic.frame (ConcretePresence m) w ↔
      TruthCore.Causality.RetainedGround.Shared m w ∧
      TruthCore.Causality.RetainedGround.Retention m w := by
    constructor
    · intro h
      constructor
      · intro v hv
        obtain ⟨x, hx, here⟩ := (h v hv).2 {x | ActualConcrete m w x} rfl
        exact ⟨x, here, hx.2⟩
      · intro x hx hg v hv he
        obtain ⟨y, hy, edge⟩ := (h v hv).1 x ⟨hx.1, he⟩
          {y | ActualConcreteGround m w y x} ⟨hx, hg, rfl⟩
        exact ⟨y, edge, hy.2⟩
    · rintro ⟨shared, keep⟩ v hv
      constructor
      · rintro x hx A ⟨here, hg, rfl⟩
        obtain ⟨y, hy, he⟩ := keep x here hg v hv hx.2
        exact ⟨y, ⟨hy.1, he⟩, hy⟩
      · intro A hA
        rw [Set.mem_singleton_iff.mp hA]
        obtain ⟨x, hx, he⟩ := shared v hv
        exact ⟨x, ⟨hx.1, he⟩, hx⟩
  have survive : TruthCore.Causality.NecessaryConcreteRouteBridge.NecessaryActualRootAt m w →
      Survival (actual m w) m.ontic.frame (ConcretePresence m) w := by
    rintro ⟨n, hn, always⟩ u v hu hv A ha
    refine ⟨{n}, ?_, (alone hn).1, (alone hn).2 A ha⟩
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨⟨hn.1.1, always _ hu⟩, ⟨hn.1.1, always _ hv⟩⟩
  refine ⟨sound, survive, fun n hn => ⟨?_, ?_⟩⟩
  · rintro ⟨D, base, directed⟩
    have path (x : B) (hx : ActualConcrete m w x) : Forces (actual m w) x n := by
      obtain ⟨z, _, xz, nz⟩ :=
        (directed {x | ActualConcrete m w x} (base rfl)).1 x hx n hn.1
      exact (terminal hn nz).symm ▸ xz
    refine ⟨path, ⟨n, hn, fun x hx => terminal hx (path x hx.1)⟩, ?_, ?_⟩
    · intro x hx ne
      rcases Relation.ReflTransGen.cases_head (path x hx) with eq | ⟨y, step, _⟩
      · exact (ne eq).elim
      · have eq : ({y} : Set B) = {z | ActualConcreteGround m w z x} := step.2.2
        exact ⟨y, (Set.ext_iff.mp eq y).mp rfl, fun z hz => (Set.ext_iff.mp eq z).mpr hz⟩
    · intro shared keep
      refine ⟨n, hn, fun v hv => ?_⟩
      obtain ⟨x, hx, he⟩ := shared v hv
      exact (follow ((sound.mpr ⟨shared, keep⟩) v hv).1 ⟨hx.1, he⟩ (path x hx)).2
  · intro hr shared ht
    have isolate (x : B) (hx : ActualRoot m w x) :
        ∃ v, m.ontic.frame.access w v ∧ pop (ConcretePresence m) v ⊆ {x} := by
      apply ht w hr _ _ (alone hx)
      exact Set.singleton_subset_iff.mpr hx.1
    constructor
    · refine ⟨fun ha => ⟨n, hn, ?_⟩, fun h => amalgamate _ _ _ _ ht (survive h)⟩
      intro v hv
      obtain ⟨u, hu, sub⟩ := isolate n hn
      obtain ⟨z, hz, merge⟩ := ha u v hu hv
      obtain ⟨x, hx, he⟩ := shared z hz
      have pair := merge x ⟨hx.1, he⟩
      exact (Set.mem_singleton_iff.mp (sub pair.1)) ▸ pair.2.2
    · rintro ⟨y, hy, always⟩
      refine ⟨y, hy, fun x hx => ?_⟩
      obtain ⟨v, hv, sub⟩ := isolate x hx
      exact (Set.mem_singleton_iff.mp (sub ⟨hy.1.1, always v hv⟩)).symm

theorem alternationTest : AlternationTest := by
  have alt := RetainedGround.alternation
  obtain ⟨_, ⟨n, hn, _⟩, shared, keep, root, _, _, _⟩ := alt
  obtain ⟨sound, surv, costs⟩ := calibration _ _ fork none
  have fail : ¬ TruthCore.Case.Catholicism.StageOne.NecessaryIndividual.AbsenceAmalgamation
      fork.ontic.frame (ConcretePresence fork) none := by
    intro ha
    obtain ⟨v, _, inside⟩ := ha (some false) (some true) trivial trivial
    have atMiddle (b : Bool) (hv : v = none ∨ v = some b) : False := by
      obtain ⟨l, r⟩ := inside (middle b) ⟨trivial, hv⟩
      have left : some false = none ∨ some false = some b := l.2
      have right : some true = none ∨ some true = some b := r.2
      cases b <;> simp_all
    cases v with
    | none => exact atMiddle false (Or.inl rfl)
    | some b => exact atMiddle b (Or.inr rfl)
  refine ⟨RetainedGround.alternation, sound.mpr ⟨shared, keep⟩, surv root, ?_,
    fun h => fail (amalgamate _ _ _ _ h (surv root)), fail⟩
  intro hd
  have edge (b : Bool) : ActualConcreteGround fork none (middle b) recipient :=
    ⟨trivial, Or.inl rfl, Or.inl rfl, trivial, trivial⟩
  have ne : recipient ≠ n := fun eq => hn.2 (middle false) (eq ▸ edge false)
  obtain ⟨x, _, unique⟩ :=
    ((costs n hn).1 hd).2.2.1 recipient ⟨trivial, trivial⟩ ne
  exact Role.noConfusion ((unique _ (edge false)).trans (unique _ (edge true)).symm)
    (fun e => Bool.noConfusion e)

end TruthCore.Results.Causality.RootRequirements
