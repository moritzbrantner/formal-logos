module

public import TruthCore.Causality.ContingentLocation
public import TruthCore.Results.Causality.GroundedOccupantRegress.Solution

@[expose] public section
namespace TruthCore.Results.Causality.ContingentLocation
open TruthCore.Causality.BruteFoundationBoundary (Profile EveryContingentGroundedAt)
open TruthCore.Causality.GroundedOccupantRegress
open TruthCore.Causality.ContingentLocation
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Ontology.Naturalism (ConcreteNaturalism)
open TruthCore.Ontology.Spatiotemporal (Frame Located)
open TruthCore.Logic (ExcludedMiddle)

theorem restrict {W B : Type} (m : Profile W B) (w : W) (P : B → Prop)
    (h : ConcreteNaturalism m.ontic m.concrete P w) : Restricted m w P := by
  exact fun x hx ht => h x ht.1 hx

theorem atRoot {W B : Type} (m : Profile W B) (w : W) (F : Frame B)
    (x : {b // ActualConcrete m w b}) (hPath : UnlocatedRootPath m w F x)
    (hLoc : Restricted m w (Located F)) (em : ExcludedMiddle) : NecessaryActualRootAt m w := by
  obtain ⟨r, _, hr, hOut⟩ := hPath
  refine ⟨r.val, hr, fun v hv => ?_⟩
  rcases em (m.ontic.ExistsAt v r.val) with h | h
  · exact h
  · exact (hOut (hLoc r.val r.property.1 ⟨r.property.2, v, hv, h⟩)).elim

theorem grounded {W B : Type} (m : Profile W B) (w : W) (F : Frame B)
    (hLoc : Restricted m w (Located F)) (hCoverage : LocatedActualConcreteGroundedAt m w F) :
    EveryContingentGroundedAt m w := by
  intro x hc hx ht
  obtain ⟨y, hy⟩ := hCoverage x ⟨hc, hx⟩ (hLoc x hc ht)
  exact ⟨y, hy⟩

theorem switchTest : Switch := by
  intro b
  let m := scene b
  have act (x : Bool) : ActualConcrete m false x := ⟨trivial, Or.inl rfl⟩
  have coverage : LocatedActualConcreteGroundedAt m false frame := by
    rintro x _ ⟨_, hx⟩
    exact ⟨false, trivial, Or.inl rfl, rfl, hx, rfl⟩
  have path : UnlocatedRootPath m false frame ⟨true, act true⟩ := by
    have e : (TruthCore.Causality.ConcreteExistentialSupply.graph m false).edge
        ⟨false, act false⟩ ⟨true, act true⟩ := ⟨rfl, rfl, rfl⟩
    refine ⟨⟨false, act false⟩, .link e (.same _), ⟨act false, ?_⟩, ?_⟩
    · exact fun _ hy => Bool.noConfusion hy.2.2.2.1
    · exact fun ⟨_, h⟩ => Bool.noConfusion h
  have loc : b = false → Restricted m false (Located frame) := by
    rintro rfl (_ | _) _ ⟨_, v, _, hn⟩
    · exact (hn (Or.inr rfl)).elim
    · exact ⟨(), rfl⟩
  have root : NecessaryActualRootAt m false → b = false := by
    rintro ⟨(_ | _), hr, hn⟩
    · exact ((hn true trivial).resolve_left (by decide)).symm
    · exact (hr.2 false ⟨trivial, Or.inl rfl, rfl, rfl, rfl⟩).elim
  have bridge := atRoot m false frame _ path
  exact ⟨coverage, path,
    GroundedOccupantRegress.concreteNaturalismFails_of_unlocatedRoot m false frame _ path,
    ⟨fun h => root (bridge h Classical.em), loc⟩,
    ⟨root, fun h => bridge (loc h) Classical.em⟩⟩

end TruthCore.Results.Causality.ContingentLocation
