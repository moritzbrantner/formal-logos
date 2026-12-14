module

public import TruthCore.Modal.PopulationRequirements
public import TruthCore.Results.Case.Catholicism.StageOne.FinitePopulationCover.Proof

@[expose] public section
namespace TruthCore.Results.Modal.PopulationRequirements
open TruthCore.Modal (Frame)
open TruthCore.Modal.PopulationRequirements
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual
open TruthCore.Isabelle.AFP.NotesOnGoedel.GoedelVariantHOML1 (ExistsAt)
open TruthCore.Latin.Aquinas.DeEnte.ClosedSupplierCone (greatestFixedSubstate)

theorem follow {I : Type} {r : Rules I} {S : Set I} (h : Viable r S)
    {x y : I} (hx : x ∈ S) (path : Forces r x y) : y ∈ S := by
  induction path with
  | refl => exact hx
  | tail _ step ih =>
    obtain ⟨z, hz, eq⟩ := h _ ih _ step
    exact (Set.mem_singleton_iff.mp eq) ▸ hz

theorem survive {I W : Type} (r : Rules I) (F : Frame W) (p : ExistsAt W I) (w : W)
    (hs : Sound r F p w) (hd : DirectedRequirements r) : Survival r F p w := by
  obtain ⟨D, base, closed⟩ := hd
  intro u v hu hv
  let S := (pop p u ∩ pop p v) ∩ ⋃₀ D
  have hits (A : Set I) (ha : A ∈ D) (left : (pop p u ∩ A).Nonempty)
      (right : (pop p v ∩ A).Nonempty) : (S ∩ A).Nonempty := by
    obtain ⟨x, hx, hxa⟩ := left
    obtain ⟨y, hy, hya⟩ := right
    obtain ⟨z, hz, lx, ly⟩ := (closed A ha).1 x hxa y hya
    exact ⟨z, ⟨⟨follow (hs u hu).1 hx lx, follow (hs v hv).1 hy ly⟩,
      Set.mem_sUnion.mpr ⟨A, ha, hz⟩⟩, hz⟩
  have viable : Viable r S := by
    intro x hx A ha
    obtain ⟨B, hb, xb⟩ := Set.mem_sUnion.mp hx.2
    exact hits A ((closed B hb).2 x xb ha)
      ((hs u hu).1 x hx.1.1 A ha) ((hs v hv).1 x hx.1.2 A ha)
  intro A ha
  exact ⟨S, fun _ hx => hx.1, viable,
    hits A (base ha) ((hs u hu).2 A ha) ((hs v hv).2 A ha)⟩

/-- Prune against all triggered demands. This is monotone because enlarging
the population preserves each witness. No finite iteration bound is assumed. -/
theorem greatest {I : Type} (r : Rules I) (U : Set I) :
    ∃ V ⊆ U, Viable r V ∧ ∀ S ⊆ U, Viable r S → S ⊆ V := by
  let trim (S : Set I) := {x | x ∈ S ∧ ∀ A ∈ r.triggered x, (S ∩ A).Nonempty}
  have mono : Monotone trim := by
    intro S T sub x hx
    refine ⟨sub hx.1, fun A ha => ?_⟩
    obtain ⟨y, hy, ay⟩ := hx.2 A ha
    exact ⟨y, sub hy, ay⟩
  obtain ⟨V, sub, fixed, all⟩ := greatestFixedSubstate (rule := trim) (U := U)
    (fun _ hx => hx.1) (fun _ _ h _ => mono h)
  exact ⟨V, sub, fun x hx => ((fixed x).mpr hx).2,
    fun S hS viable => all S hS (fun x hx => ⟨hx, viable x hx⟩)⟩

theorem amalgamate {I W : Type} (r : Rules I) (F : Frame W) (p : ExistsAt W I) (w : W)
    (ht : Thinning r F p w) (hr : Survival r F p w) : AbsenceAmalgamation F p w := by
  intro u v hu hv
  obtain ⟨V, sub, viable, all⟩ := greatest r (pop p u ∩ pop p v)
  have ok : Admissible r V := by
    refine ⟨viable, fun A ha => ?_⟩
    obtain ⟨S, hs, good, x, hx, ax⟩ := hr u v hu hv A ha
    exact ⟨x, all S hs good hx, ax⟩
  obtain ⟨z, hz, small⟩ := ht u hu V (fun _ hx => (sub hx).1) ok
  exact ⟨z, hz, fun _ hx => sub (small hx)⟩

theorem audit : Audit := by
  refine ⟨?_, ?_, ?_⟩
  · intro I W r F p w hs ha u v hu hv A hA
    obtain ⟨z, hz, inside⟩ := ha u v hu hv
    exact ⟨pop p z, fun x => inside x, (hs z hz).1, (hs z hz).2 A hA⟩
  · intro I W r F p w hs hd hsucc A ha fin
    obtain ⟨v, hv⟩ := hsucc
    obtain ⟨x, _, ax⟩ := (hs v hv).2 A ha
    obtain ⟨D, base, closed⟩ := hd
    let : Nonempty A := ⟨⟨x, ax⟩⟩
    let : Fintype A := fin.fintype
    let : IsTrans I (Forces r) := ⟨fun _ _ _ a b => Relation.ReflTransGen.trans a b⟩
    obtain ⟨z, upper⟩ := (closed A (base ha)).1.directed_val.finset_le Finset.univ
    refine ⟨z.val, z.property, fun u hu => ?_⟩
    obtain ⟨y, hy, ay⟩ := (hs u hu).2 A ha
    exact follow (hs u hu).1 hy (upper ⟨y, ay⟩ (Finset.mem_univ _))
  · intro I W L F p w hsucc hp hs ht
    obtain ⟨v, hv⟩ := hsucc
    by_contra no
    have empty : HornClosed L ∅ := by
      intro A x law sub
      have seed : L ∅ x := Set.Subset.antisymm sub (Set.empty_subset _) ▸ law
      exact (no ⟨x, seed, fun u hu => hs u hu ∅ x seed (Set.empty_subset _)⟩).elim
    obtain ⟨z, hz, small⟩ := ht v hv ∅ (Set.empty_subset _) empty
    obtain ⟨x, hx⟩ := hp z hz
    exact small hx

open TruthCore.Models.PopulationClosureSeparation
open TruthCore.Modal.PopulationRequirements.Control

private theorem single {I : Type} (r : Rules I) (x : I) : DirectedOn (Forces r) {x} := by
  intro y hy z hz
  obtain rfl := Set.mem_singleton_iff.mp hy
  obtain rfl := Set.mem_singleton_iff.mp hz
  exact ⟨_, rfl, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

private theorem nextIndex {x y : Nat} (h : x ≤ y) : Forces tailRules x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | step _ ih => exact Relation.ReflTransGen.tail ih rfl

theorem tests : Control.Tests := by
  have opt : Sound optional frame present .abc := by
    intro v _
    constructor
    · rintro x hx A ⟨rfl, rfl⟩
      cases v with
      | abc => exact ⟨.a, trivial, Or.inl rfl⟩
      | bcd => exact ⟨.d, trivial, Or.inr rfl⟩
      | b => contradiction
    · intro A h
      rw [Set.mem_singleton_iff.mp h]
      exact ⟨.b, trivial, rfl⟩
  have thin : Thinning optional frame present .abc := by
    intro v _ S _ ok
    obtain ⟨x, hx, eq⟩ := ok.2 {.b} rfl
    have hb : Individual.b ∈ S := (Set.mem_singleton_iff.mp eq) ▸ hx
    refine ⟨.b, trivial, fun y hy => ?_⟩
    cases y <;> first | exact hb | contradiction
  have dir : DirectedRequirements optional := by
    refine ⟨optional.required, Set.Subset.rfl, fun A ha => ?_⟩
    rw [Set.mem_singleton_iff.mp ha]
    refine ⟨single _ _, fun x hx B hB => ?_⟩
    exact (show Individual.b ≠ .c from by decide)
      ((Set.mem_singleton_iff.mp hx).symm.trans hB.1) |>.elim
  have req : Sound compulsory restricted present .abc := by
    intro v hv
    refine ⟨(opt v trivial).1, fun A ha => ?_⟩
    rcases (show A = {Individual.b} ∨ A = {Individual.c} from ha) with rfl | rfl
    · exact ⟨.b, trivial, rfl⟩
    · refine ⟨.c, ?_, rfl⟩
      cases v with
      | abc | bcd => trivial
      | b => exact (hv rfl).elim
  have thinReq : Thinning compulsory restricted present .abc := by
    intro v _ S _ ok
    obtain ⟨yb, hb, eb⟩ := ok.2 {.b} (Or.inl rfl)
    obtain ⟨yc, hc, ec⟩ := ok.2 {.c} (Or.inr rfl)
    have bs : Individual.b ∈ S := (Set.mem_singleton_iff.mp eb) ▸ hb
    have cs : Individual.c ∈ S := (Set.mem_singleton_iff.mp ec) ▸ hc
    obtain ⟨x, hx, alt⟩ := ok.1 .c cs {.a, .d} ⟨rfl, rfl⟩
    rcases (show x = .a ∨ x = .d from alt) with rfl | rfl
    · refine ⟨.abc, (fun e => nomatch e), fun y hy => ?_⟩
      cases y <;> first | assumption | contradiction
    · refine ⟨.bcd, (fun e => nomatch e), fun y hy => ?_⟩
      cases y <;> first | assumption | contradiction
  have lost : ¬ Survival compulsory restricted present .abc := by
    intro h
    obtain ⟨S, sub, good, yc, hc, ec⟩ :=
      h .abc .bcd (fun e => nomatch e) (fun e => nomatch e) {.c} (Or.inr rfl)
    have cs : Individual.c ∈ S := (Set.mem_singleton_iff.mp ec) ▸ hc
    obtain ⟨x, hx, alt⟩ := good .c cs {.a, .d} ⟨rfl, rfl⟩
    rcases (show x = .a ∨ x = .d from alt) with rfl | rfl
    · exact (sub hx).2
    · exact (sub hx).1
  have fail : ¬ AbsenceAmalgamation restricted present .abc :=
    fun h => lost (audit.1 _ _ _ _ _ _ req h)
  have cut : Sound optional restricted present .abc := fun v _ => opt v trivial
  have retained := survive _ _ _ _ cut dir
  refine ⟨⟨opt, thin, dir, amalgamation, noExactMeet⟩, ⟨req, thinReq, lost, fail⟩,
    ⟨cut, retained, fun h => fail (amalgamate _ _ _ _ h retained)⟩,
    ?_, ?_, ?_, tail_control.1, tail_control.2.2.2.1⟩
  · intro v _
    constructor
    · intro n hn A ha
      rw [Set.mem_singleton_iff.mp ha]
      exact ⟨n+1, Nat.le_succ_of_le hn, rfl⟩
    · intro A ha
      rw [Set.mem_singleton_iff.mp ha]
      exact ⟨v, Nat.le_refl _, trivial⟩
  · intro v _ S _ ok
    obtain ⟨n, hn, _⟩ := ok.2 Set.univ rfl
    exact ⟨n, trivial, fun _ h => follow ok.1 hn (nextIndex h)⟩
  · let D : Set (Set Nat) := {A | A = Set.univ ∨ ∃ n, A = {n}}
    refine ⟨D, fun _ h => Or.inl h, fun A ha => ⟨?_, ?_⟩⟩
    · rcases ha with rfl | ⟨n, rfl⟩
      · exact fun x _ y _ => ⟨max x y, trivial,
          nextIndex (Nat.le_max_left _ _), nextIndex (Nat.le_max_right _ _)⟩
      · exact single _ _
    · exact fun x _ _ h => Or.inr ⟨x+1, h⟩

end TruthCore.Results.Modal.PopulationRequirements
