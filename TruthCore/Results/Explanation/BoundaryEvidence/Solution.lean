module

public import TruthCore.Explanation.BoundaryEvidence
public import TruthCore.Results.Explanation.ContributionDescent.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.BoundaryEvidence

open TruthCore.Explanation.BoundaryEvidence
open TruthCore.Explanation.BoundaryEvidence.Model
open TruthCore.Explanation.ContributionDescent
open TruthCore.Explanation.JointExistence (SourceStops)
open TruthCore.Explanation.PSRStrength
open TruthCore.Logic.JustificationIntrospection (Knows)

theorem determination {W B F I : Type} [Fintype I] (A : Arena W B F) (w : W)
    (c : B → Prop) (stop : F → Prop) (p : Panel I B)
    (hm : Mapped A w c p) (hc : Covered A stop p)
    (hs : SourceStops A w c stop) (he : ExcessAt A w p) :
    DeterminationAt A w c := by
  classical
  intro _
  let G := graph A w c
  let marked (i : I) := Forced G G.Source (p.bearer i)
  let s := Finset.univ.filter (fun i => ¬ marked i)
  have mem (i : I) : i ∈ s ↔ ¬ marked i := by simp [s]
  have budget (i : I) (hi : i ∈ s) :
      p.output i + (∑ j ∈ s, p.send i j) ≤ p.allowance i + ∑ j ∈ s, p.send j i := by
    have noInput : ¬ stop (A.exist (p.bearer i)) := by
      intro h
      apply (mem i).mp hi
      exact (ContributionDescent.forced_iff_path _ _ _).mpr ⟨_, .same _, hs _ h⟩
    have incoming : (∑ j ∈ s, p.send j i) = ∑ j, p.send j i := by
      apply Finset.sum_subset (Finset.subset_univ s)
      intro j _ hj
      by_contra pos
      have prior : marked j := Classical.byContradiction fun hn => hj ((mem j).mpr hn)
      obtain ⟨x, path, source⟩ := (ContributionDescent.forced_iff_path _ _ _).mp prior
      apply (mem i).mp hi
      exact (ContributionDescent.forced_iff_path _ _ _).mpr
        ⟨x, .link (hm j i (Nat.pos_of_ne_zero pos)) path, source⟩
    rw [incoming]
    exact (Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ s)) _).trans
      (hc i noInput)
  have cut := Finset.sum_le_sum budget
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_comm (s := s) (t := s) (f := p.send)] at cut
  have bound : (∑ i ∈ s, p.output i) ≤ ∑ i, p.allowance i :=
    (Nat.le_of_add_le_add_right cut).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ s))
  by_contra none
  apply he.1.not_ge
  rw [← show (∑ i ∈ s, p.output i) = ∑ i, p.output i from by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    by_contra pos
    obtain ⟨ct, earlier⟩ := he.2 i (Nat.pos_of_ne_zero pos)
    exact hi ((mem i).mpr fun h => none ⟨_, ct, earlier, h⟩)]
  exact bound

private theorem pairMapped {W B F : Type} {A : Arena W B F} {w : W}
    {c : B → Prop} {x z : B} {a : ℕ} (h : (graph A w c).edge x z) :
    Mapped A w c (pair x z a) := by
  intro i j pos
  cases i <;> cases j <;> first | exact h | contradiction

private theorem pairCovered {W B F : Type} {A : Arena W B F} {stop : F → Prop}
    {x z : B} {a : ℕ} (h : stop (A.exist x) ∨ 1 ≤ a) : Covered A stop (pair x z a) := by
  intro i hi
  cases i with
  | false => simpa [pair, Fintype.sum_bool] using h.resolve_left hi
  | true => simp [pair]

private theorem pairOutput {W B F : Type} {A : Arena W B F} {w : W}
    {x z : B} (hz : Contingent A w (A.exist z))
    (ht : ∀ y, TruthCore.Explanation.LocalDescent.Earlier A w y z → A.holds w (A.exist y)) :
    ExcessAt A w (pair x z 0) := by
  refine ⟨by simp [pair], ?_⟩
  intro i hi
  cases i with
  | false => contradiction
  | true => exact ⟨hz, ht⟩

theorem assessment : Assessment := by
  constructor
  · intro V W B F I _ E a A w c stop p ref knew
    have known : Knows E (fun v => DeterminationAt (A v) (w v) (c v)) a := by
      intro v hv
      obtain ⟨hm, hc, hs, he⟩ := knew v hv
      exact determination _ _ _ _ _ hm hc hs he
    exact ⟨known, known a (ref a)⟩
  · intro W B F m holds exist explains w A coh someFact ancestry truth
    constructor
    · intro hd
      obtain ⟨z, x, hz, earlier, concrete, _, _, source⟩ :=
        ContributionDescent.sourceOnPath m holds exist explains w coh hd ancestry someFact
      refine ⟨(· = exist x), pair x z 0,
        pairMapped ⟨earlier, Or.inl concrete⟩, pairCovered (Or.inl rfl), ?_,
        pairOutput hz (fun y => truth y z)⟩
      rintro u hu ⟨y, edge, eligible⟩
      change exist u = exist x at hu
      change Relation.TransGen (explains w) (exist y) (exist u) at edge
      rw [hu] at edge
      exact source ⟨y, edge, eligible⟩
    · rintro ⟨stop, p, hm, hc, hs, he⟩
      exact determination _ _ _ _ _ hm hc hs he

theorem tests : Tests := by
  obtain ⟨_, ⟨_, _, ct, _, _, _, _, hd, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, no, _⟩⟩ := ContributionDescent.checks
  have policy (v : Case) : restricted v ↔ v ≠ .addition := by
    cases v with
    | sourced =>
      refine ⟨fun _ => by decide, fun _ => ?_⟩
      intro x hx
      change x = 0 at hx
      subst x
      rintro ⟨y, path, _⟩
      change Relation.TransGen (TruthCore.Explanation.ContributionDescent.Model.links false)
        y 0 at path
      cases path with
      | single h | tail _ h =>
        simp [TruthCore.Explanation.ContributionDescent.Model.links] at h
    | boundary => exact ⟨fun _ => by decide, fun _ _ h => False.elim h⟩
    | addition =>
      exact ⟨fun h _ => h 3 rfl ⟨4, .single ⟨rfl, rfl⟩, Or.inl trivial⟩,
        fun h => (h rfl).elim⟩
  have outcome (v : Case) : verdict v ↔ v = .sourced := by
    cases v with
    | sourced => exact ⟨fun _ => rfl, fun _ => hd⟩
    | boundary | addition => exact ⟨fun h => (no h).elim, fun h => by cases h⟩
  refine ⟨?_, policy, ?_, outcome, ?_⟩
  · intro v
    cases v with
    | sourced =>
      refine ⟨pairMapped ⟨?_, Or.inl trivial⟩, pairCovered (Or.inl rfl)⟩
      exact Relation.TransGen.tail (b := 1) (.single ⟨rfl, Or.inl ⟨by decide, rfl⟩⟩)
        ⟨rfl, Or.inl ⟨by decide, rfl⟩⟩
    | boundary =>
      exact ⟨pairMapped ⟨.single ⟨rfl, rfl⟩, Or.inl trivial⟩, pairCovered (Or.inr le_rfl)⟩
    | addition =>
      exact ⟨pairMapped ⟨.single ⟨rfl, rfl⟩, Or.inl trivial⟩, pairCovered (Or.inl rfl)⟩
  · intro v
    cases v with
    | sourced => exact ⟨fun _ => by decide, fun _ => pairOutput ct (fun _ _ => Or.inl rfl)⟩
    | boundary => exact ⟨fun h _ => by simpa [Fintype.sum_bool, panel, pair] using h.1,
        fun h => (h rfl).elim⟩
    | addition =>
      exact ⟨fun _ => by decide, fun _ => pairOutput
        ⟨rfl, true, trivial, fun h => Bool.noConfusion h⟩ (fun _ _ => rfl)⟩
  · intro meter check
    refine ⟨fun _ => ⟨rfl, rfl, fun _ => rfl, fun _ => Iff.rfl⟩, ?_⟩
    constructor
    · intro h
      constructor
      · by_contra hm
        have impossible := (outcome .boundary).mp (h .boundary
          ⟨rfl, rfl, fun m => (hm m).elim, fun _ =>
            (policy _).trans ((by decide : Case.sourced ≠ .addition ↔ Case.boundary ≠ .addition).trans
              (policy _).symm)⟩)
        cases impossible
      · by_contra hp
        have impossible := (outcome .addition).mp
          (h .addition ⟨rfl, rfl, fun _ => rfl, fun c => (hp c).elim⟩)
        cases impossible
    · rintro ⟨rfl, rfl⟩ v ⟨_, _, amount, rule⟩
      apply (outcome v).mpr
      cases v with
      | sourced => rfl
      | boundary =>
        have bad : (0 : ℕ) = 1 := congrFun (amount rfl) false
        contradiction
      | addition =>
        have h := (rule rfl).mp ((policy .sourced).mpr (by decide))
        exact ((policy .addition).mp h rfl).elim

end TruthCore.Results.Explanation.BoundaryEvidence
