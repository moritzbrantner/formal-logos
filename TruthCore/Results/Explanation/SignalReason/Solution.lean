module

public import TruthCore.Explanation.SignalReason
public import TruthCore.Results.Causality.GoodFavouring.Solution
public import TruthCore.Results.Explanation.ValueCompanion.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.SignalReason

open TruthCore.Explanation.SignalReason

open TruthCore.Causality.GoodFavouring
open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)
open TruthCore.Explanation.ExistentialInheritance (ActualResources RulesPreserveTruth)
open TruthCore.Explanation.ExplanatoryClosure (FullSupply)
open TruthCore.Explanation.JointExistence
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ValueCompanion
open TruthCore.Explanation.ValueIndependence.Control (account Fact)
open TruthCore.Explanation.ValueSelection.Inputs.Pair (Datum)
open TruthCore.Results.Causality.GoodFavouring (tie)
open TruthCore.Results.Explanation.ExplanatoryClosure (full_joint)
open TruthCore.Results.Explanation.JointExistence (missingInput ofJoint ofContributors)
open TruthCore.Results.Explanation.ValueCompanion (refinedInputs)

private theorem other (coded : Bool) (p : Rank) (d : Datum) :
    favoured coded p d ↔ p (pick coded d) (pick coded (d.1, !d.2)) := by
  constructor
  · intro h
    exact h (!d.2) ⟨history (d.1, !d.2), rfl⟩ (by
      change (!d.2) ≠ d.2
      cases d.2 <;> decide)
  · intro h y _ hy
    change y ≠ d.2 at hy
    have e : y = !d.2 := by cases y <;> cases he : d.2 <;> simp_all
    subst y
    exact h

private theorem present (coded : Bool) (d : Datum) :
    favoured coded inclusion d ↔ atInput coded d (.inl (.ex false)) := by
  rw [other]
  obtain ⟨a,b⟩ := d
  cases coded <;> cases a <;> cases b <;>
    first
    | exact ⟨fun _ => Or.inr rfl, fun _ => ⟨trivial, Bool.noConfusion⟩⟩
    | exact ⟨fun h => Bool.noConfusion h.1, fun h => by cases h <;> contradiction⟩

theorem response : Response := by
  intro coded
  refine ⟨fun d => ((refinedInputs coded).1 d _).mpr rfl, other coded, ?_, ?_, present coded, ?_⟩
  · rintro ⟨a,b⟩ h
    have e : (!b) = b := h (history (a,!b)) rfl
    cases b <;> contradiction
  · intro d p hb
    refine tie (compareAt coded d.1) (fun _ => p) signal (history d)
      (compareAt coded d.1 account.better) (!d.2) (fun _ _ _ => hb _ _)
      ⟨history (d.1,!d.2), rfl⟩ ?_ ?_
    · change (!d.2) ≠ d.2
      cases d.2 <;> decide
    · obtain ⟨a,b⟩ := d
      cases coded <;> cases a <;> cases b <;> exact fun h => Bool.noConfusion h.2
  constructor
  · rintro ⟨r, hr, h⟩
    cases coded
    · rfl
    · exact ((hr.asymm false true)
        ((h (false,false)).mp ((present _ _).mpr (Or.inr rfl)))
        ((h (true,true)).mp ((present _ _).mpr (Or.inr rfl)))).elim
  · rintro rfl
    refine ⟨fun x y => x = false ∧ y = true,
      ⟨fun _ _ h k => Bool.noConfusion (h.2.symm.trans k.1)⟩, ?_⟩
    rintro ⟨a,b⟩
    rw [present]
    change (false = true ∨ b = false) ↔ b = false ∧ (!b) = true
    cases b <;> decide

private theorem priority : inclusion .c .d := ⟨trivial, Bool.noConfusion⟩

private theorem report (coded : Bool) (d : Datum) :
    (proposed coded inclusion).explains d none (some (.inr true)) ↔
      d.2 = false ∧ (coded = true → d.1 = false) := by
  change (inclusion .c .d ∧ d.2 = false ∧ favoured coded inclusion d) ↔ _
  rw [present]
  obtain ⟨a,b⟩ := d
  change (inclusion .c .d ∧ b = false ∧ (false = true ∨ world coded (a,b) = false)) ↔ _
  simp only [priority, true_and]
  cases coded <;> cases a <;> cases b <;> decide

private theorem first (coded : Bool) :
    TruthCore.Explanation.LocalDescent.Earlier (proposed coded inclusion) here true false := by
  obtain ⟨_, _, he, _⟩ := ((refinedInputs coded).2.2.2 (coded,false)).2.2 true
  obtain ⟨y, hy, path, _⟩ := he.mpr rfl () trivial false rfl
  change (Sum.inl (.ex y) : Token) = .inl (.ex true) at hy
  cases hy
  have lift (x z : Token) (h : Relation.TransGen ((refined coded).explains here) x z) :
      Relation.TransGen ((proposed coded inclusion).explains here) (some x) (some z) := by
    induction h with
    | single e => exact .single e
    | tail _ e ih => exact .tail ih e
  exact lift _ _ path

private theorem stops (coded : Bool) :
    SourceStops (proposed coded inclusion) here (profile coded).concrete (inputs coded) := by
  intro x hx
  change Fact.ex x = .ex true ∨ Fact.ex x = .law at hx
  rcases hx with (e | e) <;> cases e
  rintro ⟨y, hp, _⟩
  have last : ∃ s, (proposed coded inclusion).explains here s (some (.inl (.ex true))) := by
    cases hp with
    | single hr | tail _ hr => exact ⟨_, hr⟩
  obtain ⟨s, hs⟩ := last
  rcases s with _ | (s | s) <;>
    simp [proposed, arenaOn, refined, TruthCore.Explanation.ValueIndependence.Control.arena] at hs

private theorem liftMember (coded : Bool) (t : Item) :
    t ∈ (rows coded).members false ↔
      ∃ s ∈ (reports coded true).members (), some s = t := by
  simp only [Groups.members, rows, ← Set.image_union, Set.mem_image]

private theorem supply (coded : Bool) :
    FullSupply (rows coded) (inputs coded) (some (.inl (.ex false))) := by
  have hs : FullSupply (rows coded) (inputs coded) (some (.inr true)) := by
    refine full_joint (h := rows coded) (Stop := inputs coded) true trivial ?_
    rintro t (ht | ⟨hc, rfl⟩)
    · change t = none at ht
      subst t
      exact .intrinsic _ trivial
    · exact .intrinsic _ hc
  refine full_joint (h := rows coded) (Stop := inputs coded) false trivial ?_
  intro t ht
  obtain ⟨s, a | ⟨_, b | b⟩ | ⟨c, b⟩, rfl⟩ := (liftMember coded t).mp ht
  · change s = .inl (.ex true) at a
    subst s
    exact .intrinsic _ (Or.inl rfl)
  · subst s
    exact .intrinsic _ (Or.inr rfl)
  · subst s
    exact hs
  · subst s
    exact .intrinsic _ c

theorem supplyTest : SupplyTest := by
  intro coded A h sig
  obtain ⟨_, _, hc, checks⟩ := refinedInputs coded
  obtain ⟨ha, hr, _, _⟩ := (checks (coded,false)).2.2 true
  have someE : SomeContingentExistenceAt A here := ⟨false, hc⟩
  have anc : ContingentExistenceHasAncestor (profile coded) (truth coded inclusion)
      A.exist A.explains here := by
    rintro x ⟨-, d, -, hn⟩
    cases x
    · exact ⟨true, first coded, Or.inl trivial⟩
    · exact (hn (Or.inl rfl)).elim
  have mapped : EligibleContributor A here (profile coded).concrete h := by
    intro g _ x he
    cases g
    · change (some (.inl (.ex false)) : Item) = some (.inl (.ex x)) at he
      cases he
      exact ⟨true, ⟨.inl (.ex true), rfl, rfl⟩, first coded, Or.inl trivial⟩
    · cases he
  have joint : JointAt A here h (inputs coded) :=
    fun _ => ⟨false, hc, fun y _ => by cases coded <;> exact Or.inr rfl, supply coded⟩
  have det := ofContributors A here (profile coded).concrete h (inputs coded)
    (ofJoint _ _ _ _ joint) mapped (stops coded)
  have miss : ¬ A.holds (false,true) (A.exist false) := by
    cases coded <;> intro e <;> cases e <;> contradiction
  have root := ContributionDescent.actualRoot (profile coded) (truth coded inclusion)
    A.exist A.explains here (fun _ _ => Iff.rfl) det anc someE (by
      rintro x _ ht ⟨_, _, _, _, _, rfl⟩
      exact (miss (ht (false,true) trivial)).elim)
  refine ⟨report coded, ?_, ?_, ⟨rfl, (false,true), trivial, Bool.noConfusion⟩,
    fun _ => priority, ?_, mapped, stops coded, joint, det, root, ?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    cases r <;> cases hr
  · rintro ⟨_ | (r | r), e⟩
    · exact Bool.noConfusion e.1.2
    · cases e
    · cases e
  · rintro (_ | _) _
    · refine ⟨hc.1, ?_⟩
      intro t ht
      obtain ⟨s, hs, rfl⟩ := (liftMember coded t).mp ht
      exact (ha () trivial).2 s hs
    · refine ⟨rfl, ?_⟩
      rintro t (ht | ⟨_, rfl⟩)
      · change t = none at ht
        subst t
        exact priority
      · rfl
  · intro d hall
    exact hr () trivial d trivial fun s hs =>
      hall (some s) ((liftMember coded _).mpr ⟨s, hs, rfl⟩)
  · intro ok
    have e : true = false := ok true trivial (false,true) trivial (by
      rintro t (ht | ⟨_, rfl⟩)
      · change t = none at ht
        subst t
        exact priority
      · rfl)
    contradiction
  · intro G k actual rules j
    obtain ⟨x, ⟨hx, v, _, hn⟩, _, hs⟩ := j someE
    cases x
    · obtain ⟨s, inp, _, bad, _, _⟩ := missingInput _ _ _ _ (profile coded)
        (truth coded inclusion) A.exist A.explains here k (inputs coded) actual rules
        (stops coded) anc (A.exist false) hx hs (false,true) trivial miss
      apply bad
      rcases s with _ | (s | (_ | _))
      · exact priority
      · change base s at inp
        rcases inp with rfl | rfl
        · exact Or.inl rfl
        · exact ValueIndependence.valueIndependenceControls.1
      · rfl
      · cases inp
    · exact hn (Or.inl rfl)

end TruthCore.Results.Explanation.SignalReason
