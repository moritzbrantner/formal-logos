module

public import TruthCore.Causality.ExerciseComposition
public import TruthCore.Results.Causality.ExerciseAlternatives.Solution

@[expose] public section
namespace TruthCore.Results.Causality.ExerciseComposition

open TruthCore.Causality.ExerciseComposition
open TruthCore.Causality.AcquiredHistoryTransfer (CreditWarrantsCause)
open TruthCore.Causality.BorrowedRegionEntry (Entry entryOfSupply)
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Causality.ExerciseAlternatives (Marked)
open TruthCore.Causality.ExerciseContribution (Step Credit ThroughAt)
open TruthCore.Causality.JointGroups (Exercise)
open TruthCore.Causality.ProductiveDeletion (SuppliedStep)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)
open TruthCore.Latin.Aquinas.DeEnte (ActualEsseCause)
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)

private theorem trace {B E G S : Type} {m : Exercise B E G S}
    {I : E → Prop} {x v : E} (coh : m.coherent) (s : Supply m.exercisedGroups I x)
    (out : Relation.TransGen (Step m) x v) :
    ∃ e, Entry m.exercisedGroups I {u | m.bearer u = m.bearer x} e ∧
      Marked m.exercisedGroups I e x ∧ m.occurs m.actual e ∧ Relation.TransGen (Step m) e v := by
  obtain ⟨e, he, path⟩ := entryOfSupply m.exercisedGroups I
    {u | m.bearer u = m.bearer x} (t := x) rfl s
  have liftStep (u w) (h : SuppliedStep m.exercisedGroups I u w) : Step m u w := by
    obtain ⟨g, hg, rfl, hu, _⟩ := h
    obtain ⟨_, members, effect⟩ := coh.2 g hg.2
    exact ⟨members u (.inl hu), effect, g, hg, rfl, hu⟩
  have reaches := Relation.TransGen.trans_right (Relation.ReflTransGen.mono liftStep e x path) out
  obtain ⟨_, first, _⟩ := Relation.TransGen.head'_iff.mp reaches
  exact ⟨e, he, (ExerciseAlternatives.boundary E G _ _ e x).1.mpr path, first.1, reaches⟩

theorem compose {B P R E G S : Type} (p : Profile B P R) (m : Exercise B E G S)
    (tag : E → R) (I : E → Prop)
    (outputs : SuppliedExercises p m tag I) (receipt : UniformReceipt p m tag)
    (entries : EntriesAtEsse p m tag I) (credit : CreditWarrantsCause m tag p.CausesIn) :
    ActualEsseCauseComposes p := by
  intro a b c ha hab bc
  by_cases same : a = b
  · exact same.symm ▸ bc.2.2.2
  have ab : ActualEsseCause p a b := ⟨same, ha, bc.2.1, hab⟩
  obtain ⟨x, v, rfl, hv, tv, s, out⟩ := outputs.2 b c bc
  obtain ⟨e, he, _, occurs, path⟩ := trace outputs.1 s out
  obtain ⟨u, hu, toEntry⟩ := receipt a _ ab e occurs he.1 (entries a _ c ab bc e v he hv tv path)
  exact credit a c _ ⟨u, v, hu, hv, tv, toEntry.trans path⟩

theorem missed {B P R E G S : Type} (p : Profile B P R) (m : Exercise B E G S)
    (tag : E → R) (I : E → Prop)
    (outputs : SuppliedExercises p m tag I) (receipt : UniformReceipt p m tag)
    (credit : CreditWarrantsCause m tag p.CausesIn) :
    MissedCredit p m tag I := by
  intro a b c ab bc miss
  obtain ⟨x, v, rfl, hv, tv, s, out⟩ := outputs.2 b c bc
  obtain ⟨e, he, mark, occurs, path⟩ := trace outputs.1 s out
  have absent (u) (hu : m.bearer u = a) (pue : Relation.TransGen (Step m) u e) : False :=
    miss (credit a c _ ⟨u, v, hu, hv, tv, pue.trans path⟩)
  have different (te : tag e = p.esse) : False := by
    obtain ⟨u, hu, route⟩ := receipt a _ ab e occurs he.1 te
    exact absent u hu route
  refine ⟨e, x, v, rfl, hv, tv, s, out, he, different, mark, path, absent, ?_⟩
  cases he.2 with
  | intrinsic _ hi => exact .inl hi
  | joint g hg _ =>
    refine .inr ⟨g, hg.1, rfl, ?_⟩
    intro d hd
    have step : Step m d (m.groups.effect g) :=
      ⟨(outputs.1.2 g hg.1.2).2.1 d (.inl hd), occurs, g, hg.1, rfl, hd⟩
    exact ⟨fun ha => absent d ha (.single step), hg.2 d hd, step,
      credit _ c _ ⟨d, v, rfl, hv, tv, path.head step⟩⟩

open TruthCore.Causality.ExerciseComposition.Test
open TruthCore.Causality.ExerciseContribution.Press (Role Respect)

private instance : Fintype Event :=
  ⟨{.source, .drive, .being, .power, .stroke, .result}, by intro x; cases x <;> decide⟩
private instance : Fintype Role :=
  ⟨{.giver, .agent, .patient}, by intro x; cases x <;> decide⟩
private instance : Fintype Row :=
  ⟨{.viaBeing, .localPower, .separateGift, .joint, .split}, by intro x; cases x <;> decide⟩

private theorem direct (r : Row) (u v : Event) : Step (trial r) u v ↔ input r v u := by
  constructor
  · rintro ⟨_, _, g, _, rfl, hu⟩
    exact hu
  · intro hu
    have act : active r v := by
      cases v <;> simp_all [input, active]
      grind
    exact ⟨trivial, trivial, v, ⟨act, act⟩, rfl, hu⟩

private def pairs (r : Row) (u v : Event) : Prop :=
  input r v u ∨ (u = .power ∧ v = .result) ∨
    (r = .viaBeing ∧ u = .source ∧ v = .power) ∨
    ((v = .stroke ∨ v = .result) ∧
     ((r = .viaBeing ∧ (u = .source ∨ u = .being)) ∨ (r = .separateGift ∧ u = .drive)))

private theorem table (r : Row) (u v : Event) :
    Relation.TransGen (Step (trial r)) u v ↔ pairs r u v := by
  constructor
  · intro path
    induction path with
    | single step => exact .inl ((direct ..).mp step)
    | @tail x y _ step ih =>
      have h := (direct ..).mp step
      cases y <;> simp [input] at h
      all_goals simp_all [pairs, input]
      all_goals grind [input]
  · have power : Step (trial r) .power .stroke := (direct ..).mpr rfl
    have stroke : Step (trial r) .stroke .result := (direct ..).mpr (.inl rfl)
    have held : Step (trial r) .source .being := (direct ..).mpr rfl
    have route (h : r = .viaBeing) : Step (trial r) .being .power :=
      (direct ..).mpr (.inl ⟨h, rfl⟩)
    rintro (h | ⟨rfl, rfl⟩ | ⟨hr, rfl, rfl⟩ | ⟨hv, hu⟩)
    · exact .single ((direct ..).mpr h)
    · exact .tail (.single power) stroke
    · exact .tail (.single held) (route hr)
    · have toPower : Relation.TransGen (Step (trial r)) u .power := by
        rcases hu with ⟨hr, rfl | rfl⟩ | ⟨hr, rfl⟩
        · exact .tail (.single held) (route hr)
        · exact .single (route hr)
        · exact .single ((direct ..).mpr (.inr ⟨hr, rfl⟩))
      rcases hv with rfl | rfl
      · exact toPower.tail power
      · exact (toPower.tail power).tail stroke

private instance (r : Row) (v u : Event) : Decidable (input r v u) := by
  cases v <;> unfold input <;> infer_instance
private instance (r : Row) (u v : Event) : Decidable (pairs r u v) := by
  unfold pairs
  infer_instance
private instance (r : Row) (u v : Event) : Decidable (Relation.TransGen (Step (trial r)) u v) :=
  decidable_of_iff _ (table r u v).symm

private def edge (r : Row) (a b : Role) : Prop :=
  (a = .giver ∧ b = .agent) ∨ (a = .agent ∧ b = .patient) ∨
    (a = .giver ∧ b = .patient ∧ (r = .viaBeing ∨ r = .separateGift ∨ r = .joint))

private theorem edges : ∀ (r : Row) (a b : Role),
    (profile r).CausesIn a b (profile r).esse ↔ edge r a b := by
  change ∀ r a b, (∃ u v, owner u = a ∧ owner v = b ∧ respect r v = .esse ∧
    Relation.TransGen (Step (trial r)) u v) ↔ _
  unfold edge
  decide +kernel

private theorem allSupply (r : Row) (e : Event) :
    Supply (trial r).exercisedGroups (seed r) e := by
  have source : Supply (trial r).exercisedGroups (seed r) .source := .intrinsic _ id
  have being : Supply (trial r).exercisedGroups (seed r) .being :=
    Supply.joint (h := (trial r).exercisedGroups) (intrinsic := seed r) .being
      ⟨trivial, trivial⟩ (by intro u hu; obtain rfl : u = .source := hu; exact source)
  have drive : Supply (trial r).exercisedGroups (seed r) .drive := .intrinsic _ id
  have power : Supply (trial r).exercisedGroups (seed r) .power := by
    by_cases h : active r .power
    · refine Supply.joint (h := (trial r).exercisedGroups) (intrinsic := seed r) .power ⟨h, h⟩ ?_
      intro u hu
      rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact being
      · exact drive
    · exact .intrinsic _ h
  have stroke : Supply (trial r).exercisedGroups (seed r) .stroke :=
    Supply.joint (h := (trial r).exercisedGroups) (intrinsic := seed r) .stroke
      ⟨trivial, trivial⟩ (by intro u hu; obtain rfl : u = .power := hu; exact power)
  cases e
  · exact source
  · exact drive
  · exact being
  · exact power
  · exact stroke
  · refine Supply.joint (h := (trial r).exercisedGroups) (intrinsic := seed r) .result ⟨trivial, trivial⟩ ?_
    intro u hu
    rcases hu with rfl | ⟨_, rfl⟩
    · exact stroke
    · exact drive

private theorem receiptTest (r : Row)
    (ab : ActualEsseCause (profile r) .giver .agent) :
    UniformReceipt (profile r) (trial r) (respect r) ↔ r ≠ .split := by
  constructor
  · intro test eq
    subst r
    obtain ⟨_, _, path⟩ := test _ _ ab .power trivial rfl rfl
    have := (table ..).mp path
    simp [pairs, input] at this
  · intro nonSplit a b link e _ hb he
    obtain ⟨u, v, hu, hv, tv, path⟩ := link.2.2.2
    have unique : ∀ (i : Row), i ≠ .split → ∀ x y, owner x = owner y →
        respect i x = .esse → respect i y = .esse → x = y := by decide +kernel
    have same := unique r nonSplit v e (hv.trans hb.symm) tv he
    exact ⟨u, hu, same ▸ path⟩

private theorem inputTest (r : Row)
    (ab : ActualEsseCause (profile r) .giver .agent)
    (bc : ActualEsseCause (profile r) .agent .patient) :
    EntriesAtEsse (profile r) (trial r) (respect r) (seed r) ↔ r = .viaBeing ∨ r = .split := by
  constructor
  · intro test
    by_cases via : r = .viaBeing
    · exact .inl via
    have free : Entry (trial r).exercisedGroups (seed r)
        {u | (trial r).bearer u = .agent} .power := by
      refine ⟨rfl, ?_⟩
      by_cases gift : r = .separateGift
      · let cut := TruthCore.Causality.ProductiveDeletion.withoutInputs (trial r).exercisedGroups
          {u | (trial r).bearer u = .agent}
        have act : active r .power := .inr gift
        have drive (u) (h : input r .power u) : u = .drive := by
          rcases h with ⟨h, _⟩ | ⟨_, h⟩
          · contradiction
          · exact h
        refine Supply.joint (h := cut) .power ⟨⟨act, act⟩, ?_⟩ ?_
        · intro u hu
          rw [drive u hu]
          exact fun h => Role.noConfusion h
        · intro u hu
          rw [drive u hu]
          exact .intrinsic _ id
      · exact .intrinsic _ (fun h => h.elim via gift)
    have tag := test _ _ _ ab bc .power .result free rfl rfl
      ((table ..).mpr (.inr (.inl ⟨rfl, rfl⟩)))
    change respect r .power = .esse at tag
    simp [respect] at tag
    exact .inr tag
  · intro ok a b c first last e v ent _ _ _
    have ab' := (edges ..).mp first.2.2.2
    have bc' := (edges ..).mp last.2.2.2
    have hb : b = .agent := by unfold edge at *; grind
    subst b
    have own : owner e = .agent := ent.1
    change respect r e = .esse
    cases e <;> simp [owner] at own
    · rfl
    · rcases ok with rfl | rfl
      · cases ent.2 with
        | intrinsic _ h => exact (h (.inl rfl)).elim
        | joint g hg _ => exact (hg.2 .being (.inl ⟨rfl, rfl⟩) rfl).elim
      · rfl
    · cases ent.2 with
      | intrinsic _ h => exact (h trivial).elim
      | joint g hg _ => exact (hg.2 .power rfl rfl).elim

private theorem throughTest : ∀ r,
    ThroughAt (trial r) .stroke .result .giver .agent .patient ↔
      r = .viaBeing ∨ r = .separateGift := by
  change ∀ r, (Role.agent = .agent ∧ Role.patient = .patient ∧
    (∃ u, owner u = .giver ∧ Relation.TransGen (Step (trial r)) u .stroke) ∧
    Step (trial r) .stroke .result) ↔ _
  simp only [direct, input, true_and, true_or, and_true]
  decide +kernel

theorem tests : Tests := by
  intro r
  have act (a : Role) : (profile r).InAct a (profile r).esse := by
    cases a
    · exact ⟨.source, trivial, rfl, rfl⟩
    · exact ⟨.being, trivial, rfl, rfl⟩
    · exact ⟨.result, trivial, rfl, rfl⟩
  have ab : ActualEsseCause (profile r) .giver .agent :=
    ⟨by decide, act _, act _, (edges ..).mpr (.inl ⟨rfl, rfl⟩)⟩
  have bc : ActualEsseCause (profile r) .agent .patient :=
    ⟨by decide, act _, act _, (edges ..).mpr (.inr (.inl ⟨rfl, rfl⟩))⟩
  refine ⟨ab, bc, (direct ..).mpr rfl, (direct ..).mpr rfl, (direct ..).mpr (.inl rfl),
    ⟨.stroke, ⟨trivial, fun _ => trivial, ⟨.power, rfl⟩, fun _ _ => trivial⟩, rfl⟩,
    ⟨⟨trivial, fun _ h => ⟨h, fun _ _ => trivial, trivial⟩⟩, ?_⟩, fun _ _ _ h => h,
    receiptTest r ab, inputTest r ab bc, throughTest r, ?_, ?_⟩
  · intro b c h
    obtain ⟨x, v, hx, hv, ht, path⟩ := h.2.2.2
    exact ⟨x, v, hx, hv, ht, allSupply r x, path⟩
  · simp [edges, edge]
  · constructor
    · exact fun compose => compose _ _ _ ab.2.1 ab.2.2.2 bc
    · intro final a b c _ h l
      have hab := (edges ..).mp h
      have hbc := (edges ..).mp l.2.2.2
      have eqs : a = .giver ∧ c = .patient := by unfold edge at *; grind
      rw [eqs.1, eqs.2]
      exact final

theorem fromOtherEntries {B P R E G S : Type} (p : Profile B P R) (m : Exercise B E G S)
    (tag : E → R) (I : E → Prop)
    (hEM : TruthCore.Logic.ExcludedMiddle) (cost : MissedCredit p m tag I)
    (other : OtherEntriesReached p m tag I) : ActualEsseCauseComposes p := by
  intro a b c ha hab bc
  rcases hEM (p.CausesIn a c p.esse) with yes | no
  · exact yes
  have ab : ActualEsseCause p a b :=
    ⟨fun eq => no (eq.symm ▸ bc.2.2.2), ha, bc.2.1, hab⟩
  obtain ⟨e, _, v, _, hv, tv, _, _, entry, outside, _, path, missing, _⟩ :=
    cost a b c ab bc no
  obtain ⟨u, hu, route⟩ := other a b c ab bc e v entry hv tv path outside
  exact (missing u hu route).elim

theorem restrictEntries {B P R E G S : Type} (p : Profile B P R) (m : Exercise B E G S)
    (tag : E → R) (I : E → Prop)
    (entries : EntriesAtEsse p m tag I) : OtherEntriesReached p m tag I := by
  intro a b c ab bc e v entry hv tv path outside
  exact (outside (entries a b c ab bc e v entry hv tv path)).elim

theorem entryComparison : EntryComparison := by
  obtain ⟨_, _, _, _, _, _, _, _, _, entry, _, cause, comp⟩ := tests .separateGift
  obtain ⟨ab, bc, _, _, _, _, _, _, _, _, _, joint, compJoint⟩ := tests .joint
  refine ⟨⟨?_, fun h => ?_, comp.mpr (cause.mpr (.inr (.inl rfl)))⟩,
    ⟨?_, compJoint.mpr (joint.mpr (.inr (.inr rfl)))⟩⟩
  · intro a b c first last e v member _ _ _ outside
    have hab := (edges ..).mp first.2.2.2
    have hbc := (edges ..).mp last.2.2.2
    have only : a = .giver ∧ b = .agent := by unfold edge at *; grind
    have ownerE : owner e = .agent := Eq.trans member.1 only.2
    refine ⟨.drive, only.1.symm, (table ..).mpr ?_⟩
    change respect .separateGift e ≠ .esse at outside
    cases e <;> simp_all [owner, respect, pairs, input]
  · have := entry.mp h
    contradiction
  · intro other
    have power : Entry (trial .joint).exercisedGroups (seed .joint)
        {u | (trial .joint).bearer u = .agent} .power :=
      ⟨rfl, .intrinsic _ (by simp [seed, active])⟩
    obtain ⟨u, _, path⟩ := other _ _ _ ab bc .power .result power rfl rfl
      ((table ..).mpr (.inr (.inl ⟨rfl, rfl⟩))) (by decide)
    have := (table ..).mp path
    simp [pairs, input] at this

end TruthCore.Results.Causality.ExerciseComposition
