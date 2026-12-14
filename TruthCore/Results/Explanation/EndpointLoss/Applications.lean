module

public import TruthCore.Results.Explanation.EndpointLoss.Solution
public import TruthCore.Results.Logic.InvestigatorAssent.Solution

/-!
# The reason to accept a local path and the limit at a necessary source

Analyst applications for #143. Attribution deferred. The error allowance
is an input about the reliability of this whole test.
-/

@[expose] public section

namespace TruthCore.Results.Explanation.EndpointLoss
open MeasureTheory Set
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.AncestryEvidence (Covered)
open TruthCore.Explanation.ContributionDescent (DeterminationAt graph)
open TruthCore.Explanation.EndpointLoss
open TruthCore.Explanation.EndpointLoss.Example
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)
open TruthCore.Explanation.LocalDescent (Earlier)
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Explanation.PSRStrength
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Logic.EpistemicAuthority
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.InvestigatorAssent
open TruthCore.Results.Logic.InvestigatorAssent (wins reason)

variable {W B F : Type}

/-- At one comparison only the designated input may be lost outside the
outputs covered by the test. An order on candidate inputs suffices.
This step requires no proposed reason links. To infer an actual path
one must still check fit. -/
theorem isolated (A : Arena W B F) (w v : W) (test : W → F → Prop)
    (candidate : F → F → Prop) (y x : B) (hv : Access A w v)
    (isolatedInput : ∀ t, A.holds w t → ¬ A.holds v t → t = A.exist y ∨ test v t)
    (order : Acc candidate (A.exist x))
    (present : A.holds w (A.exist x)) (gone : ¬ A.holds v (A.exist x)) :
    Supply (losses A w test candidate) (· = A.exist y) (A.exist x) := by
  let D := Supply (losses A w test candidate) (· = A.exist y)
  let missed := fun t => A.holds w t ∧ ¬ A.holds v t ∧ ¬ D t
  apply Classical.byContradiction
  intro hn
  refine TruthCore.Logic.RootDescent.acc_not_of_notNot_inherited
    (P := missed) ?_ order ⟨present, gone, hn⟩
  rintro t ⟨hw,hl,absent⟩ none
  apply absent
  rcases isolatedInput t hw hl with he | ht
  · exact .intrinsic t he
  · refine .joint (v,t) ⟨hv, ht, hw, hl⟩ ?_
    rintro p ⟨hp,act,lost⟩
    exact Classical.byContradiction fun h => none ⟨p,hp,act,lost,h⟩

/-- Among interpretations of the same evidence, allow errors of measurement,
identification and explanatory fit together. On the good set each profile
must give the loss derivation on its own interpretation of the records. -/
theorem localAssent {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (A : Ω → Arena W B F) (w : Ω → W) (test : Ω → W → F → Prop)
    (candidate : Ω → F → F → Prop) (y x : B)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℝ)
    (f : Frame) (a : f.Agent) (r : f.Consideration) (aims : f.Preference → Prop)
    (code : Set Ω → f.Content) (actual : Ω)
    (standard : Standard μ k f a r aims code actual)
    (ordinary : OrdinaryDefinition f) (goal : GoalRelativeForce f aims)
    (valid : Set Ω) (upper : k ≤ 1/2) (reliable : 1 - μ.real valid < k)
    (readout : ∀ i ∈ valid, let h := losses (A i) (w i) (test i) (candidate i)
      (A i).exist y ≠ (A i).exist x ∧ Fits h ((A i).explains (w i)) ∧
        Supply h (· = (A i).exist y) ((A i).exist x)) :
    let E := {i | Earlier (A i) (w i) y x ∧ Contingent (A i) (w i) ((A i).exist y)}
    Wins (μ.real E) k ∧ ForBelief f a r code E ∧
      (f.Holds (code E) ↔ actual ∈ E) := by
  intro E
  have sub : valid ⊆ E := by
    intro i hi
    obtain ⟨ne, fit, hs⟩ := readout i hi
    obtain ⟨path, hc, _⟩ := endpoint _ _ _ (A i) (w i) (test i) (candidate i)
      (fun _ => False) y x ne fit hs
    exact ⟨path, hc⟩
  have win := wins upper (lt_of_le_of_lt (sub_le_sub_left (measureReal_mono (μ := μ) sub) 1)
    reliable)
  exact ⟨win, reason standard ordinary goal E win, (standard.2 E).1⟩

/-- A causal interpretation of the comparison can be disputed even if all
the readings are granted. Exempt the realization from stability and the
value explanation passes both tests. Exempt both outputs and so does
the assignment with a brute target. -/
theorem unprotected (k : Bool) :
    Fits (losses (table selection) here (fun v t => trial k v t ∧ t = target) candidates)
      ((table selection).explains here) ∧
    Fits (losses (table brute) here (fun _ _ => False) candidates)
      ((table brute).explains here) := by
  constructor
  · rintro ⟨v,t⟩ ⟨_, h, _, _⟩
    change trial k v t ∧ t = target at h
    rcases h with ⟨⟨rfl,_⟩, rfl⟩
    exact ⟨middle, ⟨.inr ⟨rfl, .inl rfl⟩, rfl, fun h => Bool.noConfusion h⟩,
      rfl, .inr ⟨rfl, .inl rfl⟩⟩
  · exact fun _ h => False.elim h.2.1

/-- If the primitive target is instead the input, the same joint absence
permits a successful test in the other direction. The choice of tested
outputs and candidate list changes explicitly. -/
theorem reversed :
    let test := fun v t => v = (false,true) ∧ (t = donor ∨ t = middle)
    let possible := fun p t => (t = donor ∨ t = middle) ∧ (p = target ∨ p = condition)
    let h := losses (table brute) here test possible
    Fits h ((table brute).explains here) ∧ Supply h (· = target) donor ∧
    Earlier (table brute) here false true ∧
    ¬ Covered (table brute) here profile.concrete {false} := by
  intro test possible h
  have fit : Fits h ((table brute).explains here) := by
    rintro ⟨v,t⟩ ⟨_, ht, _, _⟩
    change test v t at ht
    rcases ht with ⟨rfl, ho⟩
    exact ⟨target, ⟨⟨ho, .inl rfl⟩, rfl, fun h => Bool.noConfusion h⟩, rfl, rfl, ho⟩
  have trace : Supply h (· = target) donor := by
    refine .joint ((false,true), donor)
      ⟨trivial, ⟨rfl, .inl rfl⟩, rfl, fun h => Bool.noConfusion h⟩ ?_
    rintro p ⟨⟨_, hp | rfl⟩, _, lost⟩
    · exact .intrinsic p hp
    · exact (lost rfl).elim
  refine ⟨fit, trace, (endpoint _ _ _ (table brute) here test possible profile.concrete
    false true (fun h => by cases h) fit trace).1, ?_⟩
  intro cov
  obtain ⟨_, hp, _⟩ := cov false rfl
  obtain ⟨_, _, ⟨_,_,he | he⟩⟩ := Relation.TransGen.tail'_iff.mp hp
  all_goals cases he

/-- Even when the source inference b647e4b1 succeeds, no successful
loss test can trace the necessary source's existence to the selected
contingent existence fact. Other paths to that fact may be detectable. -/
theorem sourceLimit (m : Profile W B) (holds : W → F → Prop) (exist : B → F)
    (explains : W → F → F → Prop) (w : W)
    (coh : Coherent (arenaOn m holds exist explains))
    (det : DeterminationAt (arenaOn m holds exist explains) w m.concrete)
    (ancestry : ContingentExistenceHasAncestor m holds exist explains w)
    (start : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (support : NecessarySupportHasReasonPath m w exist explains) :
    let A := arenaOn m holds exist explains
    NecessaryActualRootAt m w ∧
    ∃ z y, Contingent A w (exist z) ∧ Earlier A w y z ∧
      m.concrete y ∧ m.ontic.ExistsAt w y ∧ NecessaryAt m.ontic w y ∧
      (graph A w m.concrete).Source y ∧
      ∀ test candidate, let h := losses A w test candidate
        Fits h (explains w) → ¬ Supply h (· = exist y) (exist z) := by
  intro A
  obtain ⟨z, y, hz, path, hc, he, hn, hs⟩ :=
    ContributionDescent.sourceOnPath m holds exist explains w coh det ancestry start
  refine ⟨ContributionDescent.actualRoot m holds exist explains w coh det ancestry start support,
    z, y, hz, path, hc, he, hn, hs, ?_⟩
  intro test candidate h fit trace
  have ne : exist y ≠ exist z := by
    intro eq
    obtain ⟨v, hv, hl⟩ := hz.2
    exact hl (eq ▸ (coh v y).mpr (hn v hv))
  exact (endpoint _ _ _ A w test candidate m.concrete y z ne fit trace).2.2.2 coh hn

end TruthCore.Results.Explanation.EndpointLoss
