module

public import TruthCore.Results.Logic.CorrectionSubject.Evidence.Solution
public import TruthCore.Results.Causality.SuppliedInference.Solution
public import TruthCore.Results.Logic.ContrastiveWorldview.Solution

/-! Worked applications to the same producer. The transfer of the earlier
exercise is a role assignment, not a new inference about actual causes. -/
@[expose] public section

namespace TruthCore.Results.Logic.CorrectionSubject
open TruthCore.Logic.CorrectionSubject
open TruthCore.Logic.CorrectionSubject.Evidence
open TruthCore.Case.Catholicism
open TruthCore.Alternatives.ChineseRoom
open TruthCore.Logic.NamingAssent.Control (mind)
open TruthCore.Explanation.EpisodeCorrection
open TruthCore.Causality.SuppliedInference (slot)
open TruthCore.Causality.SuppliedInference.Control (process Event respect)
open TruthCore.Causality.ExerciseContribution (Credit Realized Step)

/-- In this application atom 0 reads "the displaced report was of relief"
and 1 reads "the episodes are distinct". We stipulate the one-slot case
where the displaced reading was accurate. -/
def role (b : Bool) : TransferRole := if b then .source else .producer

theorem supplied (runs b : Bool) :
    let F := trial runs b
    let m := process false
    m.coherent ∧ Credit m respect true false true ∧
    Relation.TransGen (Step m) .comparison .conclusion ∧
    role (m.bearer .supply) = .source ∧ role (m.bearer .conclusion) = .producer ∧
    Realized m respect false true ∧ ¬ Realized m respect true true ∧
    UnderstandsIntrinsically F .producer () ∧
    (UnderstandsIntrinsically F .source () ↔ b = true) ∧
    Revises (fun _ : Fin 1 => false) (endorsement (F.org .producer) false) ∧
    (∀ t, endorsement (F.org .producer) false true t ↔ slot ⟨0, 0, 1, t, true⟩ 1 = true) := by
  intro F m
  obtain ⟨coh, _, _, _, _, realized, none, credit, path⟩ :=
    TruthCore.Results.Causality.SuppliedInference.constitution.1 false
  obtain ⟨_, _, grasp, _, _, correct⟩ := (checks transfer).2.1 runs b
  refine ⟨coh, credit, path.mpr rfl, rfl, rfl, realized, none, grasp, ?_, ?_, ?_⟩
  · simp [F, UnderstandsIntrinsically, trial, mind]
  · have start : assess (overlay (fun _ : Fin 1 => some false) 0) = some false := by decide
    exact (correct 1 _ 0 false _ start rfl).mpr ⟨rfl, decide_eq_true ⟨0, rfl⟩⟩
  · intro t
    change endorsement procedure false true t ↔ _
    cases t <;> simp [endorsement, reports, procedure, DFA.mem_accepts, DFA.eval, slot,
      TruthCore.Causality.SuppliedInference.recommendation, TruthCore.Logic.MatchedRecommendation.recommend]

/-- Two contents. The producer grasps the bearing of relief on the count.
The source grasps a different content (e.g. that the two endpoints are
painful). Neither ascription is inferred from a sequence of answers. -/
def other (Q : Program (Option Bool)) :
    Frame TransferRole (Option Bool) Bool (Option Bool) Unit where
  org := fun x => match x with
    | .source => Q
    | .producer => procedure
    | _ => idle
  power := (trial true true).power
  func := (trial true true).func
  realizedIn := (trial true true).realizedIn
  Understands := fun x c => if c then x = .producer else x = .source

/-- The source may have intellect and the computational rule can hold
without understanding this reason even through an arbitrarily long test. -/
theorem finiteEvidence (n : Nat) :
    ∃ Q : Program (Option Bool), Finite Q.State ∧ Reduced Q ∧
    Matches procedure Q n ∧ ¬ SameBehaviour procedure Q ∧
    ProgramFixesUnderstanding (other Q) ∧
    (∀ x, mind true x ↔ ∃ c, UnderstandsIntrinsically (other Q) x c) ∧
    UnderstandsIntrinsically (other Q) .producer true ∧
    UnderstandsIntrinsically (other Q) .source false ∧
    ¬ UnderstandsIntrinsically (other Q) .source true := by
  obtain ⟨Q, fin, reducedQ, agrees, diff, _⟩ := Evidence.boundary.2.2 (n + 2)
  refine ⟨Q, fin, reducedQ, fun w hw => agrees w (by omega), diff, ?_, ?_, rfl, rfl,
    fun h => TransferRole.noConfusion h⟩
  · have accepted : [some false, none] ∈ Q.dfa.accepts :=
      (agrees _ (by simp)).mp rfl
    have d1 : procedure.dfa.accepts ≠ idle.dfa.accepts := fun h =>
      (show [some false, none] ∉ idle.dfa.accepts from fun e => e)
        (h ▸ (show [some false, none] ∈ procedure.dfa.accepts from rfl))
    have d2 : Q.dfa.accepts ≠ idle.dfa.accepts := fun h =>
      (show [some false, none] ∉ idle.dfa.accepts from fun e => e) (h ▸ accepted)
    have d3 : procedure.dfa.accepts ≠ Q.dfa.accepts := diff
    intro x y c iso
    have eq := sameProgram_sameBehaviour iso
    cases x <;> cases y <;>
      simp [SameBehaviour, other, UnderstandsIntrinsically, d1, d2, d3, Ne.symm d1,
        Ne.symm d2, Ne.symm d3] at eq ⊢
  · intro x
    simp [mind, UnderstandsIntrinsically, other, Bool.exists_bool, or_comm]

open TruthCore.Logic.ContrastiveWorldview

/-- An observation law may inspect both entire response functions,
the producer's endorsements and the intrinsic power profiles. The law
being common to both hypotheses is an additional condition. -/
theorem correctionReport (runs : Bool) (c : Comparison)
    (report : (TransferRole → Language (Option Bool)) →
      (Bool → Bool → Bool → Prop) → (TransferRole → Option Bool) → ℚ) :
    (c.prior < posteriorW c ↔ c.likelihoodV < c.likelihoodW) ∧
    ((∀ b : Bool, (if b then c.likelihoodW else c.likelihoodV) =
      report (fun x => ((trial runs b).org x).dfa.accepts)
        (endorsement ((trial runs b).org .producer)) (trial runs b).power) →
      posteriorW c = c.prior) := by
  obtain ⟨stable, gain, _⟩ := (ContrastiveWorldview.updateConstraints c).2.2.2
  exact ⟨gain, fun law => stable ((law true).trans (law false).symm)⟩

end TruthCore.Results.Logic.CorrectionSubject
