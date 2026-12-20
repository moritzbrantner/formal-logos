module

public import TruthCore.Logic.CorrectionSubject.Evidence
public import TruthCore.Results.Explanation.EpisodeCorrection.Solution
public import TruthCore.Results.Explanation.InquiryPresence.Solution

@[expose] public section
namespace TruthCore.Results.Logic.CorrectionSubject
open TruthCore.Logic.CorrectionSubject
open TruthCore.Logic.CorrectionSubject.Evidence
open TruthCore.Alternatives.ChineseRoom
open TruthCore.Case.Catholicism
open TruthCore.Logic.NamingAssent.Control (mind rich events)
open TruthCore.Explanation.EpisodeCorrection
open TruthCore.Results.Explanation

private theorem equalDFA {α S : Type} (P Q : DFA α S)
    (step : P.step = Q.step) (start : P.start = Q.start) (accept : P.accept = Q.accept) :
    P = Q := by
  cases P
  cases Q
  congr

/-- Each state is identified by the set of inputs it would still accept.
Reachability lets us recover all of them from the common responses. -/
theorem program {α : Type} {P Q : Program α} (hp : Reduced P) (hq : Reduced Q)
    (same : SameBehaviour P Q) : SameProgram P Q := by
  change P.dfa.accepts = Q.dfa.accepts at same
  choose reach reaches using hp.1
  let f (s : P.State) := Q.dfa.eval (reach s)
  have residual (s : P.State) : Q.dfa.acceptsFrom (f s) = P.dfa.acceptsFrom s := by
    unfold f
    rw [← Language.leftQuotient_accepts_apply, ← same,
      Language.leftQuotient_accepts_apply, reaches]
  have sync (w : List α) : f (P.dfa.eval w) = Q.dfa.eval w := by
    apply hq.2
    rw [residual, ← Language.leftQuotient_accepts_apply, same,
      Language.leftQuotient_accepts_apply]
  have bij : Function.Bijective f := by
    constructor
    · intro s t e
      apply hp.2
      rw [← residual, ← residual, e]
    · intro t
      obtain ⟨w, rfl⟩ := hq.1 t
      exact ⟨_, sync w⟩
  let g := Equiv.ofBijective f bij
  have move (s : P.State) (a : α) : g (P.dfa.step s a) = Q.dfa.step (g s) a := by
    obtain ⟨w, rfl⟩ := hp.1 s
    change f _ = Q.dfa.step (f _) _
    rw [← DFA.eval_append_singleton, sync, sync, DFA.eval_append_singleton]
  refine ⟨g, equalDFA _ _ ?_ (sync []) ?_⟩
  · funext t a
    change g (P.dfa.step (g.symm t) a) = Q.dfa.step t a
    rw [move, g.apply_symm_apply]
  · ext t
    have e : Q.dfa.acceptsFrom t = P.dfa.acceptsFrom (g.symm t) := by
      rw [← residual]
      change _ = Q.dfa.acceptsFrom (g (g.symm t))
      rw [g.apply_symm_apply]
    change [] ∈ P.dfa.acceptsFrom (g.symm t) ↔ [] ∈ Q.dfa.acceptsFrom t
    rw [e]

theorem transfer : Transfer := by
  intro B α C K E F x y hp hq same
  have iso := program hp hq same
  exact ⟨iso, fun fix c => (fix x y c iso).mpr⟩

theorem reduced {α : Type} {P : Program α} {d k : Nat} (h : Bounds P d k) :
    Reduced P := by
  refine ⟨fun s => ?_, fun s t e => h.2 s t (fun v _ => by rw [e])⟩
  obtain ⟨w, _, hw⟩ := h.1 s
  exact ⟨w, hw⟩

theorem small : Bounds procedure 2 1 := by
  constructor
  · rintro (_ | (_ | _))
    · exact ⟨[], by decide, rfl⟩
    · exact ⟨[some false], by decide, rfl⟩
    · exact ⟨[some false, none], by decide, rfl⟩
  · intro s t h
    have now := h [] (by decide)
    have later := h [none] (by decide)
    change Option Bool at s t
    change (s = some true ↔ t = some true) at now
    change (s.map (fun _ => true) = some true ↔ t.map (fun _ => true) = some true) at later
    rcases s with _ | (_ | _) <;> rcases t with _ | (_ | _) <;> simp_all <;> rfl

private theorem powers (runs b : Bool) : CausalPowersFixUnderstanding (trial runs b) := by
  intro x y _ eq
  cases x <;> cases y <;> simp_all [UnderstandsIntrinsically, trial, mind]

/-- At these two settings a single revealing response separates every
bearer with the procedure from every idle bearer. -/
private theorem aligned (b : Bool) : ProgramFixesUnderstanding (trial b b) := by
  let w : List (Option Bool) := [some false, none]
  have detect (x : TransferRole) (q : Unit) :
      UnderstandsIntrinsically (trial b b) x q ↔ w ∈ ((trial b b).org x).dfa.accepts := by
    change mind b x ↔ w ∈ (if x = .producer ∨ (b = true ∧ x = .source) then procedure else idle).dfa.accepts
    by_cases h : x = .producer ∨ (b = true ∧ x = .source)
    · rw [ite_eq_left h]
      exact iff_of_true h rfl
    · rw [ite_eq_right h]
      exact iff_of_false h (fun e => e)
  intro x y c e
  have eq := sameProgram_sameBehaviour e
  unfold SameBehaviour at eq
  rw [detect, detect, eq]

private theorem revision (n : Nat) (e : Evidence n) (i : Fin n) (old : Bool) (x : Fin n → Bool)
    (start : assess (overlay e i) = some false) (known : e i = some old) :
    Revises x (endorsement procedure old) ↔ old = false ∧ distinct x = true := by
  obtain ⟨after, cert⟩ := EpisodeCorrection.withdrawal n e i start
  rw [known] at after
  have pre (j : Bool) : endorsement procedure old j false ↔ assess (overlay e i) = some j := by
    rw [start]
    cases old <;> cases j <;> simp [endorsement, reports, procedure, DFA.mem_accepts, DFA.eval]
  have post (j : Bool) : endorsement procedure old j true ↔ assess e = some j := by
    rw [after]
    cases old <;> cases j <;> simp [endorsement, reports, procedure, DFA.mem_accepts, DFA.eval]
  simpa only [known, Option.some.injEq] using cert x _ pre post

theorem checks (h : Transfer) : Checks := by
  have hr := reduced small
  refine ⟨hr, ?_, ⟨fun _ _ => rfl, aligned false, by simp [UnderstandsIntrinsically, trial, mind]⟩,
    ?_⟩
  · intro runs b F
    exact ⟨Or.inl ⟨rfl, by decide⟩, Or.inl ⟨rfl, by decide⟩, Or.inl rfl, fun _ _ h => h,
      powers runs b, revision⟩
  intro b
  have same : SameBehaviour ((trial true b).org .source) ((trial true b).org .producer) := rfl
  refine ⟨same, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro fix
    have source := (h _ _ _ _ _ (trial true b) .source .producer hr hr same).2 fix () (Or.inl rfl)
    simpa [UnderstandsIntrinsically, trial, mind] using source
  · rintro rfl
    exact aligned true
  · rintro ⟨_, nec, _⟩
    cases b
    · rfl
    · cases nec .source (Or.inr ⟨rfl, rfl⟩)
  · rintro rfl
    refine ⟨powers true false, ?_, .source, ?_, by decide⟩
    · rintro x (rfl | ⟨bad, _⟩)
      · rfl
      · cases bad
    · exact ⟨fun h => TransferRole.noConfusion h, fun _ h => TransferRole.noConfusion h.1⟩

theorem decisions (h : Checks) (roles : TruthCore.Logic.NamingAssent.Control.Test) :
    Decisions := by
  intro N ok p
  obtain ⟨eventsEq, conclusion⟩ := roles.2.2.2.2.2 N ok
  have truth (b : Bool) : p b ↔ b = true := Set.ext_iff.mp conclusion b
  have yes := (truth true).mpr rfl
  have no := mt (truth false).mp Bool.false_ne_true
  have hf := fun b => (h.2.2.2 b).2.1
  have hb := fun b => (h.2.2.2 b).2.2
  have f : {b | functional b} = {true} := Set.ext hf
  have a : {b | biological b} = {false} := Set.ext hb
  rw [f, a]
  refine ⟨?_, ?_, ?_, ?_, ?_, InquiryPresence.inquiry.2.1 Bool Set.univ p
    ⟨true, Set.mem_univ _, yes⟩ ⟨false, Set.mem_univ _, no⟩, ?_⟩
  · intro b
    have richIff := (roles.2.2.2.1 (mind b) (mind b) (fun _ hi => hi)).1
    simp [truth, richIff, UnderstandsIntrinsically, trial, mind, eventsEq]
  · exact (InquiryPresence.inquiry.1 Bool _ _ (Set.singleton_nonempty _)).mpr
      (by simpa using yes)
  · rintro (_ | (_ | _)) ne <;> first | exact (ne rfl).elim |
      exact ⟨true, rfl, by simp [TruthCore.Logic.DetectorReturn.loss]⟩
  · exact (InquiryPresence.inquiry.1 Bool _ _ (Set.singleton_nonempty _)).mpr
      (by simpa using no)
  · rintro (_ | (_ | _)) ne <;> first | exact (ne rfl).elim |
      exact ⟨false, rfl, by simp [TruthCore.Logic.DetectorReturn.loss]⟩
  · rintro (_ | (_ | _)) ne
    · exact (ne rfl).elim
    · exact ⟨true, Set.mem_univ _, fun _ _ => by change 1 < 2; decide⟩
    · exact ⟨false, Set.mem_univ _, fun _ _ => by change 1 < 2; decide⟩

end TruthCore.Results.Logic.CorrectionSubject
