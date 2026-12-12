module

public import TruthCore.Logic.BearerEvidence
public import TruthCore.Results.Logic.InvestigatorAssent.Solution
import Mathlib.Tactic.FinCases

@[expose] public section

namespace TruthCore.Results.Logic.BearerEvidence

open MeasureTheory Set
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.BearerEvidence
open TruthCore.Logic.InvestigatorAssent (inputs Budget Wins)
open TruthCore.Results.Logic.InvestigatorAssent (wins reason assent)

theorem present {W B : Type} {m : Profile W B} {w : W}
    {report : B → (B → Bool) → Prop} (em : ExcludedMiddle)
    (fixed : Local m w report) (x : B) (found : Detected report x) :
    m.ontic.ExistsAt w x := by
  obtain ⟨yes, mask, _, keep, no⟩ := found
  rcases em (m.ontic.ExistsAt w x) with hx | absent
  · exact hx
  · have eq : report x mask = report x (fun _ => true) :=
      fixed x fun y hy => keep y (fun e => absent (e ▸ hy))
    exact (no (eq.mpr yes)).elim

theorem being {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (report : B → (B → Bool) → Prop)
    (em : ExcludedMiddle)
    (existsAct : ExistingInActAt m.ontic G.InAct G.esse w)
    (fixed : Local m w report)
    (covers : Coverage G report) :
    ActualityOnlyInsofarAsBeingReading G.InAct G.esse := by
  intro x r h
  rcases em (r = G.esse) with e | ne
  · exact e ▸ h
  · exact existsAct x (present em fixed x (covers x r h ne))

theorem assessment : Assessment := by
  intro Ω W B V T R fin meas single m w G part name report μ prob k S f a r aims code actual A
    cap margin std ord goal em existsAct fixed
  have enough (E : Set Ω) (h : S ⊆ E) : Wins (μ.real E) k :=
    wins cap (lt_of_le_of_lt (sub_le_sub_left (measureReal_mono h) 1) margin)
  constructor
  · intro x found
    apply reason std ord goal
    apply enough
    intro s hs
    have e : ExistingInActAt (m s).ontic (G s).InAct (G s).esse (w s) := existsAct hs
    exact e x (present (em hs) (fixed s hs) x (found s hs))
  intro covers
  have sub : S ⊆ A 7 :=
    fun s hs => being (m s) (w s) (G s) (report s) (em hs) (existsAct hs)
      (fixed s hs) (covers s hs)
  refine ⟨enough _ sub, reason std ord goal _ (enough _ sub), ?_⟩
  intro bound
  apply assent m w G part name μ k S f a r aims code actual _ std ord goal
  have same (i : Fin 11) : A i ∪ Sᶜ = (if i = 7 then univ else A i) ∪ Sᶜ := by
    split
    · next eq =>
      subst i
      rw [univ_union]
      apply eq_univ_of_forall
      intro s
      by_cases h : s ∈ S
      · exact Or.inl (sub h)
      · exact Or.inr h
    · rfl
  change Budget μ k S A
  unfold Budget
  simp_rw [same]
  exact bound

open TruthCore.Causality.CalibratedCoverage.Controls
open TruthCore.Logic.BearerEvidence.Control
open TruthCore.Logic.ThresholdBelief (skew)
open TruthCore.Logic.InvestigatorAssent.Control (investigator)
open TruthCore.Logic.EpistemicAccuracy (error)

private theorem fixed : Local base () report := by
  intro x a b h
  have eq : a (if x = .characterized then .effect else x) =
      b (if x = .characterized then .effect else x) :=
    h _ (by cases x <;> exact trivial)
  exact congrArg (· = true) eq

private theorem found (x : Bearer) (hx : x ≠ .characterized) : Detected report x := by
  refine ⟨rfl, fun y => decide (y ≠ x), by simp, fun y ne => by simp [ne], ?_⟩
  simp [report, hx]

private theorem covers : Coverage (grades true) report :=
  fun x _ h _ => found x h.2

private theorem rest (b : Bool) (i : Fin 11) (ne : i ≠ 7) : b ∈ events i := by
  fin_cases i
  · exact ⟨.source, ⟨⟨trivial, trivial⟩, fun y h => by cases h.2.2.2⟩, fun _ _ => trivial⟩
  · exact Classical.em
  · cases b <;> exact fun _ _ _ h => h.elim
  · cases b
    · exact genus true false
    · intro n hn x hx he
      exact genus true false n ⟨hn.1.1, hn.2⟩ x hx he.1
  · cases b
    · exact (existingAct true false).1
    · intro x hx
      exact ⟨(existingAct true false).1 x hx, fun eq => by subst x; exact hx⟩
  · intro c x _ _ edge
    have edge : cause false c x .esse := by cases b <;> exact edge
    cases c with
    | source =>
      cases x with
      | effect => exact .single ⟨trivial, trivial, rfl, rfl⟩
      | _ => exact edge.elim
    | _ => exact edge.elim
  · cases b
    · exact fun _ => ⟨.source, maximum true false⟩
    · exact fun _ => ⟨.source, ⟨trivial, by decide⟩, (maximum true false).2⟩
  · exact (ne rfl).elim
  · cases b
    · exact transfer true false
    · intro n all x r hx hc ha
      apply transfer true false n _ x r hx hc ha.1
      intro y hy he
      exact all y hy ⟨he, fun eq => by subst y; exact he⟩
  · exact fun _ _ h => h.elim
  · intro n hn _ every _ unique
    cases b
    · have eq := unique .source (maximum true false)
      subst n
      exact ((coverage_iff true false).mp every |> Bool.false_ne_true).elim
    · exact ⟨rfl, (unique .source ⟨⟨trivial, by decide⟩, (maximum true false).2⟩).symm⟩

theorem tests : Control.Tests := by
  have missed : ¬ Detected report .characterized := by
    rintro ⟨_, mask, _, keep, no⟩
    exact no (keep .effect (by decide))
  have ev (i : Fin 11) : events i = if i = 7 then {true} else univ := by
    split
    · next eq =>
      subst i
      ext b
      cases b
      · exact iff_of_false (beingFails true false) (by decide)
      · exact iff_of_true
          (being base () (grades true) report Classical.em (rest true 4 (by decide))
            fixed covers) rfl
    · next ne => exact eq_univ_of_forall (fun b => rest b i ne)
  have seventh : events 7 = {true} := by rw [ev]; rfl
  have god : {b | GodExists (name b)} = ({true} : Set Bool) := by
    ext b
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨.source, h, rfl⟩⟩
  refine ⟨fixed, found .effect (by decide), rfl, missed, covers,
    fun h => missed (h .characterized .p trivial (by decide)),
    ⟨.characterized, .p, trivial, fun h => h⟩, ev, god, ?_⟩
  obtain ⟨prob, heavy, _⟩ := ThresholdBelief.skewSurvivor
  let := prob
  obtain ⟨q, _, _, ord, goal, std, prior, _, _, _, cheap, _⟩ := InvestigatorAssent.tests
  have enough : 1 - skew.real {true} < 1 / 10 := by rw [heavy]; norm_num
  have inside (i : Fin 11) (ne : i ≠ 7) : ({true} : Set Bool) ⊆ events i :=
    fun b _ => rest b i ne
  have budget : Budget skew (1/10) {true} (fun i => if i = 7 then univ else events i) := by
    refine ⟨prob, by norm_num, by norm_num, ?_⟩
    have top (i : Fin 11) : (if i = 7 then univ else events i) ∪ ({true} : Set Bool)ᶜ =
        univ := by
      rw [ev i]
      split <;> exact univ_union _
    simpa only [top, probReal_univ, sub_self, Finset.sum_const_zero, add_zero] using enough
  refine ⟨(assessment Bool Unit Bearer Unit Unit Respect (fun _ => base) (fun _ => ())
    grades (fun _ _ _ => False) name (fun _ => report) skew (1/10) {true}
    (investigator (1/10)) () () _ id false (by norm_num) enough std ord goal
    (inside 1 (by decide)) (inside 4 (by decide)) (fun _ _ => fixed)).2
    (by rintro _ rfl; exact covers) |>.2.2 budget, ?_, ?_⟩
  · have swap : ({b | (!b) ∈ events 7}ᶜ : Set Bool) =
        TruthCore.Logic.InvestigatorAssent.Control.question := by
      rw [seventh, q]
      ext b
      cases b <;> decide
    rw [swap]
    exact prior.2.2.1
  · rw [seventh, ← q]
    exact cheap

end TruthCore.Results.Logic.BearerEvidence
