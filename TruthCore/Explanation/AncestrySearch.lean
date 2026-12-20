module

public import Mathlib.Probability.Distributions.Geometric
public import TruthCore.Causality.SupplierAuditLikelihood
public import TruthCore.Explanation.AncestryEvidence
public import TruthCore.Explanation.InquiryPresence
public import TruthCore.Logic.DetectorReturn
public import TruthCore.Logic.InvestigatorAssent

/-!
# Looking for the end of one chain of existence facts

Analyst comparison for #143. Attribution deferred. `compatible` and
`TerminalMatches` use complete incoming lists, including negative answers
about omitted links. The modal check is an additional report. `ReportTest`
distinguishes receiving a report from satisfying `item`, which allows
additional reasons wherever it asks for one. See docs/notes/ancestry-search.md.
-/

@[expose] public section
namespace TruthCore.Explanation.AncestrySearch

open MeasureTheory Set
open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.SupplierAudit
open TruthCore.Causality.SupplierAuditLikelihood
open TruthCore.Explanation.AbstractValueFoundation (arenaOn)
open TruthCore.Explanation.AncestryEvidence (OneBrute)
open TruthCore.Explanation.ContributionDescent (DeterminationAt)
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)
open TruthCore.Explanation.InquiryPresence (Permitted AssentRequired)
open TruthCore.Explanation.PSRSelfApplication (Scene)
open TruthCore.Explanation.PSRStrength
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Logic.DetectorReturn (Uniform loss)
open TruthCore.Logic.EpistemicAuthority
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.FoundationPreference.Existence (Verdict investigator)
open TruthCore.Logic.InvestigatorAssent (Wins Standard ForBelief)
open scoped Classical

/-- At a specify separately the reasons among existence facts and the
grounds among individuals. The last coordinate admits additional
individuals at b. No finiteness or depth restriction on any coordinate. -/
abbrev Reading := (ℕ → ℕ → Prop) × (ℕ → ℕ → Prop) × Set ℕ

def present (s : Reading) : Scene → ℕ → Prop
  | .a => fun _ => True
  | .b => fun x => x < 2 ∨ x ∈ s.2.2
  | .c => fun x => 2 ≤ x

/-- At b the existence of 1 explains that of 0 with no input to 1.
At c there are no links. These assignments also specify grounds at b,c. -/
def links (r : ℕ → ℕ → Prop) : Scene → ℕ → ℕ → Prop
  | .a => r
  | .b => fun y x => y = 1 ∧ x = 0
  | .c => fun _ _ => False

def model (s : Reading) : Profile Scene ℕ :=
  ⟨⟨⟨fun _ _ => True⟩, present s, fun _ _ _ => False⟩, fun _ => True, links s.2.1⟩

def frame (s : Reading) : TruthCore.Causality.Frame.CausalityFrame Scene ℕ Unit Unit where
  history := ⟨(model s).ontic, fun _ _ _ => False, ()⟩
  GivesAt := fun _ _ _ _ => False
  CausesIn := fun _ _ _ => False
  MovesIn := fun _ _ _ => False
  DependsForBeing := fun _ _ => False
  PriorSimply := fun _ _ => False
  esse := ()

def facts (s : Reading) := arenaOn (model s) (present s) id (links s.1)

def ancestry (s : Reading) : Prop :=
  ContingentExistenceHasAncestor (model s) (present s) id (links s.1) .a
def determined (s : Reading) : Prop := DeterminationAt (facts s) .a (model s).concrete
def necessary (s : Reading) : Prop := NecessaryConcreteAt (model s) .a
def root (s : Reading) : Prop := NecessaryActualRootAt (model s) .a
def lasts (x : ℕ) (s : Reading) : Prop := NecessaryAt (model s).ontic .a x

def ending (x : ℕ) (keep : Bool) : Reading :=
  (sourced x, sourced x, if keep then {x} else ∅)

/-- Each named recipient has just its successor's existence as immediate
reason. Optionally require evidence of possible absence for each recipient. -/
def compatible (modal : Bool) (checked : Set ℕ) : Set Reading :=
  {s | (auditFrame id checked).access endless s.1 ∧
    (modal = true → ∀ x ∈ checked, Contingent (facts s) .a x)}

/-- Compare the two-aim test with strict minimax under detector loss.
Withholding has lower loss than each categorical answer in some live
case, independently of the case used to evaluate withholding. -/
def Unsettled (live : Set Reading) (p : Reading → Prop) : Prop :=
  (∀ a, Permitted live p a) ∧ ∀ b : Bool, ∃ t ∈ live,
    ∀ s ∈ live, loss (decide (p s)) none < loss (decide (p t)) (some b)

/-- Neither a restriction to three alternatives nor a likelihood model.
Each finite report admits the two endings at the very same x and the
endless chain. The comparative reason uses the earlier equal-support
table on the two endings alone. -/
def FiniteTest : Prop :=
  (∀ s, Coherent (facts s) ∧ Factive (facts s) ∧ Uniform (frame s) ∧
    (facts s).explains .b 1 0 ∧ ¬ Explained (facts s) .b 1) ∧
  ∀ (checked : Set ℕ), checked.Finite → ∀ modal,
    let live := compatible modal checked
    let ray : Reading := (endless, endless, ∅)
    ray ∈ live ∧ ancestry ray ∧ ¬ determined ray ∧ ¬ necessary ray ∧ ¬ root ray ∧
    ∃ x, 2 ≤ x ∧ (∀ i ∈ checked, i < x) ∧
      OneBrute (facts (ending x false)) .a (model (ending x false)).concrete x ∧
      (∀ i, let s := ending x i
            let f := investigator true i
            s ∈ live ∧ determined s ∧ TerminalMatches x s.1 ∧
            (lasts x s ↔ i = true) ∧ (ancestry s ↔ i = true) ∧
            (necessary s ↔ i = true) ∧ (root s ↔ i = true) ∧
            (f.Holds true ↔ root s) ∧ Verdict f () (.refl _) (.refl _)) ∧
      Unsettled live (lasts x) ∧ Unsettled live ancestry ∧
      Unsettled live determined ∧ Unsettled live necessary ∧ Unsettled live root

/-- A terminal list addresses reasons only. Grounding and the status
of other actual individuals can vary independently. -/
def TerminalTest : Prop :=
  ∀ x : ℕ, 2 ≤ x →
    let L := {s : Reading | TerminalMatches x s.1}
    let absent := {s ∈ L | ¬ present s .b x}
    let retained := {s ∈ L | present s .b x}
    AssentRequired L determined ∧ Unsettled L (lasts x) ∧
    AssentRequired absent (fun s => ¬ ancestry s) ∧ Unsettled absent root ∧
    AssentRequired retained necessary ∧ Unsettled retained ancestry ∧
    Unsettled retained root ∧
    AssentRequired {s ∈ retained | ∀ y, ¬ s.2.1 y x} root

/-- Answers that follow together on continuing to find the successor
at every depth. For the modal version, possible absence of each
recipient is tested too. -/
def answers (modal : Bool) : Set Reading :=
  {s | ancestry s ∧ ¬ determined s ∧ (modal = true → ¬ necessary s ∧ ¬ root s)}

/-- A finite answer space may encode many questions. For the chosen
event require a faithful preimage and the same conditional weight.
The goal-relative reason is conditional on the usual role and standard. -/
def Force {Ω : Type} (P : Set Ω) (q k : ℝ) : Prop :=
  ∀ (Y : Type) [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (out : Ω → Y) (A : Set Y) (ν : Measure Y) [IsProbabilityMeasure ν]
    (f : Frame) (a : f.Agent) (r : f.Consideration) (aims : f.Preference → Prop)
    (code : Set Y → f.Content) (actual : Ω),
    out ⁻¹' A = P → ν.real A = q → Standard ν k f a r aims code (out actual) →
    OrdinaryDefinition f → GoalRelativeForce f aims →
    ForBelief f a r code A ∧ (f.Holds (code A) ↔ actual ∈ P)

/-- Any fixed probability with positive mass on matching indefinitely.
A single cutoff works for every measurable consequence of the joint
answer, including the answer itself if measurable. No such mass or
observation method is asserted here. -/
def LearningTest : Prop :=
  (Unsettled (⋂ n : ℕ, compatible false (Iio n)) necessary ∧
   Unsettled (⋂ n : ℕ, compatible false (Iio n)) root) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (read : Ω → Reading) (modal : Bool),
    let E := fun n : ℕ => read ⁻¹' compatible modal (Iio n)
    (∀ n, MeasurableSet (E n)) → 0 < μ.real (⋂ n, E n) →
    ∀ k : ℝ, 0 < k → k ≤ 1/2 →
      ∃ start, ∀ n ≥ start, 0 < μ.real (E n) ∧
        ∀ P : Set Ω, MeasurableSet P → read ⁻¹' answers modal ⊆ P →
          let q := μ.real (P ∩ E n) / μ.real (E n)
          Wins q k ∧ Force P q k

open TruthCore.Logic.ThresholdBelief (skew)

/-- The depth alternative is finite. The other alternative has a
successor for every node and no necessary individual. -/
def pair (n : ℕ) (b : Bool) : Reading :=
  if b then ending (n+2) true else (endless, endless, ∅)

/-- The prior over profiles can delay the switch at any specified cutoff.
Then compare with a proper distribution over finite endings only. -/
def WeightTest : Prop :=
  (∀ n : ℕ, let E := fun m : ℕ => pair n ⁻¹' compatible true (Iio m)
    let D := {b | determined (pair n b)}
    let R := {b | root (pair n b)}
    let f := TruthCore.Logic.InvestigatorAssent.Control.investigator (1/10)
    IsProbabilityMeasure skew ∧ E n = univ ∧ skew.real (⋂ m, E m) = 1/20 ∧
    D = {true} ∧ R = D ∧ skew.real R = 19/20 ∧
    ForBelief f () () id R ∧
    ∃ start, ∀ m ≥ start, 0 < skew.real (E m) ∧
      Wins (skew.real (Dᶜ ∩ E m) / skew.real (E m)) (1/10) ∧
      Wins (skew.real (Rᶜ ∩ E m) / skew.real (E m)) (1/10)) ∧
  ∀ p : unitInterval, p ≠ 0 → p ≠ 1 →
    let μ := ProbabilityTheory.geometricMeasure p
    let read := fun d : ℕ => ending (d+2) true
    let E := fun n : ℕ => read ⁻¹' compatible true (Iio n)
    IsProbabilityMeasure μ ∧ (⋂ n, E n) = ∅ ∧
    (∀ d, determined (read d) ∧ root (read d)) ∧
    ∀ n, 0 < μ.real (E n) ∧ μ.real ((read ⁻¹' answers true) ∩ E n) / μ.real (E n) = 0

/-- The continuing search asks only for some immediate reason at each
individual. A report of an end at x needs a path up to x and a complete
negative finding there. Earlier links need not be unique. -/
def item : Option ℕ → ℕ → Reading → Prop
  | none, i, s => ∃ y, s.1 y i
  | some x, i, s => (i < x → s.1 (i+1) i) ∧ (i = x → ∀ y, ¬ s.1 y i)

/-- The report E n can be wrong. At any one stage compare the mass of
false reports with that of correct reports. Over nested stages a bound
on false reports for each item suffices given a positive limiting mass. -/
def ReportTest : Prop :=
  ∀ (kind : Option ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (read : Ω → Reading) (E : ℕ → Set Ω),
    let I := fun i => {t | item kind i (read t)}
    let C := ⋂ i, I i
    (∀ i, MeasurableSet (I i)) → (∀ n, MeasurableSet (E n)) →
    (kind = none → C ⊆ read ⁻¹' answers false) ∧
    (∀ x, kind = some x → 2 ≤ x → C ⊆ {t | determined (read t) ∧
      (¬ present (read t) .b x → ¬ ancestry (read t))}) ∧
    ∀ k : ℝ, 0 < k → k ≤ 1/2 →
      (∀ n, 0 < μ.real (E n) →
        (Wins (μ.real (C ∩ E n) / μ.real (E n)) k ↔
          (1-k) * μ.real (E n \ C) < k * μ.real (C ∩ E n))) ∧
      (Antitone E → 0 < μ.real (⋂ n, E n) →
        (∀ i, ∀ δ : ℝ, 0 < δ → ∃ n, μ.real (E n \ I i) < δ) →
        ∃ start, ∀ n ≥ start, 0 < μ.real (E n) ∧
          ∀ P : Set Ω, MeasurableSet P → C ⊆ P →
            let q := μ.real (P ∩ E n) / μ.real (E n)
            Wins q k ∧ Force P q k)

end TruthCore.Explanation.AncestrySearch
