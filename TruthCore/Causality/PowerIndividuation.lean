module

public import TruthCore.Causality.RootRange
public import TruthCore.Causality.RootPerfectionExclusion
public import TruthCore.Causality.SurveyCapabilityProfiles

/-! Analyst comparison for #143. Attribution deferred. Proposed contents
are interpreted as real intrinsic determinations in one common family.
The application to powers requires that interpretation. The general
comparison assumes no response law, sameness of nature or unique root. -/

@[expose] public section
namespace TruthCore.Causality.PowerIndividuation
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.RootMultiplication (HasLimitingPrinciple SameActProfile)
open TruthCore.Causality.RootPerfectionExclusion
open TruthCore.Causality.RootPurity (UnlimitedDeterminationsArePure)
open TruthCore.Causality.RootIndividuation (Matches Separates)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.SurveyCapabilityProfiles (Process Disposition)

/-- OPEN. Only for roots lacking the three represented limits, here
and at successors. Maximality allows incomparable profiles. -/
def MaximalRoots {W B P D : Type} (m : Profile W B) (w : W)
    (Composite : B → Prop) (Prior : B → B → Prop) (nature esse : B → P)
    (adm : Set D → Prop) (has : B → D → Prop) : Prop :=
  ∀ v, v = w ∨ m.ontic.frame.access w v → ∀ x, ActualRoot m v x →
    ¬ HasLimitingPrinciple Composite Prior nature esse x →
    Maximal adm (ActualProfile has x)

namespace Control
open TruthCore.Causality.RetainedGround.Model (swap)
open TruthCore.Causality.RootRange.Control (feature)
open TruthCore.Causality.RootPurity.Control (none1 none2)

/-- A standard receiver (none) has two channels. For either sender
(some x) and each powered channel d a normal trial produces a signal
there. Readout none detects any signal, some d detects just d. These
are trial roles, with no assertion of presence in swap. -/
def trial (power : Bool → Bool → Prop) (readout : Option Bool) :
    Process Bool (Option Bool) where
  stimulus := fun t => t = true
  masked := fun _ => False
  finked := fun _ => False
  response := fun t sender receiver => t = true ∧ receiver = none ∧
    ∃ x d, sender = some x ∧ power x d ∧ (readout = none ∨ readout = some d)

def seen (power : Bool → Bool → Prop) (x : Bool) (readout : Option Bool) : Prop :=
  Disposition (trial power readout) (some x) none

/-- At most one channel. The rival assumes physical exclusion for
this test. Whether such a restriction applies to a root stays open. -/
def exclusive (q : Set Bool) : Prop := q.Subsingleton

abbrev fixed := feature true
def opposed (x d : Bool) : Prop := d = x

abbrev maximal (a : Set Bool → Prop) (p : Bool → Bool → Prop) :=
  MaximalRoots swap false none1 none2 id id a p
abbrev limits (a : Set Bool → Prop) (p : Bool → Bool → Prop) :=
  PositiveProfileExclusionLimits a p (fun _ => True) none1 none2 id id

/-- The purity assignments are stipulated. Compare two shared channels,
different exclusive channels and an omitted compatible channel. -/
def Tests : Prop :=
  (∀ p : Bool → Bool → Prop, ∀ x d, seen p x (some d) ↔ p x d) ∧
  (∀ x, ActualRoot swap x x ∧ ¬ HasLimitingPrinciple none1 none2 id id x) ∧
  (∀ p : Bool → Bool → Prop, UnlimitedDeterminationsArePure none1 none2 id id p
    (fun _ => True)) ∧
  ¬ NecessaryActualRootAt swap false ∧
  (maximal (fun _ => True) fixed ∧ limits (fun _ => True) fixed ∧
    SameActProfile (seen fixed) false true ∧ Matches swap false id fixed ∧
    ¬ Separates swap false id fixed) ∧
  (maximal exclusive opposed ∧ ¬ limits exclusive opposed ∧
    seen opposed false none ∧ seen opposed true none ∧
    seen opposed false (some false) ∧ ¬ seen opposed true (some false) ∧
    Separates swap false id opposed ∧ ¬ Matches swap false id opposed) ∧
  (¬ maximal (fun _ => True) (feature false) ∧ limits (fun _ => True) (feature false) ∧
    UnexplainedAbsence (fun _ => True) (feature false) true true ∧
    ¬ Matches swap false id (feature false))
end Control
end TruthCore.Causality.PowerIndividuation
