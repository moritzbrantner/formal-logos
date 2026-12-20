module

public import TruthCore.Causality.SelectionScope
public import TruthCore.Logic.Doxastic
public import TruthCore.Logic.FoundationPreference

/-!
# Must some bearer here be able to produce the very same detector?

Analyst tests for #143 and #2315. Attribution deferred. The modal alternatives
inside each interpretation and the two interpretations a subject considers
are different types. Assignment of a power relation is a compatibility test.
-/

@[expose] public section
namespace TruthCore.Logic.DetectorReturn

open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Causality.SelectionScope (possibilityPower)
open TruthCore.Modal.ModalGrounding (AristotelianGroundingFor InitiatorPresentFor)
open TruthCore.Modal.PrussPowerPremises.Model (Bg gFrame noGiving)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Explanation.PSRSelfApplication (Scene)
open TruthCore.Explanation.BruteContingencyParity (NoBruteContingentExistenceAt)
open FoundationPreference.Existence
open Doxastic

/-- Can one assignment satisfy both modal power conditions on this domain?
The proposition p is fixed throughout. -/
def Fits {W B T R : Type} (F : CausalityFrame W B T R) (S p : W → Prop) : Prop :=
  ∃ power, ∀ v, S v → AristotelianGroundingFor F power v p ∧ InitiatorPresentFor F power v p

/-- When p is absent but accessible, some current individual must be present
in some accessible p-world. Sufficiency is for assignment alone. -/
def Criterion : Prop :=
  ∀ (W B T R : Type) (F : CausalityFrame W B T R) (S p : W → Prop),
    Fits F S p ↔ ∀ v, S v → AristotelianGroundingFor F (possibilityPower F) v p

/-- Keep the entire ontic component of the earlier matched comparison.
The added fields play no role in the power conditions. -/
def matched (i : Bool) : CausalityFrame Scene Bool Unit Unit where
  history := ⟨(scene i).ontic, fun _ _ _ => False, ()⟩
  GivesAt := fun _ _ _ _ => False
  CausesIn := fun _ _ _ => False
  MovesIn := fun _ _ _ => False
  DependsForBeing := fun _ _ => False
  PriorSimply := fun _ _ => False
  esse := ()

/-- Apply the same domain rule S to the roster in each interpretation. -/
def live (S : (Bool → Prop) → Prop) (i : Bool) : Prop :=
  Fits (matched i) (fun v => S ((scene i).ontic.ExistsAt v))
    (fun v => (scene i).ontic.ExistsAt v true)

def persists (i : Bool) : Prop := NecessaryAt (scene i).ontic .a false

def covered (i : Bool) : Prop :=
  NoBruteContingentExistenceAt ⟨(scene i).ontic, tokens⟩ .a

/-- g is the initial bearer, d the detector and c the additional individual.
The extra world none has all three. At the old c only the newcomer exists. -/
def expanded : CausalityFrame (Option Scene) Bg Unit Bool :=
  gFrame (fun _ _ => True) (fun v x => match v, x with
    | none, _ => True
    | some .a, z => z ≠ .c
    | some .b, z => z = .g
    | some .c, z => z = .c) noGiving

/-- A single assignment works for every property preserved when the
roster grows. Each property is evaluated on actual world rosters. -/
def Uniform {W B T R : Type} (F : CausalityFrame W B T R) : Prop :=
  ∃ power, ∀ P : (B → Prop) → Prop, Monotone P → ∀ v,
    let p := fun u => P (F.history.ontic.ExistsAt u)
    AristotelianGroundingFor F power v p ∧ InitiatorPresentFor F power v p

/-- An accessible roster adding any individual must have an accessible
extension sharing someone with the point of departure. -/
def Extensions : Prop :=
  (∀ (W B T R : Type) (F : CausalityFrame W B T R),
    let m := F.history.ontic
    Uniform F ↔ ∀ v u, m.frame.access v u → ¬ m.ExistsAt u ≤ m.ExistsAt v →
      ∃ z, m.frame.access v z ∧ m.ExistsAt u ≤ m.ExistsAt z ∧
        ∃ x, m.ExistsAt v x ∧ m.ExistsAt z x) ∧
  Uniform expanded ∧
  ¬ Fits expanded (fun _ => True) (fun v =>
    expanded.history.ontic.ExistsAt v .d ∧ ¬ expanded.history.ontic.ExistsAt v .c)

def Tests : Prop :=
  (∀ i, (persists i ↔ i = true) ∧ (covered i ↔ persists i) ∧
    ∀ S, live S i ↔ (S ((scene false).ontic.ExistsAt .c) → persists i)) ∧
  (∀ v, expanded.history.ontic.ExistsAt v .d → expanded.history.ontic.ExistsAt v .g) ∧
  ¬ expanded.history.ontic.ExistsAt (some .c) .g ∧
  Fits expanded (fun _ => True) (fun v => expanded.history.ontic.ExistsAt v .d) ∧
  ¬ Fits expanded (fun _ => True) (· = some .a)

/-- Truth, withholding, error in ascending order of loss. Only order matters. -/
def loss (i : Bool) : Option Bool → Nat
  | none => 1
  | some b => if i = b then 0 else 2

/-- Every rival incurs some live loss strictly above all live losses of
this answer. For the finite nonempty comparison this is strict minimax. -/
def Best (S : (Bool → Prop) → Prop) (a : Option Bool) : Prop :=
  ∀ b, b ≠ a → ∃ j, live S j ∧ ∀ i, live S i → loss i a < loss j b

/-- Idealized adoption. The subject retains exactly the accounts compatible
with the selected condition, even if the actual account is excluded. -/
def subject (S : (Bool → Prop) → Prop) (actual : Bool) : Context Unit Bool :=
  ⟨fun _ => fixed (live S), actual⟩

/-- The earlier pro tanto reason can accompany either pattern of adoption.
Within this pair the local token question and persistence agree extensionally. -/
def Decisions : Prop :=
  ∀ actual, Verdict (investigator true actual) () (.refl _) (.refl _) ∧
    ∀ S, let c := subject S actual
      (S ((scene false).ontic.ExistsAt .c) → Best S (some true) ∧ Believes c () persists actual ∧
        Believes c () covered actual) ∧
      (¬ S ((scene false).ontic.ExistsAt .c) → Best S none ∧ Withholds c () persists actual ∧
        Withholds c () covered actual) ∧
      (Believes c () persists actual → (persists actual ↔ live S actual))

end TruthCore.Logic.DetectorReturn
