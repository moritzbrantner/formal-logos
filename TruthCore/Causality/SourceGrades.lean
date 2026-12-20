module

public import TruthCore.Causality.MaximumCausation
public import TruthCore.Causality.DeiFiliusAttributeField

/-! Analyst comparison of maximality and the possession of every
represented actuality. No new interpretation of the comparative. -/

@[expose] public section
namespace TruthCore.Causality.SourceGrades
open TruthCore.Case.Catholicism
open TruthCore.Causality.DeiFiliusAttributeField (IsCreatorOfAll ExcessInBeingIsExcessInAct)
open TruthCore.Causality.RootPositiveIntellectWillControl (profile)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (EsseCauseIsActualConcreteGround)
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.SourceForest (WeaklyConnected)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)
open TruthCore.Latin.Aquinas.SummaTheologiae

/-- Can the same acts and causes be ranked so that every strict superiority
at esse has a distinguishing act and no maximum has a distinct cause? -/
def Compatible {B R : Type} (act : B → R → Prop) (cause : B → B → R → Prop)
    (e : R) : Prop :=
  ∃ more, ExcessInBeingIsExcessInAct act more e ∧
    MaximumHasNoDistinctEsseCause act more cause e

def Criterion : Prop :=
  ∀ {B R : Type} (act : B → R → Prop) (cause : B → B → R → Prop) (e : R) (s : B),
    act s e → IsPerfect act s → IsCreatorOfAll act cause e s →
    (∀ c, c ≠ s → ¬ cause c s e) →
    (Compatible act cause e ↔ ∀ x, IsPerfect act x → x = s)

namespace Control
open TruthCore.Causality.SpineRivalsRootEsse.Control (ascent ascentMore)

/-- 0 causes the esse of each positive number. In the first table only
0 has the further actuality. In the second everyone has it. -/
def star (shared : Bool) : PrimaPars.Question3.Article4.Profile Nat Nat Bool where
  InAct := fun x r => r = false ∨ x = 0 ∨ shared = true
  CausesIn := fun c x r => r = false ∧ c = 0 ∧ x ≠ 0
  esse := false
  essenceOf := id
  esseOf := id
  essentialPrinciplesAloneSufficeForEsse := fun _ => False

def world : BruteFoundationBoundary.Profile Unit Nat :=
  { ascent with grounds := fun _ c x => (star true).CausesIn c x false }

def top (r : Bool) (y x : Nat) : Prop := r = false ∧ y = 0 ∧ x ≠ 0
def rising (r : Bool) (y x : Nat) : Prop := r = false ∧ ascentMore () y x

def Common (p : PrimaPars.Question3.Article4.Profile Nat Nat Bool) : Prop :=
  ActualRootExistsAt world () ∧ ExistingInActAt world.ontic p.InAct p.esse () ∧
  EsseCauseIsActualConcreteGround world () p.CausesIn p.esse ∧
  ActualEsseCauseComposes p ∧ WeaklyConnected (graph p) ∧ LocalForksJoin (graph p) ∧
  ActualityOnlyInsofarAsBeingReading p.InAct p.esse ∧
  PerfectionsOfEffectPreexistInCauseReading p.InAct p.CausesIn p.esse

def Tests : Prop :=
  Common (star false) ∧ Common (star true) ∧
  ExcessInBeingIsExcessInAct (star false).InAct top false ∧
  MaximumHasNoDistinctEsseCause (star false).InAct top (star false).CausesIn false ∧
  GradesToMaximumAtBeing (star false).InAct top false ∧
  ¬ Compatible (star true).InAct (star true).CausesIn false ∧
  MaximumHasNoDistinctEsseCause (star true).InAct rising (star true).CausesIn false ∧
  ¬ GradesToMaximumAtBeing (star true).InAct rising false ∧
  ¬ Compatible profile.InAct profile.CausesIn profile.esse
end Control
end TruthCore.Causality.SourceGrades
