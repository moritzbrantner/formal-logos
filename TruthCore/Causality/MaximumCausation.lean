module

public import TruthCore.Causality.LocalSourceConfluence
public import TruthCore.Causality.RootPositiveIntellectWillControl
public import TruthCore.Causality.SpineRivalsRootEsse
public import TruthCore.Case.Catholicism.AncestralEsseAttributes

/-! Analyst comparison at esse. Attribution deferred. -/

@[expose] public section
namespace TruthCore.Causality.MaximumCausation
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Latin.Aquinas.DeEnte (ActualEsseCause)
open TruthCore.Case.Catholicism
open TruthCore.Causality.SourceForest (WeaklyConnected)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)
open TruthCore.Causality.SpineRivalsRootEsse (SomeMaximumLeavesBeingToAnother)
open TruthCore.Causality.RootPositiveIntellectWillControl (profile)

/-- All and only actual bearers. An edge is an actual distinct cause at
esse, even when there is also a longer path. No world or time parameter. -/
def graph {B P R : Type} (p : Profile B P R) :
    TruthCore.Logic.Regress.Graph {x // p.InAct x p.esse} :=
  ⟨fun y x => ActualEsseCause p y.val x.val⟩

/-- A maximum and a second bearer supply the same individual. Their
upstream paths cannot meet, even allowing paths of length zero. -/
def SeparateSuppliers {B P R : Type} (p : Profile B P R)
    (MoreIn : R → B → B → Prop) : Prop :=
  ∃ m c x : {b // p.InAct b p.esse},
    IsMaximumIn p.InAct MoreIn p.esse m.val ∧
    (graph p).edge m x ∧ (graph p).edge c x ∧
    ¬ Relation.Join (Relation.ReflTransGen (fun u v => (graph p).edge v u)) m c

namespace Control
abbrev Table := Profile TransferRole TransferRole Bool

/-- Only the causal assignments at esse vary. -/
def table (causes : TransferRole → TransferRole → Prop) : Table :=
  { profile with CausesIn := fun c x r => if r then profile.CausesIn c x r else causes c x }

def plural := table fun c x =>
  (c = .source ∧ x = .recipient) ∨ (c = .supporter ∧ (x = .recipient ∨ x = .producer))

def separate := table fun c x =>
  (c = .source ∧ x = .recipient) ∨ (c = .supporter ∧ x = .producer)

def relay := table fun c x =>
  (c = .source ∧ (x = .supporter ∨ x = .producer)) ∨ (c = .supporter ∧ x = .recipient)

def inverted := table fun c x => c = .supporter ∧ x ≠ .supporter

def excluded (p : Table) :=
  MaximumHasNoDistinctEsseCause p.InAct (transferMore true) p.CausesIn p.esse

def failure (p : Table) :=
  SomeMaximumLeavesBeingToAnother p.InAct (transferMore true) p.CausesIn p.esse ∧
  ¬ MaximumInBeingCausesAllBeingsReading p.InAct (transferMore true) p.CausesIn p.esse

/-- The same four roles, comparison and actuality assignments throughout.
Each failure has a third cause for a bearer missed by the maximum. -/
def Tests : Prop :=
  (excluded profile ∧ ActualEsseCauseComposes profile ∧ WeaklyConnected (graph profile) ∧
    LocalForksJoin (graph profile) ∧ IsMaximumIn profile.InAct (transferMore true) false .source ∧
    MaximumInBeingCausesAllBeingsReading profile.InAct (transferMore true) profile.CausesIn false) ∧
  (excluded plural ∧ ActualEsseCauseComposes plural ∧ WeaklyConnected (graph plural) ∧
    ¬ LocalForksJoin (graph plural) ∧ failure plural) ∧
  (excluded separate ∧ ActualEsseCauseComposes separate ∧ ¬ WeaklyConnected (graph separate) ∧
    LocalForksJoin (graph separate) ∧ failure separate) ∧
  (excluded relay ∧ ¬ ActualEsseCauseComposes relay ∧ WeaklyConnected (graph relay) ∧
    LocalForksJoin (graph relay) ∧ failure relay) ∧
  (¬ excluded inverted ∧ ActualEsseCauseComposes inverted ∧ WeaklyConnected (graph inverted) ∧
    LocalForksJoin (graph inverted) ∧ failure inverted)

end Control
end TruthCore.Causality.MaximumCausation
