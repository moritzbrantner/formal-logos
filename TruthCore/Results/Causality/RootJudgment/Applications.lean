module

public import TruthCore.Results.Causality.RootJudgment.Solution
public import TruthCore.Results.Causality.PerfectionReturn.Solution
public import TruthCore.Results.Explanation.ProducerTransfer.Applications

/-! Local assignment check for #143. Does adding source credit for skill
at the recipient rescue the description on the secondary-only table?
Keep the producer's rank, skill and causal work fixed. -/
@[expose] public section

namespace TruthCore.Results.Causality.RootJudgment.Applications
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge (EsseCauseIsActualConcreteGround)
open TruthCore.Causality.WholeRosterFoundation (WholeRosterNotTrapped)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.ComponentDependence (DependentComponents)
open TruthCore.Alternatives.NameApplicationTransfer (FullDescriptorExists)
open TruthCore.Causality.RootJudgment
open TruthCore.Causality.PerfectionReturn.Control (table)
open TruthCore.Causality.RootPositiveIntellectWillControl (component)
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results.Explanation.ProducerTransfer (namingScope)

-- Both readings retain every old edge. The repair adds the source's
-- skill credit at both lower ranks, keeping all comparisons fixed.
def trial (repair : Bool) : GradesFrame Unit TransferRole Unit Bool :=
  if repair then
    { table false with
      CausesIn := fun c x r =>
        transferCause false c x r ∨
        (c = .source ∧ (x = .supporter ∨ x = .recipient) ∧ r = true) }
  else table false

def scene : Profile Unit TransferRole where
  ontic := ⟨⟨fun _ _ => True⟩, fun _ _ => True, fun _ c x => transferCause false c x false⟩
  concrete := fun _ => True
  grounds := fun _ c x => transferCause false c x false

-- Every attribution respecting this skill order faces the same obstacle.
theorem producer (C : TransferRole → TransferRole → Bool → Prop)
    (rank : CauseOfQualityInAnotherIsMoreSuchReading C (transferMore false)) :
    ¬ C .source .producer true :=
  fun h => (by decide : ¬ transferMore false true .source .producer)
    (rank _ _ _ (by decide) h)

/-- The ten other inputs of 5cfae543 with the same component, actual
root and comparisons. Every name meets the rule, including the empty
one. Only the skill attribution to the recipient and supporter varies. -/
theorem application (em : ExcludedMiddle) (repair : Bool) :
    let G := trial repair
    InhabitedConcreteAt scene.ontic scene.concrete () ∧ WholeRosterNotTrapped scene () ∧
    ExcludedMiddle ∧
    MaximumInGenusCausesAllInGenusReading G.InAct G.MoreIn G.CausesIn ∧
    ExistingInActAt scene.ontic G.InAct G.esse () ∧
    EsseCauseIsActualConcreteGround scene () G.CausesIn G.esse ∧
    GradesToMaximumAtBeing G.InAct G.MoreIn G.esse ∧
    ActualityOnlyInsofarAsBeingReading G.InAct G.esse ∧
    DependentComponents G component ∧
    (∀ name, GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse component name) ∧
    ActualRoot scene () .source ∧
    CauseOfQualityInAnotherIsMoreSuchReading G.CausesIn G.MoreIn ∧
    (G.CausesIn .source .recipient true ↔ repair = true) ∧
    (G.CausesIn .source .supporter true ↔ repair = true) ∧
    (repair = true → ∀ x r, x ≠ .source → ¬ G.CausesIn .source x r →
      x = .producer ∧ r = true) ∧
    G.CausesIn .producer .recipient true ∧
    ¬ UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse ∧
    ¬ FullDescriptorExists G.InAct G.MoreIn G.CausesIn G.esse component ∧
    Denial (fun _ : TransferRole => False) := by
  let G := trial repair
  obtain ⟨gen, rank, _, _, top, all, no, _, prod⟩ := (PerfectionReturn.checks.1 false).1
  have act : G.InAct = transferAct := by cases repair <;> rfl
  have more : G.MoreIn = transferMore false := by cases repair <;> rfl
  have esse : G.esse = false := by cases repair <;> rfl
  have old : ∀ c x r, transferCause false c x r → G.CausesIn c x r := by
    intro c x r h
    cases repair
    · exact h
    · exact Or.inl h
  have same : ∀ c x, G.CausesIn c x false → transferCause false c x false := by
    intro c x h
    cases repair
    · exact h
    · exact h.elim id fun edge => by cases edge.2.2
  have ordered : CauseOfQualityInAnotherIsMoreSuchReading G.CausesIn (transferMore false) := by
    intro c x r ne h
    cases repair
    · exact rank c x r ne h
    · rcases h with h | ⟨rfl, h, rfl⟩
      · exact rank c x r ne h
      · rcases h with rfl | rfl <;> decide
  have root : ActualRoot scene () .source := by
    refine ⟨⟨trivial,trivial⟩, fun c h => ?_⟩
    by_cases eq : c = .source
    · subst c
      exact (by decide : ¬ transferCause false .source .source false) h.2.2
    · exact no c eq h.2.2
  have every : CausesAllInGenus transferAct G.CausesIn false .source :=
    fun x ne a => old _ _ _ (all _ ne a)
  have miss := producer G.CausesIn ordered
  have none : ¬ FullDescriptorExists transferAct (transferMore false) G.CausesIn false component := by
    rintro ⟨x, _, _, h, _, uniq⟩
    have e := uniq .source top
    subst x
    exact miss (h .producer true (by decide) trivial)
  have dep : DependentComponents G component := by
    intro p x part _
    obtain ⟨rfl,rfl⟩ := part
    exact ⟨.source, by decide, esse.symm ▸ every .supporter (by decide) trivial⟩
  refine ⟨⟨.source,trivial,trivial⟩, RootSupplyInterface.wholeRosterOfActualRootExists
    scene () ⟨.source,root⟩, em, ?_, ?_, ?_, ?_, ?_, dep, ?_, root, ?_, ?_, ?_, ?_,
    old _ _ _ prod, ?_, ?_, fun ⟨_,h⟩ => h⟩
  · rw [act,more]
    exact fun r m h x ne a => old _ _ _ (gen r m h x ne a)
  · rw [act,esse]
    exact fun _ _ => trivial
  · rw [esse]
    exact fun c x _ _ h => ⟨trivial,trivial,same c x h⟩
  · rw [act,more,esse]
    exact fun _ => ⟨.source,top⟩
  · rw [act,esse]
    exact fun _ _ _ => trivial
  · intro name
    cases repair
    · exact (namingScope name).2
    · exact fun m t a h r u => (none ⟨m,t,a,h,r,u⟩).elim
  · rw [more]
    exact ordered
  · cases repair
    · exact iff_of_false (by decide : ¬ transferCause false .source .recipient true) (by decide)
    · exact iff_of_true (Or.inr ⟨rfl,Or.inr rfl,rfl⟩) rfl
  · cases repair
    · exact iff_of_false (by decide : ¬ transferCause false .source .supporter true) (by decide)
    · exact iff_of_true (Or.inr ⟨rfl,Or.inl rfl,rfl⟩) rfl
  · rintro rfl x r ne absent
    cases r
    · exact (absent (every x ne trivial)).elim
    · cases x with
      | source => exact (ne rfl).elim
      | producer => exact ⟨rfl,rfl⟩
      | supporter => exact (absent (Or.inr ⟨rfl,Or.inl rfl,rfl⟩)).elim
      | recipient => exact (absent (Or.inr ⟨rfl,Or.inr rfl,rfl⟩)).elim
  · rw [act,esse]
    exact fun tr => miss (tr .source every .producer true (by decide)
      (every .producer (by decide) trivial) trivial)
  · rw [act,more,esse]
    exact none

end TruthCore.Results.Causality.RootJudgment.Applications
