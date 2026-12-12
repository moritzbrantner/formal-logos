module

public import TruthCore.Results.Causality.SupplierEvidence.Solution
public import TruthCore.Results.Causality.DirectRootSupply.Solution

@[expose] public section
namespace TruthCore.Results.Causality.SupplierEvidence
open TruthCore.Causality.SupplierEvidence
open TruthCore.Causality.JointSuppliers (Node)
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.SourceForest (WeaklyConnected WellFoundedEdges)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism

/-- A sufficient way to check locality for the readings at a fixed target.
Each node's value is fixed by its own setting and the values at its parents.
All parents here must be suppliers on the very graph at esse. -/
theorem localOfParents {B P R I V : Type} (p : PrimaPars.Question3.Article4.Profile B P R)
    (read : Readout p I V) (wf : WellFoundedEdges (graph p))
    (step : ∀ x y (s t : Node p → I), s y = t y →
      (∀ k, (graph p).edge k y → read x k s = read x k t) → read x y s = read x y t) :
    LocalOutputs p read := by
  intro x y hy
  clear hy
  unfold WellFoundedEdges at wf
  induction y using wf.induction with
  | h y ih =>
    intro s t agree
    apply step x y s t (agree Relation.ReflTransGen.refl)
    intro k edge
    exact ih k edge s t (fun _ path => agree (Relation.ReflTransGen.tail path edge))

open TruthCore.Causality.SupplierEvidence.Control
open TruthCore.Causality.JointSuppliers.Control (a)
open TruthCore.Causality.MaximumCausation.Control (plural)

open TruthCore.Causality.RootPositiveIntellectWillControl (profile)

/-- Test every fork on both profiles. Everybody reads S's setting directly.
Both reports contain exactly the matches under full coverage.
This reading violates locality on the plural graph. -/
theorem sharedSignal :
    let read : Readout plural Bool Bool := fun _ _ s => s a
    let all : Register plural Bool := fun _ _ _ => Set.univ
    let seen : Register plural Bool := fun _ _ _ => diagonal
    (LocalOutputs profile read ∧ Coverage profile read all seen ∧ MissingPairs profile all seen) ∧
    (¬ LocalOutputs plural read ∧ Coverage plural read all seen ∧ MissingPairs plural all seen) := by
  intro read all seen
  have observed : visible Set.univ (fun s : Node plural → Bool => s a)
      (fun s => s a) = diagonal := by
    apply Set.ext
    intro u
    constructor
    · rintro ⟨⟨s, rfl⟩, _⟩
      exact rfl
    · intro h
      exact ⟨⟨fun _ => u.1, Prod.ext rfl h⟩, trivial⟩
  have cover : Coverage plural read all seen := fun _ _ _ _ _ _ => observed
  have missing : MissingPairs plural all seen := fun _ _ _ _ _ _ => unfilteredGap
  refine ⟨⟨?_, fun _ _ _ _ _ _ => observed, fun _ _ _ _ _ _ => unfilteredGap⟩,
    ⟨fun h => comparison.2.1.2.2.1 (joining plural read all seen h cover missing),
      cover, missing⟩⟩
  intro x y _ s t agree
  refine agree (x := a) ?_
  by_cases eq : y = a
  · subst y
    exact Relation.ReflTransGen.refl
  · have ne : y.val ≠ a.val := fun h => eq (Subtype.ext h)
    exact Relation.ReflTransGen.single (r := (graph profile).edge)
      ⟨ne.symm, trivial, trivial, .inl ⟨rfl, ne⟩⟩

open TruthCore.Causality.DirectRootSupply
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Case.Catholicism.AncestralEsseAttributes (profileOf)
open TruthCore.Logic (ExcludedMiddle)

/-- Only the causal scope premise is supplied here. The other assumptions
of the mediated argument, including a necessary actual root, remain. -/
theorem viaReports {W B V T R P I O : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (essenceOf esseOf : B → P) (suff : B → Prop)
    (read : Readout (profileOf G essenceOf esseOf suff) I O)
    (keep seen : Register (profileOf G essenceOf esseOf suff) O)
    (hLocal : LocalOutputs (profileOf G essenceOf esseOf suff) read)
    (hCover : Coverage (profileOf G essenceOf esseOf suff) read keep seen)
    (hMissing : MissingPairs (profileOf G essenceOf esseOf suff) keep seen)
    (excluded : MaximumHasNoDistinctEsseCause G.InAct G.MoreIn G.CausesIn G.esse)
    (compose : ActualEsseCauseComposes (profileOf G essenceOf esseOf suff))
    (connected : WeaklyConnected (graph (profileOf G essenceOf esseOf suff)))
    (ComponentOf : B → B → Prop) (IsGod : B → Prop)
    (hRoot : NecessaryActualRootAt m w) (hEM : ExcludedMiddle)
    (hPrior : SimplyPriorIsActualConcreteGround m w G.PriorSimply)
    (hExisting : ExistingInActAt m.ontic G.InAct G.esse w)
    (hEsse : EsseCauseHasPath m w G)
    (hApproach : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (hTransfer : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf G.PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse
      ComponentOf IsGod) :
    GodExists IsGod :=
  DirectRootSupply.godExists m w G ComponentOf IsGod hRoot hEM hPrior
    (MaximumCausation.universal _ G.MoreIn excluded compose connected
      (joining _ read keep seen hLocal hCover hMissing))
    hExisting hEsse hApproach hBeing hTransfer hNoComponent hFull

end TruthCore.Results.Causality.SupplierEvidence
