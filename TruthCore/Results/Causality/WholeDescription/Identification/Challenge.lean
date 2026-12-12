import TruthCore.Causality.WholeDescription
import TruthCore.Modal.ModalOntologicalCase

/-! Apply the open naming bridge to the necessary root itself.
Analyst reconstruction for #143. Attribution deferred. -/
namespace TruthCore.Results.Causality.WholeDescription.Identification
open TruthCore.Causality.WholeDescription (Boundary)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Modal.ModalOntologicalCase (NecessaryGodConcreteAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism

theorem necessary {W V T R : Type} (σ : Signature) (m : Profile W σ.Being) (w : W)
    (G : GradesFrame V σ.Being T R) (ComponentOf : σ.Being → σ.Being → Prop)
    (h : Boundary m w G ComponentOf)
    (name : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse
      ComponentOf σ.IsGod) :
    NecessaryGodConcreteAt σ m w := by
  sorry

theorem simple {W V T R : Type} (σ : Signature) (m : Profile W σ.Being) (w : W)
    (G : GradesFrame V σ.Being T R) (ComponentOf : σ.Being → σ.Being → Prop)
    (Composite : σ.Being → Prop)
    (h : Boundary m w G ComponentOf)
    (name : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse
      ComponentOf σ.IsGod)
    (cause : CompositeHasAUnitingCauseReading Composite G.CausesIn G.esse)
    (one : GodIsOne σ.IsGod) :
    GodIsSimple σ.IsGod Composite := by
  sorry

end TruthCore.Results.Causality.WholeDescription.Identification
