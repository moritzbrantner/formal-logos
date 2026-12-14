module

public import TruthCore.Causality.WholeDescription
public import TruthCore.Modal.ModalOntologicalCase

/-! Apply the open naming bridge to the necessary root itself.
Analyst reconstruction for #143. Attribution deferred. -/
@[expose] public section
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
  obtain ⟨n, root, existsThere, _, names, _⟩ := h
  exact ⟨n, (names σ.IsGod).mp name, root.1.1, root.1.2, existsThere⟩

theorem simple {W V T R : Type} (σ : Signature) (m : Profile W σ.Being) (w : W)
    (G : GradesFrame V σ.Being T R) (ComponentOf : σ.Being → σ.Being → Prop)
    (Composite : σ.Being → Prop)
    (h : Boundary m w G ComponentOf)
    (name : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse
      ComponentOf σ.IsGod)
    (cause : CompositeHasAUnitingCauseReading Composite G.CausesIn G.esse)
    (one : GodIsOne σ.IsGod) :
    GodIsSimple σ.IsGod Composite := by
  obtain ⟨n, _, _, _, names, classification⟩ := h
  have named := (names σ.IsGod).mp name
  have simpleRoot := ((classification Composite).mp cause).1
  intro g hg
  exact (one n named g hg).symm ▸ simpleRoot

end TruthCore.Results.Causality.WholeDescription.Identification
