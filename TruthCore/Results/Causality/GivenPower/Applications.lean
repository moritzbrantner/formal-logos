module

public import TruthCore.Results.Causality.GivenPower.Solution

@[expose] public section
namespace TruthCore.Results.Causality.GivenPower
open TruthCore.Causality.GivenPower
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.SourceForest (WeaklyConnected)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Explanation.BorrowedExercise (Borrowed)
open TruthCore.Results.Explanation.BorrowedExercise (retained_iff)

variable {B P R E G S : Type} (p : Profile B P R)
    (m : Networks p E G S) (cap : Powers p E S)

/-- Diagnostic only. Where no contributor causes the holder's esse,
the power must be retained if LenderCause holds. -/
theorem withdrawalOfCause (hc : LenderCause p m cap) : Withdrawal p m := by
  intro x hx g hg hn
  have hb : ¬ Borrowed (m x) (cap x) ((m x).groups.effect g) := by
    intro borrowed
    obtain ⟨e, he, edge⟩ := hc x hx g hg borrowed
    exact hn e he edge
  obtain ⟨s, hs, _, off⟩ := (retained_iff _ _ _).mpr hb
  exact ⟨s, hs, off⟩

theorem underStability (stable : Stable p m cap) :
    LenderCause p m cap ↔ Withdrawal p m :=
  ⟨withdrawalOfCause p m cap, cause p m cap stable⟩

/-- This application leaves existence of a maximum open. -/
theorem causalScope (more : R → B → B → Prop)
    (supply : Supplied p m cap) (one : OneBearer p m cap)
    (stable : Stable p m cap) (withdraw : Withdrawal p m)
    (excluded : MaximumHasNoDistinctEsseCause p.InAct more p.CausesIn p.esse)
    (compose : ActualEsseCauseComposes p) (connected : WeaklyConnected (graph p)) :
    MaximumInBeingCausesAllBeingsReading p.InAct more p.CausesIn p.esse :=
  MaximumCausation.universal p more excluded compose connected
    (joining p m cap supply one (cause p m cap stable withdraw))

end TruthCore.Results.Causality.GivenPower
