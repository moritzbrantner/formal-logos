module

public import TruthCore.Causality.ReceiverLocalInfinity
@[expose] public section
namespace TruthCore.Results.Causality.ReceiverLocalInfinity.Controls
 theorem controls : TruthCore.Causality.ReceiverLocalInfinity.Control.Certificate := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x r hx hr
      cases x
      · exact Bool.noConfusion hx
      · exact Bool.noConfusion hr.1
    · intro h
      exact h true rfl
    · intro x hx
      exact ⟨false, hx, rfl⟩
    · intro x r hx hr
      cases x
      · exact False.elim (Bool.noConfusion hx)
      · exact False.elim (Bool.noConfusion hr.1)
    · intro x r hr
      rfl
    · intro x hx
      cases x
      · exact False.elim (hx rfl)
      · rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, false, (fun h => Bool.noConfusion h), ⟨rfl, rfl⟩, rfl,
        (fun h => Bool.noConfusion h)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _
      exact ⟨(), True.intro⟩
    · intro x r _ _
      cases x
      cases r
      rfl
    · intro _ _ _
      trivial
    · intro x hx
      exact False.elim (hx True.intro)
    · intro _ h
      exact h
    · intro h
      exact h
    · intro h
      exact h () () rfl True.intro True.intro
    · intro h
      exact h () rfl
end TruthCore.Results.Causality.ReceiverLocalInfinity.Controls
