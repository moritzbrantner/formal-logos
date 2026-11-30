module

public import TruthCore.Logic.JustificationLogic

@[expose] public section

namespace TruthCore.Results.Logic.JustificationLogic

open TruthCore.Logic.JustificationLogic

/-- Minimal justification logic (#2054): the J_CS core laws relative to explicit
closure, the factive/nonfactive and introspection profile controls, the three
belief/evidence cases, and the boundary between formal evidence and thin F6. -/
theorem evidenceBoundary : Certificate :=
  ⟨coreLaws, profileControls, threeCases, f6Boundary⟩

end TruthCore.Results.Logic.JustificationLogic
