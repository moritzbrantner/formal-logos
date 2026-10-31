import TruthCore.Models.NecessaryConcreteUnderivedControls

namespace TruthCore.Results.Causality.NecessaryConcreteUnderivedControls
open TruthCore.Models.NecessaryConcreteUnderivedControls

/-- The modal-union hypothesis cannot be deleted from the composed route's
nonlogical premises, even though a necessary concrete individual already exists. -/
theorem unionOmission : UnionOmission := by
  exact TruthCore.Models.NecessaryConcreteUnderivedControls.unionOmission

/-- The no-contingent-support hypothesis cannot be deleted even with actual
contingent dependence and a well-founded necessary-concrete modal union. -/
theorem contingentSupportOmission : ContingentSupportOmission := by
  exact TruthCore.Models.NecessaryConcreteUnderivedControls.contingentSupportOmission

end TruthCore.Results.Causality.NecessaryConcreteUnderivedControls
