import TruthCore.Ethics.PermissionRule

/-! The classical permission rule on Rowe's signature: what it needs to give
Rowe's permission constraint (analyst formulation; attribution deferred). -/

namespace TruthCore.Results.Ethics.PermissionRule
open TruthCore.English.Rowe TruthCore.Ethics.TrolleyRowe TruthCore.Ethics.PermissionRule

/-- The event-level classical rule, with the dependence bridge and the strict
outweighing bridge, gives Rowe's simplified permission constraint: the good drawn
from a permitted suffering is a cost of preventing it and strictly greater. -/
theorem classicalRuleYieldsPermissionConstraint (s : Sig) (F : ClassicalFrame s)
    (hR : ClassicalPermissionRule s F) (hD : DrawnGoodDependence s F)
    (hO : DrawnGoodOutweighs s F) : PermissionConstraintReading s := by
  sorry

/-- With the weaker outweighing-or-balancing bridge the same rule gives Rowe's
refined (balance-neutral) permission constraint. -/
theorem classicalRuleYieldsRefinedConstraint (s : Sig) (F : ClassicalFrame s)
    (BN : s.Outcome → s.Event → Prop)
    (hR : ClassicalPermissionRule s F) (hD : DrawnGoodDependence s F)
    (hO : DrawnGoodOutweighsOrBalances s F BN) :
    RefinedPermissionConstraintReading s BN := by
  sorry

/-- Strict outweighing gives outweighing-or-balancing, for any balance relation. -/
theorem outweighsGivesOrBalances (s : Sig) (F : ClassicalFrame s)
    (BN : s.Outcome → s.Event → Prop) (hO : DrawnGoodOutweighs s F) :
    DrawnGoodOutweighsOrBalances s F BN := by
  sorry

/-- The justifying rule (FOR_SAKE_2) gives the rule (FOR_SAKE_1). -/
theorem justifyingGivesRule (s : Sig) (F : ClassicalFrame s)
    (hJ : JustifyingPermissionRule s F) : ClassicalPermissionRule s F := by
  sorry

theorem controls : PermissionRuleControls := by
  sorry

end TruthCore.Results.Ethics.PermissionRule
