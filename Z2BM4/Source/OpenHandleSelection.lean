import Z2BM4.Source.Foundation.BMS.WellFoundedness

namespace Item1OpenHandleSelection

open YesMetaZFC.BMS StabilityFrame

/-- The specified handle is the direct parent in its type row and no higher
row of its use column selects a competing parent. Other columns may use
arbitrarily high rows. -/
structure CallableAt (a : GeneratedArray) (row use target : Nat) : Prop where
  inside : use < a.val.raw.length
  binding : parent row a.val.raw use = some target
  highest : ∀ k, row < k → parent k a.val.raw use = none

end Item1OpenHandleSelection
