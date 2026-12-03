import Z2BM4.Source.Foundation.BMS.WellFoundedness

namespace Item1OpenEqualityRouting

open YesMetaZFC.BMS StabilityFrame

/-- The matrix after exactly `i` zero expansions from the given entry. -/
def position (B : GeneratedArray) (i : Nat) : GeneratedArray :=
  ⟨zeroIterate i B.val,by
    induction i with
    | zero => exact B.property
    | succ i ih => rw [zeroIterate_succ_eq_expand]; exact .expand ih 0⟩

end Item1OpenEqualityRouting
