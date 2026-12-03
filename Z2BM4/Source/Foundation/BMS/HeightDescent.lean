import Z2BM4.Source.Foundation.BMS.SeedExpansion

/- Selected declarations from BMS-Well-Ordering-Lean and YesMetaZFC.
   See LICENSE and NOTICE in Z2BM4/Source/Foundation. -/
namespace YesMetaZFC.BMS.HeightDescent

set_option autoImplicit false

/-- 合法数组的当前行数，包含空数组与全零数组的零高度情形。 -/
def height_l (a : ValidArray) : Nat := trimHeight a.raw

/-- 合法数组的所有列恰有当前高度。 -/
theorem uniform_l (a : ValidArray) : UniformHeight (height_l a) a.raw := by
  rcases rectangular_iff_exists_uniformHeight.mp a.rectangular_eq with ⟨n, h⟩
  simpa only [height_l, a.trimmed_eq] using uniformHeight_trimZeroRows h

/-- 复制保持列长，裁剪只降低行数；任意展开指标均不增加高度。 -/
theorem expand_le_l (a : ValidArray) (i : Nat) :
    height_l (a.expand i) ≤ height_l a := by
  change trimHeight (trimZeroRows (expandRaw a.raw i)) ≤ height_l a
  rw [trimHeight_trimZeroRows]
  exact trimHeight_le_of_uniform (uniformHeight_expandRaw (uniform_l a))

/-- 严格一步边沿下降方向不增加当前高度。 -/
theorem step_le_l {a b : ValidArray} (h : Step a b) : height_l a ≤ height_l b := by
  rcases h.1 with ⟨i, rfl⟩
  exact expand_le_l b i

/-- 高一层 seed 展开得到的整个对角族，都已落在高度 `h` 以下。 -/
theorem diagonal_le_l (h n : Nat) : height_l (SeedExpansion.diagonal_l h n) ≤ h := by
  rw [height_l, SeedExpansion.raw_l, trimHeight_trimZeroRows]
  have h₀ : UniformHeight h ((List.range (n + 1)).map (fun i => List.replicate h i)) := by
    intro c h₀
    rcases List.mem_map.mp h₀ with ⟨i, _, rfl⟩
    simp
  simpa only [trimHeight, List.foldl_map, supportHeight_append_zero] using
    trimHeight_le_of_uniform h₀

end YesMetaZFC.BMS.HeightDescent
