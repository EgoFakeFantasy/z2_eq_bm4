import Z2BM4.Source.Foundation.BMS.ExpansionOrder

/- Selected declarations from BMS-Well-Ordering-Lean and YesMetaZFC.
   See LICENSE and NOTICE in Z2BM4/Source/Foundation. -/
namespace YesMetaZFC.BMS.SeedExpansion

private def columns (h n : Nat) : BMSArray :=
  (List.range (n + 1)).map (fun i => List.replicate h i ++ [0])

private theorem rectangular_columns (h n : Nat) :
    rectangular (columns h n) = true := by
  apply rectangular_iff_exists_uniformHeight.mpr
  refine ⟨h + 1, ?_⟩
  intro c hc
  rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
  simp

/-- 由 `0,…,n` 的常值列及原裁剪操作构成的真实有限数组。 -/
def diagonal_l (h n : Nat) : ValidArray where
  raw := trimZeroRows (columns h n)
  rectangular_eq := rectangular_trimZeroRows (rectangular_columns h n)
  trimmed_eq := trimZeroRows_idempotent _

/-- 对角数组的原始列表规格；最下面附加的零行会被裁剪。 -/
theorem raw_l (h n : Nat) :
    (diagonal_l h n).raw = trimZeroRows
      ((List.range (n + 1)).map (fun i => List.replicate h i ++ [0])) := rfl

/-- 参数 `n` 对应 `n+1` 列，包括 `n=0` 时唯一的全零列。 -/
theorem length_l (h n : Nat) : (diagonal_l h n).raw.length = n + 1 := by
  simp [raw_l, length_trimZeroRows]

private theorem copy_column (h i : Nat) :
    copyBlock (seed (h + 1)) [List.replicate (h + 1) 0] h 0 i
      (List.replicate (h + 1) 1) = [List.replicate h i ++ [0]] := by
  simp only [copyBlock, List.head?_cons, Option.getD_some, List.mapIdx_singleton]
  apply congrArg (fun c : List Nat => [c])
  apply List.ext_getElem?
  intro r
  simp only [List.getElem?_mapIdx, List.getElem?_replicate]
  by_cases h₁ : r < h
  · have h₂ : r < h + 1 := by omega
    simp [ascending, h₁, h₂]
  · by_cases h₂ : r = h
    · subst r
      simp [ascending]
    · have h₃ : ¬ r < h + 1 := by omega
      simp [ascending, h₁, h₃]

/-- 裁剪前，每个复制块就是常值列后附加一个零。 -/
theorem raw_expand_l (h n : Nat) :
    expandRaw (seed (h + 1)) n =
      (List.range (n + 1)).map (fun i => List.replicate h i ++ [0]) := by
  have h₀ : maximalParentRow
      [List.replicate (h + 1) 0, List.replicate (h + 1) 1] = some h := by
    simpa [seed] using maximalParentRow_seed_succ h
  have h₁ : parent h
      [List.replicate (h + 1) 0, List.replicate (h + 1) 1] 1 = some 0 := by
    simpa [seed] using parent_seed_one_of_lt (Nat.lt_succ_self h)
  have h₂ (i : Nat) : copyBlock
      [List.replicate (h + 1) 0, List.replicate (h + 1) 1]
      [List.replicate (h + 1) 0] h 0 i (List.replicate (h + 1) 1) =
        [List.replicate h i ++ [0]] := by
    simpa [seed] using copy_column h i
  simp [expandRaw, seed, h₀, h₁, slice, h₂, ← List.map_eq_flatMap]

/-- 高一行 seed 的任意索引展开，等于明确给出的对角数组。 -/
theorem expand_l (h n : Nat) :
    (validSeed (h + 1)).expand n = diagonal_l h n := by
  apply ValidArray.ext
  simpa only [ValidArray.raw_expand, raw_validSeed, BMS.expand, raw_l] using
    congrArg trimZeroRows (raw_expand_l h n)

end YesMetaZFC.BMS.SeedExpansion
