import Z2BM4.Source.Foundation.BMS.Reference

/- Selected declarations from BMS-Well-Ordering-Lean and YesMetaZFC.
   See LICENSE and NOTICE in Z2BM4/Source/Foundation. -/
namespace YesMetaZFC

namespace BMS

/-- 纸面“array”的最低要求：所有列等高。 -/
structure RectangularArray where
  raw : BMSArray
  rectangular_eq : rectangular raw = true
deriving Repr

/-- BM4 闭包中采用的规范数组：矩形且已删除底部全零行。 -/
structure ValidArray extends RectangularArray where
  trimmed_eq : trimZeroRows raw = raw
deriving Repr

namespace RectangularArray

@[ext]
theorem ext {left right : RectangularArray} (hRaw : left.raw = right.raw) :
    left = right := by
  cases left
  cases right
  simp_all

end RectangularArray

namespace ValidArray

@[ext]
theorem ext {left right : ValidArray} (hRaw : left.raw = right.raw) :
    left = right := by
  cases left with
  | mk leftRectangular leftTrimmed =>
      cases right with
      | mk rightRectangular rightTrimmed =>
          have hRectangular : leftRectangular = rightRectangular :=
            RectangularArray.ext hRaw
          subst rightRectangular
          rfl

theorem normalized_eq (array : ValidArray) : normalized array.raw = true := by
  simp [normalized, array.rectangular_eq, array.trimmed_eq]

end ValidArray

end BMS

end YesMetaZFC
