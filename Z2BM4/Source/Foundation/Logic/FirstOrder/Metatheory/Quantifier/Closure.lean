import Z2BM4.Source.Foundation.Logic.Syntax

/- Selected declarations from BMS-Well-Ordering-Lean and YesMetaZFC.
   See LICENSE and NOTICE in Z2BM4/Source/Foundation. -/
namespace YesMetaZFC

namespace Logic

namespace FirstOrder

namespace Metatheory

universe u v w

namespace Formula

/-- 按自由上下文的规范顺序关闭全部自由变量。 -/
def forall_close {σ : Signature.{u, v, w}}
    {free : SortContext σ} (body : OpenFormula σ free) : Sentence σ :=
  match free, body with
  | List.nil, body => body
  | List.cons sort _, body => forall_close (body.forallFreeTop sort)

@[simp]
theorem forall_close_cons {σ : Signature.{u, v, w}}
    {free : SortContext σ} (sort : σ.SortSymbol)
    (body : OpenFormula σ (sort :: free)) :
    forall_close body = forall_close (body.forallFreeTop sort) :=
  rfl

end Formula

end Metatheory

end FirstOrder

end Logic

end YesMetaZFC
