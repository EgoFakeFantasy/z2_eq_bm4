import Z2BM4.Source.Foundation.Logic.FirstOrder.Context.Basic
import Z2BM4.Source.Foundation.Logic.Theory

/-!
# 一阶局部上下文语义

本模块在纯语法上下文上定义逐式满足关系。只需要上下文列表的证明模块应直接导入
`Logic.FirstOrder.Context.Basic`。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder

universe u v w x

namespace Context

/-- 环境满足上下文中的每一个开放公式。 -/
def Satisfied {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ} {free : SortContext σ}
    (env : Env M [] free) (context : Context σ free) : Prop :=
  ∀ formula, formula ∈ context → Formula.satisfies env formula

end Context
end FirstOrder
end Logic
end YesMetaZFC
