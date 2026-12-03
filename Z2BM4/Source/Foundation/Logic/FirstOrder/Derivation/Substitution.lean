import Z2BM4.Source.Foundation.Logic.FirstOrder.Derivation.Quantifier
import Z2BM4.Source.Foundation.Logic.FirstOrder.Derivation.Substitution.Basic

/-!
# 推导的类型化统一替换

统一 free 替换已经下沉为标准 Hilbert 推导规则。本层只证明它与局部上下文的规范
蕴含编译交换，因此不再逐公理复制替换封闭性证明。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder

universe u v w

namespace Context

/-- free 替换与局部上下文的蕴含编译交换。 -/
theorem substituteFree_discharge {σ : Signature.{u, v, w}}
    {sourceFree targetFree : SortContext σ}
    (substitution :
      VariableSubstitution σ sourceFree [] targetFree)
    (Γ : Context σ sourceFree)
    (formula : OpenFormula σ sourceFree) :
    Formula.substituteFree substitution (discharge Γ formula) =
      discharge (Γ.substituteFree substitution)
        (formula.substituteFree substitution) := by
  induction Γ generalizing formula with
  | nil =>
      rfl
  | cons assumption rest ih =>
      simpa [discharge, Context.substituteFree,
        Formula.substituteFree, Substitution.free_map, Formula.substitute,
        Formula.substituteMapped] using
        ih (Formula.imp assumption formula)

end Context

namespace Derives

/-- 对结论和全部局部假设同步执行一次类型化统一 free 替换。 -/
theorem free_substitution {σ : Signature.{u, v, w}}
    {T : Theory σ} {sourceFree targetFree : SortContext σ}
    {Γ : Context σ sourceFree} {formula : OpenFormula σ sourceFree}
    (substitution :
      VariableSubstitution σ sourceFree [] targetFree)
    (hFormula : Derives T Γ formula) :
    Derives T (Γ.substituteFree substitution)
      (formula.substituteFree substitution) := by
  change Provable T
    (Context.discharge (Γ.substituteFree substitution)
      (formula.substituteFree substitution))
  rw [← Context.substituteFree_discharge]
  exact Provable.free_substitution substitution hFormula

/-- fresh 上下文中的公式可用 newest 变量引入对应存在式。 -/
theorem exists_intro_newest {σ : Signature.{u, v, w}}
    {T : Theory σ} {free : SortContext σ} {sort : σ.SortSymbol}
    {Γ : Context σ (sort :: free)}
    {body : OpenFormula σ (sort :: free)}
    (hBody : Derives T Γ body) :
    Derives T Γ
      ((body.existsFreeTop sort).weakenFree sort) := by
  have hInstance : Derives T Γ
      (((body.abstractFreeTop).weakenFree sort).instantiateTop
        (FreshVariable.newest sort)) := by
    simpa [FreshVariable.newest] using hBody
  have hExistential :=
    exists_intro (body := (body.abstractFreeTop).weakenFree sort)
      (FreshVariable.newest sort) hInstance
  simpa [Formula.existsFreeTop] using hExistential

end Derives

namespace Provable

end Provable

namespace Derives

end Derives
end FirstOrder
end Logic
end YesMetaZFC
