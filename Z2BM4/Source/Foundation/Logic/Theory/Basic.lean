import Z2BM4.Source.Foundation.Logic.Syntax

/-!
# 闭句理论

可信理论只由闭句组成。开放公式属于证明前端或 schema 接口，不再混入理论成员关系，
因此理论公理进入任意自由变量上下文时不需要额外的闭合性证明。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder

universe u v w

/-- 一阶理论是闭句上的外延谓词。 -/
abbrev Theory (σ : Signature.{u, v, w}) := Sentence σ → Prop

namespace Theory

/-- 空理论。 -/
def empty {σ : Signature.{u, v, w}} : Theory σ :=
  fun _ => False

/-- 向理论加入一条闭句公理。 -/
def insert {σ : Signature.{u, v, w}}
    (sentence : Sentence σ) (T : Theory σ) : Theory σ :=
  fun candidate => candidate = sentence ∨ T candidate

/-- 理论外延相等。 -/
@[ext] theorem ext {σ : Signature.{u, v, w}}
    {T U : Theory σ}
    (h : ∀ sentence, T sentence ↔ U sentence) : T = U := by
  funext sentence
  exact propext (h sentence)

end Theory
end FirstOrder
end Logic
end YesMetaZFC
