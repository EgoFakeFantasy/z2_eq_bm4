import Z2BM4.Source.Foundation.Logic.Semantics
import Z2BM4.Source.Foundation.Logic.Theory.Basic

/-!
# 闭句理论的 Tarski 语义

理论只包含闭句，因此模型满足和语义蕴涵不再携带任意变量环境。每个闭句都在唯一的
空环境中解释，这直接消除了理论层的大量环境无关性与闭合性桥接。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder

universe u v w x

namespace Formula

/-- 闭句在结构中为真。 -/
def TrueIn {σ : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} σ) (sentence : Sentence σ) : Prop :=
  satisfies (Env.empty (M := M)) sentence

end Formula

namespace Theory

/-- 结构满足理论中的全部闭句。 -/
def Models {σ : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} σ) (T : Theory σ) : Prop :=
  ∀ sentence, T sentence → sentence.TrueIn M

/-- 固定模型 universe 的闭句语义蕴涵。 -/
def SemanticallyEntails {σ : Signature.{u, v, w}}
    (T : Theory σ) (sentence : Sentence σ) : Prop :=
  ∀ M : Structure.{u, v, w, x} σ,
    Models M T → sentence.TrueIn M

end Theory
end FirstOrder
end Logic
end YesMetaZFC
