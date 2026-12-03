import Z2BM4.Source.Foundation.Logic.FirstOrder.Derivation.Core
import Z2BM4.Source.Foundation.Logic.Semantics

namespace Item1ChallengeCompiler

namespace Hilbert

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

abbrev Assignment {σ : Signature.{0,0,0}} (M : Structure.{0,0,0,0} σ) (B F : SortContext σ) :=
  YesMetaZFC.Logic.FirstOrder.Env M B F

variable {σ : Signature.{0,0,0}}

/-- Only the nonlogical axioms occurring in this particular tree need
certificates, even when the underlying theory has an infinite scheme. -/
def occurs {T : Theory σ} (s : Sentence σ) : {F : SortContext σ} → {a : OpenFormula σ F} →
    HilbertDerivation T F a → Prop
  | _,_,.logical_axiom _ => False
  | _,_,.theory_axiom (sentence := u) _ => s = u
  | _,_,.modus_ponens a b => occurs s a ∨ occurs s b
  | _,_,.forall_generalization p | _,_,.free_substitution _ p | _,_,.free_strengthening p => occurs s p

end Hilbert

end Item1ChallengeCompiler
