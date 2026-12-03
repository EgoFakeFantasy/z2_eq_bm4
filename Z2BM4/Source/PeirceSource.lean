import Z2BM4.Source.Foundation.Logic.FirstOrder.Derivation.Core

namespace Item1PeirceSource

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

variable {σ : Signature.{0,0,0}}

variable {F : SortContext σ}

/-- The twenty propositional axiom constructors, including the primitives for the connectives. -/
def propositional {a : OpenFormula σ F} : HilbertBaseAxiom σ a → Bool
  | .forall_specialization .. | .forall_distribution .. | .vacuous_forall ..
  | .exists_introduction .. | .exists_elimination .. | .equality_reflexivity .. | .equality_substitution .. => false
  | _ => true

end Item1PeirceSource
