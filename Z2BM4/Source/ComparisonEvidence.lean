import Z2BM4.Source.Foundation.Logic.Syntax

namespace Item1ComparisonEvidence

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

variable {σ : Signature.{0,0,0}}

/-- Only tagged numerical sorts can be quantified. Other symbols in the
ambient language may still represent an impredicative set or the oracle. -/
def Supported (numerical : σ.SortSymbol → Prop) (ordinary : σ.RelSymbol → Prop)
    {B F} : Formula σ B F → Prop
  | .truth | .falsum => True
  | .rel r _ => ordinary r
  | .equal (sort := s) _ _ => numerical s
  | .neg a => Supported numerical ordinary a
  | .imp a b | .iff a b | .conj a b | .disj a b =>
    Supported numerical ordinary a ∧ Supported numerical ordinary b
  | .forallE s a | .existsE s a => numerical s ∧ Supported numerical ordinary a

end Item1ComparisonEvidence
