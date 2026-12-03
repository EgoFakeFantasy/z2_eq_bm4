import Z2BM4.Source.Comprehension

namespace Item1Extensionality

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

open Item1Comprehension

variable {σ : Signature.{0,0,0}} {N S : σ.SortSymbol}

/-- The arithmetic signature may have other numerical function and relation
symbols. Membership is the only relation taking a set as an argument. -/
structure Language (σ : Signature.{0,0,0}) (N S : σ.SortSymbol) extends Membership σ N S where
  distinct : N ≠ S
  functions (f : σ.FuncSymbol) : S ∉ σ.funcDomain f
  relations (r : σ.RelSymbol) : r ≠ rel → S ∉ σ.relDomain r

variable [DecidableEq σ.SortSymbol] [DecidableEq σ.RelSymbol]

/-- The object-theory extensionality axiom, with both set quantifiers. -/
def extensionality (L : Language σ N S) {F : SortContext σ} : OpenFormula σ F :=
  .forallE S (.forallE S (.imp (.forallE N (.iff
    (L.atom (.bvar .here) (.bvar (.there (.there .here))))
    (L.atom (.bvar .here) (.bvar (.there .here)))))
    (.equal (.bvar (.there .here)) (.bvar .here))))

end Item1Extensionality
