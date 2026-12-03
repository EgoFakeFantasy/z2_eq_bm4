import Z2BM4.Source.Comprehension

namespace Item1TokenSource

namespace Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

open Item1Comprehension

variable {σ : Signature.{0,0,0}} {N S : σ.SortSymbol}

/-- This is the upstream set-induction sentence. Its two designated terms
are the zero constant and the successor of the innermost bound number. -/
def inductionSentence (m : Membership σ N S) (zero : FirstOrder.Term σ [S] [] N)
    (next : FirstOrder.Term σ [N,S] [] N) : Sentence σ :=
  .forallE S (.imp (.conj (m.atom zero (.bvar .here)) (.forallE N
    (.imp (m.atom (.bvar .here) (.bvar (.there .here))) (m.atom next (.bvar (.there .here))))))
    (.forallE N (m.atom (.bvar .here) (.bvar (.there .here)))))

end Source

end Item1TokenSource
