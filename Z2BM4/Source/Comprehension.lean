import Z2BM4.Source.Foundation.Logic.Syntax

namespace Item1Comprehension

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

universe u v w

variable {σ : Signature.{u,v,w}} {N S : σ.SortSymbol} {Δ : SortContext σ}

/-- The binary membership symbol of the two-sorted signature. -/
structure Membership (σ : Signature.{u,v,w}) (N S : σ.SortSymbol) where
  rel : σ.RelSymbol
  arity : σ.relDomain rel = [N,S]

def Membership.atom (m : Membership σ N S) {B F : SortContext σ}
    (x : Term σ B F N) (s : Term σ B F S) : Formula σ B F :=
  .rel m.rel (m.arity.symm ▸ Arguments.cons x (.cons s .nil))

private def bindings (N S : σ.SortSymbol) (Δ : SortContext σ) :
    Substitution σ [] (N :: Δ) [N,S] Δ :=
  .map (fun v => nomatch v) (fun v => match v with
    | .here => .bvar .here
    | .there v => .fvar v)

/-- The bound-variable form used by SecondOrderArithmetic.comprehension_m. -/
def comprehension (m : Membership σ N S) (φ : OpenFormula σ (N :: Δ)) : OpenFormula σ Δ :=
  .existsE S (.forallE N (.iff (m.atom (.bvar .here) (.bvar (.there .here)))
    (φ.substitute (bindings N S Δ))))

end Item1Comprehension
