import Z2BM4.Source.ChallengeCompiler
import Z2BM4.Source.Foundation.Logic.FirstOrder.Derivation.Substitution.Semantics

namespace Item1ArithmeticRoot

open Item1ChallengeCompiler

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

variable {σ : Signature.{0,0,0}} (M : Structure.{0,0,0,0} σ)

namespace Order

variable {N S : σ.SortSymbol}

def underQuantifiers : Substitution σ [] [N,N] [N,N,S] [] :=
  .map (fun v => nomatch v) (fun v => match v with
    | .here => .bvar .here | .there .here => .bvar (.there .here))

def endpoints (y x : M.Carrier N) : Hilbert.Assignment M [] [N,N] :=
  (Env.empty.pushFree x).pushFree y

theorem endpoints_underQuantifiers (d : M.Carrier S) (x y : M.Carrier N) :
    (((Env.empty.pushBound d).pushBound x).pushBound y).pullback (underQuantifiers (S := S)) = endpoints M y x := by
  apply Env.ext
  · intro _ v; cases v
  · intro _ v
    cases v with
    | here => rfl
    | there v => cases v with
      | here => rfl
      | there v => cases v

end Order

end Item1ArithmeticRoot
