import Z2BM4.Source.IntrinsicCode

namespace Item1IntrinsicMachine

open Item1IntrinsicCode

/-- Purely formal inequalities. This check can be made once for a call
before any address assignment is supplied. -/
def Below {T : Type} (row : T → Nat) (Γ : List T) (r : Nat) : Prop :=
  ∀ {a} (_ : Var Γ a), row a < r

end Item1IntrinsicMachine
