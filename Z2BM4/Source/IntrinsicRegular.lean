import Z2BM4.Source.IntrinsicDescriptor

namespace Item1IntrinsicRegular

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Vars)

open Item1IntrinsicQuantified

open Item1IntrinsicDescriptor (Ordinary)

variable {I : Structure sig} {V d : Nat}

abbrev base : Tag I → Item1IntrinsicDescriptor.Tag I := Item1IntrinsicDescriptor.Tag.base

def Regular : {Γ : List (Tag I)} → {d : Nat} → Code I V Γ d → Prop
  | _,_,.call .. => True
  | _,_,.alloc (t := t) _ _ _ body next =>
    Ordinary (base t) ∧ (∀ p, Regular (body p)) ∧ Regular next

theorem Regular.rename {Γ Δ : List (Tag I)} {code : Code I V Γ d} (h : Regular code)
    (ren : Vars Δ Γ) : Regular (code.rename ren) := by
  induction code generalizing Δ with
  | call => trivial
  | alloc _ _ _ _ _ _ ih => exact ⟨h.1,h.2.1,ih h.2.2 _⟩

end Item1IntrinsicRegular
