import Z2BM4.Source.IntrinsicDescriptor

namespace Item1IntrinsicUnpack

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var)

open Item1IntrinsicDescriptor

open Item1IntrinsicQuantified (Ty kont)

variable {I : Structure sig} {V : Nat}

/-- An unpack consumes only these two operands after the private lookup.
The next program counter is fixed independently of their concrete addresses. -/
def forward {r} {a : Ty I r} (wide : r+2 ≤ V) :
    (signature I V).Label [.base (kont ⟨r,a⟩),.base ⟨r,a⟩] :=
  ⟨0, .call (by change r+1 ≤ V; omega) .newest () (.cons Var.newest.weaken .nil)⟩

end Item1IntrinsicUnpack
