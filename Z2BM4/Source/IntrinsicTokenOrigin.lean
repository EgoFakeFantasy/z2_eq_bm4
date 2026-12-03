import Z2BM4.Source.IntrinsicDescriptorHeap

namespace Item1IntrinsicTokenOrigin

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicDescriptorHeap (NameSource)

open Item1IntrinsicQuantified (S)

variable {I : Structure sig}

/-- The namespace of receipts is disjoint from the positive names derived
from marker columns. In particular the name at index zero is available. -/
def External (source : NameSource I) (X : I.Carrier S) : Prop :=
  ∀ i, X ≠ source.name (i+1)

theorem externalZero (source : NameSource I) : External source (source.name 0) :=
  fun _ eq => Nat.noConfusion (source.injective eq)

end Item1IntrinsicTokenOrigin
