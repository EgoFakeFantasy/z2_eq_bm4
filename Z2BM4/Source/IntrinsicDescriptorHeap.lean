import Z2BM4.Source.IntrinsicDescriptor

namespace Item1IntrinsicDescriptorHeap

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicDescriptor (Tag)

open Item1IntrinsicQuantified (N S Ty mem)

variable {I : Structure sig}

abbrev Family (I : Structure sig) := (r : Nat) × (I.Carrier N → Ty I r)

abbrev Marker (Y : I.Carrier S) (f : Family I) := Tag.marker Y f.1 f.2

abbrev Token (n : I.Carrier N) (Y : I.Carrier S) := Tag.base (mem n Y)

/-- An injective supply of public names suffices for every finite heap layout. -/
structure NameSource (I : Structure sig) where
  name : Nat → I.Carrier S
  injective : ∀ {i j}, name i = name j → i=j

/-- The ordinary full model admits a name supply using its singleton subsets. -/
def fullSupply : NameSource fullModel where
  name n := fun i => i=n
  injective := by
    intro i j eq
    exact (congrFun eq i).mp rfl

end Item1IntrinsicDescriptorHeap
