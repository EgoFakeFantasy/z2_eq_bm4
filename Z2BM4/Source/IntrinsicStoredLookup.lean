import Z2BM4.Source.IntrinsicStoredValue

namespace Item1IntrinsicStoredLookup

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var)

open Item1IntrinsicDescriptorHeap (NameSource Family Token Marker)

open Item1IntrinsicDeclarationHistory (Declares Directory)

open Item1IntrinsicGeometry (World)

open Item1IntrinsicStoredValue (Ref)

variable {I : Structure sig} {V : Nat} {src : NameSource I} {tab : Directory I} {w : World}

/-- The field indices index the actual token record. Both fields are already
placed at its column at the rows of their respective types. -/
structure Contents {tip n Y} (token : Ref (V := V) src tab w tip (Token n Y))
    (i : Nat) (f : Family I) : Prop where
  layout : token.value.caps = [Marker Y f,.base ⟨f.1,f.2 n⟩]
  keyAt : (token.value.child (a := Marker Y f) ⟨0,by rw [layout]; rfl⟩).col = i

/-- This lookup starts with an arbitrary public token of the current name.
Its hidden descriptor is compared as a function on all numbers. -/
theorem read {tip n Y i f} (token : Ref (V := V) src tab w tip (Token n Y))
    (declared : Declares tab i f) (name : Y = src.name (i+1)) : Contents token i f := by
  rcases token.valid.shape with receipt | ⟨g,shape⟩
  · exact (receipt i name).elim
  · let key : Var token.value.caps (Marker Y g) := ⟨0,by rw [shape]; rfl⟩
    have stored := (token.valid.child key).shape
    have pins : Y = src.name ((token.value.child key).col+1) := stored.1
    have sameCol := Nat.succ.inj (src.injective (pins.symm.trans name))
    have actual : Declares tab i g := sameCol ▸ stored.2
    obtain rfl := actual.unique declared
    exact ⟨shape,sameCol⟩

namespace Contents

variable {tip n Y i f} {token : Ref (V := V) src tab w tip (Token n Y)}

def key (c : Contents token i f) : Ref (V := V) src tab w token.col (Marker Y f) :=
  let v : Var token.value.caps (Marker Y f) := ⟨0,by rw [c.layout]; rfl⟩
  ⟨token.value.child v,token.valid.child v,token.valid.edge v⟩

def payload (c : Contents token i f) : Ref (V := V) src tab w token.col (.base ⟨f.1,f.2 n⟩) :=
  let v : Var token.value.caps (.base ⟨f.1,f.2 n⟩) := ⟨1,by rw [c.layout]; rfl⟩
  ⟨token.value.child v,token.valid.child v,token.valid.edge v⟩

end Contents

end Item1IntrinsicStoredLookup
