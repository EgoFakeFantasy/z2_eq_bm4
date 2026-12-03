import Z2BM4.Source.IntrinsicQuantified

namespace Item1IntrinsicDescriptor

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicQuantified (N S Ty mem kont)

variable {I : Structure sig}

inductive Tag (I : Structure sig) where
  | base (t : Item1IntrinsicQuantified.Tag I)
  | marker (name : I.Carrier S) (r : Nat) (D : I.Carrier N → Ty I r)

def row : Tag I → Nat
  | .base t => t.1
  | .marker _ r _ => r+2

def Param : Tag I → Type
  | .base t => Item1IntrinsicQuantified.Param t
  | .marker .. => Empty

def args : (t : Tag I) → Param t → List (Tag I)
  | .base t,p => (Item1IntrinsicQuantified.args t p).map .base
  | .marker ..,p => nomatch p

/-- Only these base interfaces support ordinary closure allocation. -/
def Ordinary : Tag I → Prop
  | .marker .. | .base ⟨_,.mem ..⟩ => False
  | .base ⟨_,.bot⟩ | .base ⟨_,.eqv ..⟩ | .base ⟨_,.kont ..⟩
    | .base ⟨_,.proc ..⟩ | .base ⟨_,.all ..⟩ => True

/-- The type and saved captures of an initializer. A batch specifies these
before its bodies, so each body is checked in its own formal context. -/
structure Init (I : Structure sig) where
  target : Tag I
  caps : List (Tag I)
  grade : Nat

/-- The first initializer sees Γ. Every later initializer also sees the
records installed earlier in the same batch, at their declared types. -/
inductive Layout (I : Structure sig) (V g : Nat) : (n : Nat) → (Fin n → Init I) →
    List (Tag I) → List (Tag I) → Type where
  | nil {spec : Fin 0 → Init I} {Γ} : Layout I V g 0 spec Γ Γ
  | cons {n} {spec : Fin (n+1) → Init I} {Γ Δ}
      (fits : row (spec 0).target ≤ V) (kind : Ordinary (spec 0).target)
      (paid : (spec 0).grade ≤ g) (refs : Vars Γ (spec 0).caps)
      (tail : Layout I V g n (fun i => spec i.succ) ((spec 0).target::Γ) Δ) :
      Layout I V g (n+1) spec Γ Δ

inductive Code (I : Structure sig) (V : Nat) : List (Tag I) → Nat → Type where
  | call {Γ d t} (fits : row t ≤ V) (f : Var Γ t) (p : Param t) (xs : Vars Γ (args t p)) : Code I V Γ d
  | alloc {Γ Δ t d e} (grade : e ≤ d) (fits : row t ≤ V) (ordinary : Ordinary t) (refs : Vars Γ Δ)
      (body : (p : Param t) → Code I V (args t p ++ Δ) e) (next : Code I V (t::Γ) d) : Code I V Γ (d+1)
  | allocBatch {Γ Δ d g n} (grade : g ≤ d) (spec : Fin n → Init I)
      (layout : Layout I V g n spec Γ Δ)
      (body : (i : Fin n) → (p : Param (spec i).target) → Code I V (args (spec i).target p ++ (spec i).caps) (spec i).grade)
      (after : Code I V Δ g) : Code I V Γ (d+1)
  | fresh {Γ d} (r : Nat) (D : I.Carrier N → Ty I r) (fits : r+2 ≤ V)
      (next : (Y : I.Carrier S) → Code I V (.marker Y r D :: Γ) d) : Code I V Γ (d+1)
  | pack {Γ d Y r D} (fits : r+2 ≤ V) (n : I.Carrier N) (m : Var Γ (.marker Y r D))
      (v : Var Γ (.base ⟨r,D n⟩)) (next : Code I V (.base (mem n Y)::Γ) d) : Code I V Γ (d+1)
  | unpack {Γ d Y r D} (fits : r+2 ≤ V) (n : I.Carrier N) (m : Var Γ (.marker Y r D))
      (token : Var Γ (.base (mem n Y))) (k : Var Γ (.base (kont ⟨r,D n⟩))) : Code I V Γ d
  | first {Γ d} (Y : I.Carrier S)
      (branch : (y : I.Carrier N) → Code I V (.base (mem y Y)::Γ) d) : Code I V Γ (d+1)
  | next {Γ d Y} (R : I.Carrier N → I.Carrier N → Prop) (x : I.Carrier N)
      (token : Var Γ (.base (mem x Y)))
      (branch : (y : I.Carrier N) → R y x → Code I V (.base (mem y Y)::Γ) d) : Code I V Γ (d+1)

def signature (I : Structure sig) (V : Nat) : Item1IntrinsicCode.Signature where
  Ty := Tag I
  row := row
  Param := Param
  args := args
  Label Γ := Σ d, Code I V Γ d

end Item1IntrinsicDescriptor
