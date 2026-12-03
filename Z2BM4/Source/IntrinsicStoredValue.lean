import Z2BM4.Source.IntrinsicDeclarationHistory
import Z2BM4.Source.IntrinsicGeometry
import Z2BM4.Source.IntrinsicRenamedHeap
import Z2BM4.Source.IntrinsicTokenOrigin

namespace Item1IntrinsicStoredValue

open YesMetaZFC.BMS YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var)

open Item1IntrinsicDescriptor (Tag row Param args signature)

open Item1IntrinsicDescriptorHeap (NameSource Family Marker)

open Item1IntrinsicDeclarationHistory (Directory Declares Ordered renameFamily)

open Item1IntrinsicGeometry (World)

open Item1IntrinsicTokenOrigin (External)

open Item1IntrinsicCopyNames (Renaming copyNames)

open Item1RankedReference (copyColumn)

inductive Value (I : Structure sig) (V : Nat) : Tag I → Type where
  | record {t} (col address : Nat) (caps : List (Tag I)) (children : ∀ {a}, Var caps a → Value I V a)
      (grade : Nat) (body : (p : Param t) → (signature I V).Label (args t p ++ caps))
      (funded : ∀ p, (body p).1 ≤ grade) : Value I V t

namespace Value

variable {I : Structure sig} {V : Nat} {t : Tag I}

def col : Value I V t → Nat | .record i _ _ _ _ _ _ => i

def address : Value I V t → Nat | .record _ a _ _ _ _ _ => a

def caps : Value I V t → List (Tag I) | .record _ _ xs _ _ _ _ => xs

def child (v : Value I V t) {a} : Var v.caps a → Value I V a := by cases v with | record _ _ _ vs _ _ _ => exact vs

def grade : Value I V t → Nat | .record _ _ _ _ g _ _ => g

def body (v : Value I V t) (p : Param t) : (signature I V).Label (args t p ++ v.caps) := by
  cases v with | record _ _ _ _ _ b _ => exact b p

theorem funded (v : Value I V t) (p : Param t) : (v.body p).1 ≤ v.grade := by
  cases v with | record _ _ _ _ _ _ h => exact h p

end Value

variable {I : Structure sig} {V : Nat} {t : Tag I} {source : NameSource I} {table : Directory I} {w : World}

def Shape (source : NameSource I) (table : Directory I) : Tag I → Nat → List (Tag I) → Prop
  | .marker Y r D, i, _ => Y = source.name (i+1) ∧ Declares table i ⟨r,D⟩
  | .base ⟨_,.mem n Y⟩, _, caps => External source Y ∨
    ∃ f : Family I, caps = [Marker Y f,.base ⟨f.1,f.2 n⟩]
  | .base ⟨_,.bot⟩, _, _ | .base ⟨_,.eqv ..⟩, _, _ | .base ⟨_,.kont ..⟩, _, _
    | .base ⟨_,.proc ..⟩, _, _ | .base ⟨_,.all ..⟩, _, _ => True

inductive Valid (source : NameSource I) (table : Directory I) (w : World) : {t : Tag I} → Value I V t → Prop where
  | record {t col addr caps} {kids : ∀ {a}, Var caps a → Value I V a} {grade body funded}
      (label : w.labels col = addr) (shape : Shape source table t col caps)
      (edges : ∀ {a} (x : Var caps a), isAncestor w.matrix.val.raw (row a) (kids x).col col = true)
      (children : ∀ {a} (x : Var caps a), Valid source table w (kids x)) :
      Valid source table w (Value.record (t := t) col addr caps kids grade body funded)

namespace Valid

variable {v : Value I V t}

theorem shape (h : Valid source table w v) : Shape source table t v.col v.caps := by cases h; assumption

theorem edge (h : Valid source table w v) {a} (x : Var v.caps a) :
    isAncestor w.matrix.val.raw (row a) (v.child x).col v.col = true := by
  cases h with | record _ _ edges _ => exact edges x

theorem child (h : Valid source table w v) {a} (x : Var v.caps a) : Valid source table w (v.child x) := by
  cases h with | record _ _ _ children => exact children x

end Valid

structure Ref {V : Nat} (source : NameSource I) (table : Directory I) (w : World) (endpoint : Nat) (t : Tag I) where
  value : Value I V t
  valid : Valid source table w value
  edge : isAncestor w.matrix.val.raw (row t) value.col endpoint = true

abbrev Ref.col {i} (v : Ref (V := V) source table w i t) := v.value.col

abbrev Env {V : Nat} (source : NameSource I) (table : Directory I) (w : World) (i : Nat) (Γ : List (Tag I)) :=
  ∀ {a}, Var Γ a → Ref (V := V) source table w i a

theorem Valid.«prefix» {v : Value I V t} (old : Valid source table w v) (before : v.col < w.active)
    {w' : World} {table' : Directory I}
    (decls : ∀ {i f}, i<w.active → Declares table i f → Declares table' i f)
    (labels : ∀ i < w.active, w'.labels i = w.labels i)
    (edges : ∀ {k i j}, j<w.active → isAncestor w.matrix.val.raw k i j = true →
      isAncestor w'.matrix.val.raw k i j = true) : Valid source table' w' v := by
  induction old with
  | @record t col addr caps kids grade body funded lab sh links children ih =>
    change col < w.active at before
    apply Valid.record ((labels col before).trans lab) _ (fun v => edges before (links v))
      (fun v => ih v (Nat.lt_trans (isAncestor_lt (links v)) before))
    cases t with
    | marker => exact ⟨sh.1,decls before sh.2⟩
    | base a => obtain ⟨_,t⟩ := a; cases t <;> exact sh

namespace Value

/-- Reindex a saved assignment without erasing the types of its fields. -/
private def mapped (σ : Renaming I) : (caps : List (Tag I)) →
    (∀ {a}, Var caps a → Value I V (σ.tag a)) →
    ∀ {b}, Var (caps.map σ.tag) b → Value I V b
  | List.nil,_,_,⟨i,h⟩ => by cases i <;> contradiction
  | _::_,xs,_,⟨0,h⟩ => by cases h; exact xs .newest
  | _::tail,xs,_,⟨i+1,h⟩ => mapped σ tail (fun x => xs x.weaken) ⟨i,h⟩

private theorem mapped_var (σ : Renaming I) (caps : List (Tag I)) (kids : ∀ {a}, Var caps a → Value I V (σ.tag a))
    {a} (v : Var caps a) : mapped σ caps kids (σ.var v) = kids v := by
  induction caps with
  | nil => obtain ⟨i,h⟩ := v; cases i <;> contradiction
  | cons hd tail ih =>
    obtain ⟨i,h⟩ := v
    cases i with
    | zero => cases h; rfl
    | succ i => exact ih (fun x => kids x.weaken) ⟨i,h⟩

/-- Relocate the physical columns of the saved record and uniformly
rename its open body, its specializations, and all nested captures. -/
noncomputable def rename (σ : Renaming I) (move : Nat → Nat) (v : Value I V t) : Value I V (σ.tag t) := by
  induction v with
  | @record t col addr caps kids grade body paid ih =>
    let shell : Item1IntrinsicCode.Closure (signature I V) caps t := ⟨caps,.id _,grade,body⟩
    exact .record (move col) addr (caps.map σ.tag) (mapped σ caps ih) grade
      (σ.record shell).body (fun p => paid (σ.inParam t p))

theorem rename_col (σ : Renaming I) (move : Nat → Nat) (v : Value I V t) :
    (v.rename σ move).col = move v.col := by cases v; rfl

theorem rename_caps (σ : Renaming I) (move : Nat → Nat) (v : Value I V t) :
    (v.rename σ move).caps = v.caps.map σ.tag := by cases v; rfl

theorem rename_child (σ : Renaming I) (move : Nat → Nat) (v : Value I V t) {a} (x : Var v.caps a) :
    (v.rename σ move).child (v.rename_caps σ move ▸ σ.var x) = (v.child x).rename σ move := by
  cases v with
  | record _ _ caps kids _ _ _ => exact mapped_var σ caps (fun y => (kids y).rename σ move) x

end Value

private theorem shapeCopy {a : ValidArray} (c : ExpansionContext a) (ord : Ordered source table)
    {tag i caps} (sh : Shape source table tag i caps) (old : i<c.lastIndex) :
    Shape source (Directory.copy source table c) ((copyNames source c).tag tag) (copyColumn c 1 i) (caps.map (copyNames source c).tag) := by
  let σ := copyNames source c
  cases tag with
  | marker Y r D =>
    exact ⟨(congrArg σ.setName sh.1).trans (Item1IntrinsicCopyNames.copyNames_column source c old),
      Directory.copyRelocated ord c sh.2 old⟩
  | base a =>
    obtain ⟨r,a⟩ := a; cases a with
    | mem n Y =>
      rcases sh with out | ⟨f,rfl⟩
      · left
        change External source (σ.setName Y)
        rw [show σ.setName Y = Y from Item1IntrinsicCopyNames.copyNames_outside source c Y out]
        exact out
      · exact Or.inr ⟨renameFamily σ f,rfl⟩
    | bot | eqv | kont | proc | all => exact True.intro

/-- Copy an actual value with its full capture tree, retaining its saved
logical address and grade in the new directory and matrix. -/
theorem Valid.copy {a : ValidArray} (c : ExpansionContext a) (ord : Ordered source table)
    {v : Value I V t} (valid : Valid source table w v) (before : v.col<c.lastIndex)
    {w' : World} (labels : ∀ i < c.lastIndex, w'.labels (copyColumn c 1 i) = w.labels i)
    (edges : ∀ {k i j}, j<c.lastIndex → isAncestor w.matrix.val.raw k i j = true →
      isAncestor w'.matrix.val.raw k (copyColumn c 1 i) (copyColumn c 1 j) = true) :
    Valid source (Directory.copy source table c) w' (v.rename (copyNames source c) (copyColumn c 1)) := by
  let σ := copyNames source c
  let move := copyColumn c 1
  induction valid with
  | @record t col addr caps kids grade body funded lab sh links children ih =>
    change col < c.lastIndex at before
    apply Valid.record ((labels col before).trans lab) (shapeCopy c ord sh before)
    · intro b v
      obtain ⟨a,x,eq,idx⟩ := σ.preimage v
      subst b
      obtain rfl : σ.var x = v := Item1IntrinsicCopyNames.Renaming.varEq idx
      change isAncestor w'.matrix.val.raw (row (σ.tag a))
        (Value.mapped σ caps (fun z => (kids z).rename σ move) (σ.var x)).col (move col) = true
      rw [Value.mapped_var,Value.rename_col,σ.rowTag]
      exact edges before (links x)
    · intro b v
      obtain ⟨a,x,eq,idx⟩ := σ.preimage v
      subst b
      obtain rfl : σ.var x = v := Item1IntrinsicCopyNames.Renaming.varEq idx
      change Valid _ _ _ (Value.mapped σ caps (fun z => (kids z).rename σ move) (σ.var x))
      rw [Value.mapped_var]
      exact ih x (Nat.lt_trans (isAncestor_lt (links x)) before)

end Item1IntrinsicStoredValue
