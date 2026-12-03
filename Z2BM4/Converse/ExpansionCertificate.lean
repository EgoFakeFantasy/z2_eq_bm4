import Z2BM4.Source.Foundation.BMS.ExpansionReflectionInput
import Z2BM4.Source.Foundation.BMS.HeightDescent

/-! Positive, finite certificates for the actual BM4 expansion. A copied
label records the entire source of its copy, so all uses of one copy agree
on the new labels. No well-foundedness of the freely generated frame is
assumed. -/
namespace Z2BM4.ExpansionCertificate
open YesMetaZFC.BMS StabilityFrame

inductive Label where
  | column (i : Nat)
  | bound
  | image (level : Nat) (a b : Label) (n m : Nat) (lower : Fin n → Label) (upper : Fin m → Label) (j : Nat)

inductive Kind where
  | lt
  | row (k : Nat)

structure Request where
  level : Nat
  a : Label
  b : Label
  n : Nat
  m : Nat
  lower : Fin n → Label
  upper : Fin m → Label

def Request.image (q : Request) (j : Fin q.m) : Label :=
  .image q.level q.a q.b q.n q.m q.lower q.upper j.val

mutual
/-- Each constructor is a single positive inference. The inputs of a copy
certificate are shared by its simultaneous outputs. -/
inductive Proof (a : ValidArray) : Kind → Label → Label → Type where
  | order {i j : Fin a.raw.length} : i < j → Proof a .lt (.column i.val) (.column j.val)
  | bounded (i : Fin a.raw.length) : Proof a .lt (.column i.val) .bound
  | ancestor {k : Nat} {i j : Fin a.raw.length} : isAncestor a.raw k i.val j.val = true →
      Proof a (.row k) (.column i.val) (.column j.val)
  | trans {s x y z} : Proof a s x y → Proof a s y z → Proof a s x z
  | forget {k x y} : Proof a (.row k) x y → Proof a .lt x y
  | prefix {q} : Prepared a q → (i : Fin q.n) → (j : Fin q.m) → Proof a .lt (q.lower i) (q.image j)
  | imageBound {q} : Prepared a q → (j : Fin q.m) → Proof a .lt (q.image j) q.a
  | prefixRow {q} : Prepared a q → (i : Fin q.n) → (j : Fin q.m) → {k : Nat} →
      Proof a (.row k) (q.lower i) (q.upper j) → Proof a (.row k) (q.lower i) (q.image j)
  | inside {q} : Prepared a q → (i j : Fin q.m) → {s : Kind} →
      Proof a s (q.upper i) (q.upper j) → Proof a s (q.image i) (q.image j)
  | boundary {q} : Prepared a q → (j : Fin q.m) → {k : Nat} → k < q.level →
      Proof a (.row k) (q.upper j) q.b → Proof a (.row k) (q.image j) q.a
/-- The finite premises needed for one simultaneous copy. -/
inductive Prepared (a : ValidArray) : Request → Type where
  | copy (q : Request) : Proof a (.row q.level) q.a q.b →
      (∀ i, Proof a .lt (q.lower i) q.a) →
      (∀ j, WeakProof a q.a (q.upper j)) →
      (∀ j, Proof a .lt (q.upper j) q.b) → Prepared a q
inductive WeakProof (a : ValidArray) : Label → Label → Type where
  | strict {x y} : Proof a .lt x y → WeakProof a x y
  | equal {x y} : x = y → WeakProof a x y
end

def relations (H : Nat) (a : ValidArray) : StabilityRelations Label where
  lt x y := Nonempty (Proof a .lt x y)
  stableLt k x y := k < H ∧ Nonempty (Proof a (.row k) x y)
  stableLt_lt := fun e => ⟨.forget (Classical.choice e.2)⟩

private theorem reflects (H : Nat) (a : ValidArray) : FiniteReflectionPrinciple (relations H a) := by
  intro n m I
  let q : Request := ⟨I.level,I.lowerBound,I.upperBound,n,m,I.lower,I.upper⟩
  let ready : Prepared a q := .copy q (Classical.choice I.lowerBound_stableLt_upperBound.2)
    (fun i => Classical.choice (I.lower_lt_lowerBound i))
    (fun j => Classical.choice (show Nonempty (WeakProof a q.a (q.upper j)) from
      (I.lowerBound_le_upper j).elim (fun h => ⟨.strict (Classical.choice h)⟩) (fun eq => ⟨.equal eq⟩)))
    (fun j => Classical.choice (I.upper_lt_upperBound j))
  refine ⟨⟨q.image,fun i j => ⟨.prefix ready i j⟩,fun j => ⟨.imageBound ready j⟩,?_,?_,?_,?_⟩⟩
  · intro i j k e
    exact ⟨e.1,⟨.prefixRow ready i j (Classical.choice e.2)⟩⟩
  · intro i j e
    exact ⟨.inside ready i j (Classical.choice e)⟩
  · intro i j k e
    exact ⟨e.1,⟨.inside ready i j (Classical.choice e.2)⟩⟩
  · intro j k small e
    exact ⟨e.1,⟨.boundary ready j small (Classical.choice e.2)⟩⟩

/-- The output data consist of finitely many label terms and proof trees.
In particular the ancestry proofs are indexed by a finite range of rows. -/
structure Certificate (H : Nat) (a b : ValidArray) where
  bound : Label
  label : Fin b.raw.length → Label
  decreases : Proof a .lt bound .bound
  bounded : ∀ i, Proof a .lt (label i) bound
  order : ∀ (i j : Fin b.raw.length), i < j → Proof a .lt (label i) (label j)
  ancestry : ∀ (k : Fin H) (i j : Fin b.raw.length), isAncestor b.raw k.val i.val j.val = true →
    Proof a (.row k.val) (label i) (label j)

/-- Completeness of these finite certificates for standard BM4 expansions. -/
theorem ofExpansion (H : Nat) (a : ValidArray) (height : HeightDescent.height_l a ≤ H) (n : Nat)
    (changed : a.expand n ≠ a) : Nonempty (Certificate H a (a.expand n)) := by
  let F := relations H a
  let p : StableRepresentation F a :=
    { label := fun i => .column i.val
      strictlyIncreasing := fun e => ⟨.order e⟩
      preservesAncestor := fun {k i j} e => by
        refine ⟨?_,⟨.ancestor e⟩⟩
        apply Nat.lt_of_not_ge
        intro kh
        have neg := isAncestor_trimZeroRows_eq_false_of_le a.raw (Nat.le_trans height kh) i.val j.val
        rw [a.trimmed_eq,e] at neg
        contradiction }
  obtain ⟨b,smaller,r,bd⟩ := ExpansionReflectionState.expand_bounded (reflects H a)
    (fun _ _ => ⟨H,fun _ e => e.1⟩)
    (fun e f => ⟨.trans (Classical.choice e) (Classical.choice f)⟩)
    (fun e f => ⟨e.1,⟨.trans (Classical.choice e.2) (Classical.choice f.2)⟩⟩)
    n (bound := Label.bound) p (fun i => ⟨.bounded i⟩) changed
  exact ⟨⟨b,r.label,Classical.choice smaller,fun i => Classical.choice (bd i),
    fun _ _ e => Classical.choice (r.strictlyIncreasing e),
    fun _ _ _ e => Classical.choice (r.preservesAncestor e).2⟩⟩

end Z2BM4.ExpansionCertificate
