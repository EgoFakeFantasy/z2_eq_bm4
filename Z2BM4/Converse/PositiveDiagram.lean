import Z2BM4.Converse.CodedLeastTuple
import Z2BM4.Converse.FiniteDiagramCode

/-! A numerical description of a positive finite diagram at fixed external
height. The width and coordinate indices range over the model's own numbers. -/
namespace Z2BM4.PositiveDiagram

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real below pair pairAt)
open FiniteDiagramCode (Reads readAt)
open OrdinalChart (Code)
open CodedLeastTuple (Label Lab liftLabel address withLabel pushLabel)
universe u u₁ u₂
variable {M : Structure.{0,0,0,u} sig}

/-- All parts of the variable diagram are numbers. Binary masks use the
key pair(i,j); unary masks use i. An unread key imposes no condition. -/
structure Words (H : Nat) (F : SortContext sig) where
  width : Variable F N
  orderMask : Variable F N
  rowMask : Fin H → Variable F N
  topMask : Fin H → Variable F N

private def packRows {α : Type u₁} (p : α → α → α) (last : α) :
    (H : Nat) → (Fin H → α) → (Fin H → α) → α
  | 0, _, _ => last
  | n+1, r, t => p (p (r 0) (t 0)) (packRows p last n (fun j => r j.succ) (fun j => t j.succ))

/-- A single number for the entire diagram, regardless of its internal
width. The external height fixes the length of this tuple. -/
def key (width order : Num M) (row top : Fin H → Num M) : Num M :=
  pair width (packRows pair order H row top)

def keyAt (w : Words H F) : NT B F :=
  pairAt (.fvar w.width) (packRows pairAt (.fvar w.orderMask) H
    (fun r => .fvar (w.rowMask r)) (fun r => .fvar (w.topMask r)))

private theorem pack_map {α : Type u₁} {β : Type u₂} (f : α → β) (p : α → α → α)
    (q : β → β → β) (pres : ∀ x y, f (p x y) = q (f x) (f y)) (o : α)
    (H : Nat) (r t : Fin H → α) :
    f (packRows p o H r t) = packRows q (f o) H (fun j => f (r j)) (fun j => f (t j)) := by
  induction H with
  | zero => rfl
  | succ n ih =>
    simp only [packRows, pres, ih]

theorem keyAt_eval (w : Words H F) (η : Env M B F) :
    (keyAt w).eval η = key (η.freeVal w.width) (η.freeVal w.orderMask)
      (fun r => η.freeVal (w.rowMask r)) (fun r => η.freeVal (w.topMask r)) := by
  unfold keyAt key
  apply congrArg (pair (η.freeVal w.width))
  exact pack_map (fun t : NT B F => t.eval η) pairAt pair (fun _ _ => rfl) _ H _ _

private theorem pack_injective (hM : Theory.Models M Z2) {o o' : Num M}
    (H : Nat) (r t r' t' : Fin H → Num M)
    (eq : packRows pair o H r t = packRows pair o' H r' t') :
    o = o' ∧ r = r' ∧ t = t' := by
  induction H with
  | zero => exact ⟨eq,funext (fun j => Fin.elim0 j),funext (fun j => Fin.elim0 j)⟩
  | succ n ih =>
    obtain ⟨head,tail⟩ := DiagramPairing.injective hM eq
    obtain ⟨rh,th⟩ := DiagramPairing.injective hM head
    obtain ⟨same,rs,ts⟩ := ih _ _ _ _ tail
    exact ⟨same,funext (Fin.cases rh (congrFun rs)),funext (Fin.cases th (congrFun ts))⟩

theorem key_injective (hM : Theory.Models M Z2) {width order width' order' : Num M}
    {row top row' top' : Fin H → Num M} (eq : key width order row top = key width' order' row' top') :
    width = width' ∧ order = order' ∧ row = row' ∧ top = top' := by
  obtain ⟨ww,parts⟩ := DiagramPairing.injective hM eq
  exact ⟨ww,pack_injective hM _ _ _ _ _ parts⟩

private theorem finiteWitnesses {α : Type u₁} (h : Nat) (P : Fin h → α → Prop)
    (each : ∀ i, ∃ x, P i x) : ∃ f : Fin h → α, ∀ i, P i (f i) := by
  induction h with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := each 0
    obtain ⟨f,hf⟩ := ih (fun i => P i.succ) (fun i => each i.succ)
    exact ⟨Fin.cases x f,Fin.cases hx hf⟩

/-- A tuple's definable atomic facts can be recorded in numerical masks
at any internal width. Binary predicates receive j in the first free slot
and i in the second, as in the decoder's codeSquare theorem. -/
theorem encodeMasks (hM : Theory.Models M Z2) (H : Nat) (n : Num M) (η : Env M [] F)
    (ord : OpenFormula sig (N::N::F)) (row : Fin H → OpenFormula sig (N::N::F))
    (top : Fin H → OpenFormula sig (N::F)) :
    ∃ (o : Num M) (r t : Fin H → Num M),
      (∀ i j, below i n → below j n → (Reads o (pair i j) ↔ ord.satisfies ((η.pushFree i).pushFree j))) ∧
      (∀ k i j, below i n → below j n →
        (Reads (r k) (pair i j) ↔ (row k).satisfies ((η.pushFree i).pushFree j))) ∧
      (∀ k i, below i n → (Reads (t k) i ↔ (top k).satisfies (η.pushFree i))) := by
  obtain ⟨o,ho⟩ := FiniteDiagramCode.codeSquare hM ord η n
  obtain ⟨r,hr⟩ := finiteWitnesses H _ (fun k => FiniteDiagramCode.codeSquare hM (row k) η n)
  refine ⟨o,r,?_⟩
  suffices ∃ t : Fin H → Num M, ∀ k i, below i n → (Reads (t k) i ↔ (top k).satisfies (η.pushFree i)) by
    obtain ⟨t,ht⟩ := this
    exact ⟨t,ho,hr,ht⟩
  apply finiteWitnesses H (fun k w => ∀ i, below i n → (Reads w i ↔ (top k).satisfies (η.pushFree i)))
  intro k
  obtain ⟨D,hD⟩ := DiagramColumns.comprehension_read (top k) (hM _ (.comprehension _)) η
  obtain ⟨w,hw⟩ := FiniteDiagramCode.codeMask hM D n
  exact ⟨w,fun i hi => (hw i).trans ((and_iff_right hi).trans (hD i))⟩

/-- A binary predicate receives (right point, left point, order, field).
A formal-top predicate receives (left point, order, field). -/
structure Predicates (H : Nat) (F : SortContext sig) where
  row : Fin H → Formula sig [N,N,S,S] F
  top : Fin H → Formula sig [N,S,S] F

private abbrev v {B F : SortContext sig} {s} (x : Variable B s) : Term sig B F s := .bvar x
private abbrev fvar {B F : SortContext sig} {s} (x : Variable F s) : Term sig B F s := .fvar x
private abbrev wk {B F : SortContext sig} {s} (x : Term sig B F s) := x.weakenBound N

private def allRows : (h : Nat) → (Fin h → Formula sig B F) → Formula sig B F
  | 0, _ => .truth
  | n+1, p => .conj (p 0) (allRows n (fun r => p r.succ))

private theorem allRows_read (h : Nat) (p : Fin h → Formula sig B F) (η : Env M B F) :
    (allRows h p).satisfies η ↔ ∀ r, (p r).satisfies η := by
  induction h with
  | zero => exact ⟨fun _ r => Fin.elim0 r,fun _ => trivial⟩
  | succ n ih =>
    change _ ∧ (allRows n _).satisfies η ↔ _
    rw [ih]
    exact ⟨fun ⟨z,s⟩ r => Fin.cases z s r,fun h => ⟨h 0,fun r => h r.succ⟩⟩

private def topArgs (f o : DiagramFormula.ST B F) (a : NT B F) : VariableSubstitution sig [N,S,S] B F
  | _, .here => a
  | _, .there .here => o
  | _, .there (.there .here) => f
  | _, .there (.there (.there w)) => nomatch w

private def rowArgs (f o : DiagramFormula.ST B F) (a b : NT B F) : VariableSubstitution sig [N,N,S,S] B F :=
  fun w => match w with
    | .here => b
    | .there t => topArgs f o a t

private def useTop (p : Formula sig [N,S,S] F) (f o : DiagramFormula.ST B F) (a : NT B F) :=
  p.substitute (.map (topArgs f o a) (fun i => .fvar i))

private def useRow (p : Formula sig [N,N,S,S] F) (f o : DiagramFormula.ST B F) (a b : NT B F) :=
  p.substitute (.map (rowArgs f o a b) (fun i => .fvar i))

private def freeEnv (η : Env M B F) : Env M [] F := ⟨Assignment.empty,η.freeVal⟩

private theorem freeEnv_push (η : Env M B F) {s} (x : M.Carrier s) :
    freeEnv (η.pushBound x) = freeEnv η := rfl

private theorem freeEnv_empty (η : Env M [] F) : freeEnv η = η :=
  Env.ext (fun v => nomatch v) (fun _ => rfl)

private theorem evalPair (i j : NT B F) (η : Env M B F) :
    (pairAt i j).eval η = pair (i.eval η) (j.eval η) := rfl

private theorem useTop_read (p : Formula sig [N,S,S] F) (f o : DiagramFormula.ST B F) (a : NT B F) (η : Env M B F) :
    (useTop p f o a).satisfies η ↔ p.satisfies (pushLabel (freeEnv η) ⟨f.eval η,o.eval η⟩ (a.eval η)) := by
  rw [useTop, Formula.satisfies_substitute]
  apply Iff.of_eq
  apply congrArg (fun e => p.satisfies e)
  apply Env.ext
  · intro s i; cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k with
        | here => rfl
        | there t => cases t
  · intro s i; rfl

private theorem useRow_read (p : Formula sig [N,N,S,S] F) (f o : DiagramFormula.ST B F) (a b : NT B F) (η : Env M B F) :
    (useRow p f o a b).satisfies η ↔
      p.satisfies ((pushLabel (freeEnv η) ⟨f.eval η,o.eval η⟩ (a.eval η)).pushBound (b.eval η)) := by
  rw [useRow, Formula.satisfies_substitute]
  apply Iff.of_eq
  apply congrArg (fun e => p.satisfies e)
  apply Env.ext
  · intro s i; cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k with
        | here => rfl
        | there l => cases l with
          | here => rfl
          | there t => cases t
  · intro s i; rfl

private def bounded (width : Variable F N) (p : Formula sig (N::B) F) : Formula sig B F :=
  .forallE N (.imp (DiagramColumns.belowAt (v .here) (fvar width)) p)

private theorem bounded_read (width : Variable F N) (p : Formula sig (N::B) F) (η : Env M B F) :
    (bounded width p).satisfies η ↔ ∀ i, below i (η.freeVal width) → p.satisfies (η.pushBound i) := by
  simp only [bounded, Formula.satisfies, DiagramColumns.below_read]
  rfl

private def pairTest (P : Predicates H F) (w : Words H F) (f o : DiagramFormula.ST B F) (i j a b : NT B F) : Formula sig B F :=
  let key := pairAt i j
  .conj (.imp (readAt (fvar w.orderMask) key) (OrdinalChart.ltAt f o a b)) <|
    allRows H (fun r => .imp (readAt (fvar (w.rowMask r)) key) (useRow (P.row r) f o a b))

private def atPoint (P : Predicates H F) (w : Words H F) (t f o : DiagramFormula.ST B F) (i a : NT B F) :
    Formula sig B F :=
  .conj (allRows H (fun r => .imp (readAt (fvar (w.topMask r)) i) (useTop (P.top r) f o a))) <|
    bounded w.width <| .forallE N <| .imp (address (wk (wk t)) (v (.there .here)) (v .here))
      (pairTest P w (wk (wk f)) (wk (wk o)) (wk (wk i)) (v (.there .here)) (wk (wk a)) (v .here))

/-- Read the actual chart and address of each coordinate. The coordinate on
the right is tested at its recorded address in that same chart. -/
def allowed (P : Predicates H F) (w : Words H F) : Formula sig [S] F :=
  bounded w.width <|
    withLabel (v (.there .here)) (v .here) <|
      atPoint P w (liftLabel (v (.there .here))) (v (.there (.there .here))) (v (.there .here))
        (liftLabel (v .here)) (v .here)

def Satisfies (P : Predicates H F) (w : Words H F) (η : Env M [] F) (t : Real M) : Prop :=
  ∀ i, below i (η.freeVal w.width) → ∃ (A : Code M) (a : Num M), Label t i A a ∧
    (∀ r, Reads (η.freeVal (w.topMask r)) i → (P.top r).satisfies (pushLabel η A a)) ∧
    ∀ j, below j (η.freeVal w.width) → ∀ b,
      DiagramColumns.column t (DiagramColumns.succ (DiagramColumns.succ (DiagramColumns.zero M))) (pair j b) →
      (Reads (η.freeVal w.orderMask) (pair i j) → A.lt a b) ∧
        ∀ r, Reads (η.freeVal (w.rowMask r)) (pair i j) →
          (P.row r).satisfies ((pushLabel η A a).pushBound (sort := N) b)

theorem allowed_read (P : Predicates H F) (w : Words H F) (η : Env M [] F) (t : Real M) :
    LeastRealization.At (allowed P w) η t ↔ Satisfies P w η t := by
  simp only [LeastRealization.At,allowed,bounded_read,CodedLeastTuple.withLabel_read,atPoint,
    Formula.satisfies,allRows_read,FiniteDiagramCode.readAt_iff,useTop_read,pairTest,
    CodedLeastTuple.address_read,OrdinalChart.lt_read,useRow_read,liftLabel,wk,
    pushLabel,freeEnv_push,freeEnv_empty,evalPair,Term.eval_weakenBound]
  rfl

/-- The template already requires a genuine label at each coordinate, so its
validity assertion is equivalent to the diagram's satisfaction condition. -/
theorem valid_read (P : Predicates H F) (w : Words H F) (η : Env M [] F) (t : Real M) :
    LeastRealization.At (CodedLeastTuple.tests w.width (allowed P w)).valid η t ↔ Satisfies P w η t := by
  rw [CodedLeastTuple.valid_read,allowed_read]
  exact ⟨And.left,fun sat => ⟨sat,fun i hi => by
    obtain ⟨A,a,ha,_,_⟩ := sat i hi
    exact ⟨A,a,ha⟩⟩⟩

/-- For each numerical diagram that has a realization, the model contains a
realization whose tuple of ordinal types is lexicographically least. -/
theorem existsLeast (hM : Theory.Models M Z2) (P : Predicates H F) (w : Words H F)
    (η : Env M [] F) (realizable : ∃ t, Satisfies P w η t) :
    ∃ t, Satisfies P w η t ∧ LeastRealization.Minimal
      (CodedLeastTuple.tests w.width (allowed P w)) η (η.freeVal w.width) (η.freeVal w.width) t := by
  obtain ⟨t,ht⟩ := realizable
  obtain ⟨best,minimal⟩ := CodedLeastTuple.existsLeast hM w.width (allowed P w) η
    ⟨t,(valid_read P w η t).mpr ht⟩
  exact ⟨best,(valid_read P w η best).mp minimal.1,minimal⟩

end Z2BM4.PositiveDiagram
