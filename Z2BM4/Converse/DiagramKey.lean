import Z2BM4.Converse.PositiveDiagram

/-! A fixed external height determines the number of mask variables. Binding
all of them leaves a formula with numerical inputs for width and diagram key.
The row predicates see only their original parameters. -/
namespace Z2BM4.DiagramKey
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S)
open DiagramColumns (Num Real)
open PositiveDiagram (Words Predicates)

universe u
variable {M : Structure.{0,0,0,u} sig}

/-- One order word and one pair of words for each row. -/
abbrev MaskContext (h : Nat) (F : SortContext sig) : SortContext sig :=
  match h with
  | 0 => N::F
  | h+1 => N::N::MaskContext h F

private def keep (h : Nat) : VariableRenaming F (MaskContext h F) :=
  match h with
  | 0 => fun v => .there v
  | h+1 => fun v => .there (.there (keep h v))

private def orderSlot (h : Nat) : Variable (MaskContext h F) N :=
  match h with
  | 0 => .here
  | h+1 => .there (.there (orderSlot h))

private def rowSlot (h : Nat) (isTop : Bool) : Fin h → Variable (MaskContext h F) N :=
  match h with
  | 0 => Fin.elim0
  | h+1 => Fin.cases (if isTop then .there .here else .here)
      (fun j => .there (.there (rowSlot h isTop j)))

def words (h : Nat) : Words h (MaskContext h (N::N::F)) where
  width := keep h .here
  orderMask := orderSlot h
  rowMask := rowSlot h false
  topMask := rowSlot h true

def assign (η : Env M B F) (o : Num M) : (h : Nat) → (Fin h → Num M) → (Fin h → Num M) →
    Env M B (MaskContext h F)
  | 0, _, _ => by exact η.pushFree (sort := N) o
  | h+1, r, t => by
    exact ((assign η o h (fun j => r j.succ) (fun j => t j.succ)).pushFree
      (sort := N) (t 0)).pushFree (sort := N) (r 0)

private theorem keep_read (η : Env M B F) (o : Num M) (h : Nat) (r t : Fin h → Num M)
    {k} (v : Variable F k) : (assign η o h r t).freeVal (keep h v) = η.freeVal v := by
  induction h with
  | zero => rfl
  | succ h ih => exact ih _ _

private theorem order_read (η : Env M B F) (o : Num M) (h : Nat) (r t : Fin h → Num M) :
    (assign η o h r t).freeVal (orderSlot h) = o := by
  induction h with
  | zero => rfl
  | succ h ih => exact ih _ _

private theorem row_read (η : Env M B F) (o : Num M) (h : Nat) (r t : Fin h → Num M)
    (b : Bool) (i : Fin h) : (assign η o h r t).freeVal (rowSlot h b i) = (if b then t i else r i) := by
  induction h with
  | zero => exact Fin.elim0 i
  | succ h ih =>
    cases i using Fin.cases with
    | zero => cases b <;> rfl
    | succ j => exact ih _ _ j

private def closeMasks (h : Nat) (p : Formula sig B (MaskContext h F)) : Formula sig B F :=
  match h with
  | 0 => p.existsFreeTop N
  | h+1 => closeMasks h ((p.existsFreeTop N).existsFreeTop N)

private theorem close_read (h : Nat) (p : Formula sig B (MaskContext h F)) (η : Env M B F) :
    (closeMasks h p).satisfies η ↔ ∃ (o : Num M) (r t : Fin h → Num M), p.satisfies (assign η o h r t) := by
  induction h with
  | zero =>
    rw [closeMasks, Formula.satisfies_existsFreeTop]
    exact ⟨fun ⟨o,ok⟩ => ⟨o,Fin.elim0,Fin.elim0,ok⟩,fun ⟨o,_,_,ok⟩ => ⟨o,ok⟩⟩
  | succ h ih =>
    rw [closeMasks,ih]
    simp only [Formula.satisfies_existsFreeTop]
    constructor
    · rintro ⟨o,r,t,thead,rhead,ok⟩
      refine ⟨o,Fin.cases rhead r,Fin.cases thead t,?_⟩
      simpa only [assign, Fin.cases_zero, Fin.cases_succ] using ok
    · rintro ⟨o,r,t,ok⟩
      exact ⟨o,fun j => r j.succ,fun j => t j.succ,t 0,r 0,ok⟩

def vocabulary (P : Predicates h F) : Predicates h (MaskContext h (N::N::F)) :=
  let ρ : VariableRenaming F (MaskContext h (N::N::F)) := fun v => keep h (.there (.there v))
  ⟨fun k => (P.row k).rename (.free ρ),fun k => (P.top k).rename (.free ρ)⟩

/-- The free slots preceding the parameters are the width and the key, in that order. -/
def allowed (P : Predicates h F) : Formula sig [S] (N::N::F) :=
  closeMasks h (.conj (.equal (PositiveDiagram.keyAt (words h)) (.fvar (keep h (.there .here))))
    (PositiveDiagram.allowed (vocabulary P) (words h)))

def inputs (η : Env M [] F) (w c : Num M) := (η.pushFree (sort := N) c).pushFree (sort := N) w

theorem assigned_width (η : Env M [] F) (w c o : Num M) (h : Nat) (r t : Fin h → Num M) :
    (assign (inputs η w c) o h r t).freeVal (words h).width = w :=
  keep_read (inputs η w c) o h r t .here

theorem assigned_masks (η : Env M [] F) (w c o : Num M) (h : Nat) (r t : Fin h → Num M) :
    let e := assign (inputs η w c) o h r t
    e.freeVal (words h).orderMask = o ∧ (∀ k, e.freeVal ((words h).rowMask k) = r k) ∧
      (∀ k, e.freeVal ((words h).topMask k) = t k) :=
  ⟨order_read _ _ _ _ _,fun k => row_read _ _ _ _ _ false k,fun k => row_read _ _ _ _ _ true k⟩

theorem vocabulary_read (P : Predicates h F) (η : Env M [] F) (w c o : Num M)
    (r t : Fin h → Num M) (A : OrdinalChart.Code M) (a b : Num M) (k : Fin h) :
    let e := assign (inputs η w c) o h r t
    (((vocabulary P).row k).satisfies ((CodedLeastTuple.pushLabel e A a).pushBound b) ↔
      (P.row k).satisfies ((CodedLeastTuple.pushLabel η A a).pushBound b)) ∧
    (((vocabulary P).top k).satisfies (CodedLeastTuple.pushLabel e A a) ↔
      (P.top k).satisfies (CodedLeastTuple.pushLabel η A a)) := by
  dsimp only [vocabulary]
  simp only [Formula.satisfies_rename]
  constructor <;> apply Iff.of_eq
  · apply congrArg (fun e => (P.row k).satisfies e)
    apply Env.ext
    · intro _ p; repeat' (first | rfl | cases ‹Variable _ _›)
    · intro _ p; exact keep_read _ _ _ _ _ _
  · apply congrArg (fun e => (P.top k).satisfies e)
    apply Env.ext
    · intro _ p; repeat' (first | rfl | cases ‹Variable _ _›)
    · intro _ p; exact keep_read _ _ _ _ _ _

/-- Exact semantics for a diagram identified by a number. -/
theorem allowed_read (P : Predicates h F) (η : Env M [] F) (w c : Num M) (tup : Real M) :
    LeastRealization.At (allowed P) (inputs η w c) tup ↔
      ∃ (o : Num M) (r t : Fin h → Num M), PositiveDiagram.key w o r t = c ∧
        PositiveDiagram.Satisfies (vocabulary P) (words h) (assign (inputs η w c) o h r t) tup := by
  unfold LeastRealization.At allowed
  rw [close_read]
  apply exists_congr; intro o; apply exists_congr; intro r; apply exists_congr; intro t
  have comm (k : Nat) (rs ts : Fin k → Num M) :
      assign ((inputs η w c).pushBound (sort := S) tup) o k rs ts =
        (assign (inputs η w c) o k rs ts).pushBound (sort := S) tup := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [assign,ih]
      rfl
  rw [comm]
  change ((PositiveDiagram.keyAt (words h)).eval _ = _ ∧ _) ↔ _
  rw [PositiveDiagram.keyAt_eval, ← PositiveDiagram.allowed_read]
  simp only [words, Term.eval, Env.pushBound, keep_read, order_read, row_read, Bool.false_eq_true, if_false, if_true]
  rfl

/-- For a constructed key the masks are determined, so minimization with
this two-number interface uses precisely the original diagram's realizers. -/
theorem atKey (hM : Theory.Models M Z2) (P : Predicates h F) (η : Env M [] F)
    (w o : Num M) (r t : Fin h → Num M) (tup : Real M) :
    let c := PositiveDiagram.key w o r t
    LeastRealization.At (allowed P) (inputs η w c) tup ↔
      PositiveDiagram.Satisfies (vocabulary P) (words h) (assign (inputs η w c) o h r t) tup := by
  dsimp only
  rw [allowed_read]
  constructor
  · rintro ⟨o',r',t',eq,ok⟩
    obtain ⟨_,rfl,rfl,rfl⟩ := PositiveDiagram.key_injective hM eq
    exact ok
  · exact fun ok => ⟨o,r,t,rfl,ok⟩

end Z2BM4.DiagramKey
