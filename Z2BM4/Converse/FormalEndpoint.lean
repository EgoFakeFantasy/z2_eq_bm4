import Z2BM4.Converse.PositiveDiagram
import Z2BM4.Converse.DiagramRecursion

/-! For a fixed matrix height the ordinary rows have a history on each coded
well-order. A row to the formal endpoint ranges over *all* coded well-orders.
Its source boundary tests are the previously constructed formal rows, so
the definition unrolls through an externally finite number of formulas. -/
namespace Z2BM4.FormalEndpoint
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real member below pair)
open OrdinalChart (Code IsWellOrder InitialIso Below)
universe u u₁ u₂
variable {M : Structure.{0,0,0,u} sig}

abbrev Unary := Formula sig [N,S,S] []
abbrev Binary := Formula sig [N,N,S,S] []

def atPoint (p : Unary) (A : Code M) (x : Num M) : Prop :=
  p.satisfies (CodedLeastTuple.pushLabel Env.empty A x)

def atPair (p : Binary) (A : Code M) (x y : Num M) : Prop :=
  p.satisfies ((CodedLeastTuple.pushLabel Env.empty A x).pushBound (sort := N) y)

private abbrev bv {B : SortContext sig} {s} (i : Variable B s) : Term sig B [] s := .bvar i

def numeral {B : SortContext sig} : Nat → NT B []
  | 0 => .app Func.zero .nil
  | n+1 => .app Func.succ (.cons (numeral n) .nil)

def number (M : Structure.{0,0,0,u} sig) : Nat → Num M
  | 0 => DiagramColumns.zero M
  | n+1 => DiagramColumns.succ (number M n)

theorem numeral_read (η : Env M B []) (n : Nat) : (numeral n).eval η = number M n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg DiagramColumns.succ ih

def ordinary (H r : Nat) : Binary := DiagramRecursion.ordinaryAt
  (bv (.there (.there (.there .here)))) (bv (.there (.there .here)))
  (numeral H) (numeral r) (bv (.there .here)) (bv .here)

theorem ordinary_read (hM : Theory.Models M Z2) (A : Code M) (wo : IsWellOrder A)
    (H r : Nat) (x y : Num M) (hy : member y A.field) {o hist : Real M}
    (ord : ∀ i j, DiagramFormula.labelLess o i j ↔ A.lt i j)
    (rows : DiagramRecursion.RowsOn A (number M H) o hist) :
    atPair (ordinary H r) A x y ↔ DiagramFormula.historyEntry hist (number M r) x y := by
  let η := (CodedLeastTuple.pushLabel Env.empty A x).pushBound (sort := N) y
  have his : DiagramRecursion.RowsOn A ((numeral (B := [N,N,S,S]) H).eval η) o hist := by
    rw [numeral_read]; exact rows
  have out := DiagramRecursion.ordinary_read hM η (bv (.there (.there (.there .here))))
    (bv (.there (.there .here))) (numeral H) (numeral r) (bv (.there .here)) (bv .here) wo hy ord his
  rw [numeral_read] at out
  exact out

private def unaryArgs (f o : ST B []) (x : NT B []) : VariableSubstitution sig [N,S,S] B []
  | _, .here => x
  | _, .there .here => o
  | _, .there (.there .here) => f
  | _, .there (.there (.there i)) => nomatch i

private def binaryArgs (f o : ST B []) (x y : NT B []) : VariableSubstitution sig [N,N,S,S] B [] :=
  fun v => match v with | .here => y | .there t => unaryArgs f o x t

private def appOne (p : Unary) (f o : ST B []) (x : NT B []) : Formula sig B [] :=
  p.substitute (.map (unaryArgs f o x) (fun v => .fvar v))

private def appTwo (p : Binary) (f o : ST B []) (x y : NT B []) : Formula sig B [] :=
  p.substitute (.map (binaryArgs f o x y) (fun v => .fvar v))

private theorem appOne_read (p : Unary) (f o : ST B []) (x : NT B []) (η : Env M B []) :
    (appOne p f o x).satisfies η ↔ atPoint p ⟨f.eval η,o.eval η⟩ (x.eval η) := by
  rw [appOne, Formula.satisfies_substitute]
  apply Iff.of_eq
  apply congrArg (fun e => p.satisfies e)
  apply Env.ext
  · intro s v; rcases v with _ | v
    · rfl
    · rcases v with _ | v
      · rfl
      · rcases v with _ | v
        · rfl
        · cases v
  · intro s v; cases v

private theorem appTwo_read (p : Binary) (f o : ST B []) (x y : NT B []) (η : Env M B []) :
    (appTwo p f o x y).satisfies η ↔ atPair p ⟨f.eval η,o.eval η⟩ (x.eval η) (y.eval η) := by
  rw [appTwo, Formula.satisfies_substitute]
  apply Iff.of_eq
  apply congrArg (fun e => p.satisfies e)
  apply Env.ext
  · intro s v; rcases v with _ | v
    · rfl
    · rcases v with _ | v
      · rfl
      · rcases v with _ | v
        · rfl
        · rcases v with _ | v
          · rfl
          · cases v
  · intro s v; cases v

/- The auxiliary slots make the quantifiers in the copy test explicit.
A chart contributes two set variables, its field and its order. -/
private inductive Chart | base | source | target deriving DecidableEq
private inductive Part | field | order deriving DecidableEq
private inductive Slot | lower | upper | width | original | image | index | otherIndex | srcPt | dstPt | otherSrc | otherDst deriving DecidableEq

private structure Terms (B : SortContext sig) where
  num : Slot → NT B []
  set : Chart × Part → ST B []

private structure Values (M : Structure.{0,0,0,u} sig) where
  num : Slot → Num M
  set : Chart × Part → Real M

private def Terms.eval (t : Terms B) (η : Env M B []) : Values M :=
  ⟨fun v => (t.num v).eval η,fun v => (t.set v).eval η⟩

private def Values.chart (v : Values M) (c : Chart) : Code M := ⟨v.set (c,.field),v.set (c,.order)⟩

private def replace {α : Type u₁} {β : Type u₂} [DecidableEq α] (f : α → β) (i : α) (a : β) (j : α) : β :=
  if j = i then a else f j

private def Terms.lift (t : Terms B) (s) : Terms (s::B) :=
  ⟨fun i => (t.num i).weakenBound s,fun i => (t.set i).weakenBound s⟩
private def Terms.bindN (t : Terms B) (i : Slot) : Terms (N::B) :=
  { t.lift N with num := replace (t.lift N).num i (bv .here) }
private def Terms.bindS (t : Terms B) (i : Chart × Part) : Terms (S::B) :=
  { t.lift S with set := replace (t.lift S).set i (bv .here) }
private def Values.bindN (v : Values M) (i : Slot) (a : Num M) : Values M :=
  {v with num := replace v.num i a}
private def Values.bindS (v : Values M) (i : Chart × Part) (a : Real M) : Values M :=
  {v with set := replace v.set i a}

private theorem bindN_eval (t : Terms B) (η : Env M B []) (i) (a : Num M) :
    (t.bindN i).eval (η.pushBound a) = (t.eval η).bindN i a := by
  unfold Terms.eval Values.bindN Terms.bindN Terms.lift
  congr 1
  · funext j
    by_cases eq : j = i
    · simp only [replace,if_pos eq]; rfl
    · simp only [replace,if_neg eq,Term.eval_weakenBound]
  · funext; exact Term.eval_weakenBound ..
private theorem bindS_eval (t : Terms B) (η : Env M B []) (i) (a : Real M) :
    (t.bindS i).eval (η.pushBound a) = (t.eval η).bindS i a := by
  unfold Terms.eval Values.bindS Terms.bindS Terms.lift
  congr 1
  · funext; exact Term.eval_weakenBound ..
  · funext j
    by_cases eq : j = i
    · simp only [replace,if_pos eq]; rfl
    · simp only [replace,if_neg eq,Term.eval_weakenBound]

private inductive Test (k : Nat) where
  | eq (x y : Slot)
  | small (i n : Slot)
  | entry (f i x : Slot)
  | inChart (C : Chart) (x : Slot)
  | wo (C : Chart)
  | lt (C : Chart) (x y : Slot)
  | iso (C : Chart) (x : Slot) (D : Chart) (y : Slot)
  | belowType (C : Chart) (x : Slot) (D : Chart) (y : Slot)
  | row (r : Nat) (C : Chart) (x y : Slot)
  | top (r : Fin k) (C : Chart) (x : Slot)
  | and (p q : Test k) | imp (p q : Test k)
  | allN (i : Slot) (p : Test k) | someN (i : Slot) (p : Test k)
  | allS (s : Chart × Part) (p : Test k)
  | truths {h : Nat} (ps : Fin h → Test k)

private def listConj {B : SortContext sig} : (h : Nat) → (Fin h → Formula sig B []) → Formula sig B []
  | 0, _ => .truth
  | h+1, p => .conj (p 0) (listConj h (fun i => p i.succ))
private theorem listConj_read (h : Nat) (p : Fin h → Formula sig B []) (η : Env M B []) :
    (listConj h p).satisfies η ↔ ∀ j, (p j).satisfies η := by
  induction h with
  | zero => exact ⟨fun _ j => Fin.elim0 j, fun _ => trivial⟩
  | succ h ih =>
    change _ ∧ _ ↔ _
    exact ⟨fun ⟨head,tail⟩ => Fin.cases head ((ih _).mp tail),
      fun h => ⟨h 0,(ih _).mpr (fun j => h j.succ)⟩⟩

private def Test.write (H : Nat) (q : Fin k → Unary) (t : Terms B) : Test k → Formula sig B []
  | .eq x y => .equal (t.num x) (t.num y)
  | .small i n => DiagramColumns.belowAt (t.num i) (t.num n)
  | .entry f i x => FiniteDiagramCode.readAt (t.num f) (DiagramColumns.pairAt (t.num i) (t.num x))
  | .inChart C x => .rel () (.cons (t.num x) (.cons (t.set (C,.field)) .nil))
  | .wo C => OrdinalChart.wellOrderAt (t.set (C,.field)) (t.set (C,.order))
  | .lt C x y => OrdinalChart.ltAt (t.set (C,.field)) (t.set (C,.order)) (t.num x) (t.num y)
  | .iso C x D y => OrdinalChart.initialIsoAt (t.set (C,.field)) (t.set (C,.order)) (t.num x)
      (t.set (D,.field)) (t.set (D,.order)) (t.num y)
  | .belowType C x D y => OrdinalChart.belowAt (t.set (C,.field)) (t.set (C,.order)) (t.num x)
      (t.set (D,.field)) (t.set (D,.order)) (t.num y)
  | .row r C x y => appTwo (ordinary H r) (t.set (C,.field)) (t.set (C,.order)) (t.num x) (t.num y)
  | .top r C x => appOne (q r) (t.set (C,.field)) (t.set (C,.order)) (t.num x)
  | .and p r => .conj (p.write H q t) (r.write H q t)
  | .imp p r => .imp (p.write H q t) (r.write H q t)
  | .allN i p => .forallE N (p.write H q (t.bindN i))
  | .someN i p => .existsE N (p.write H q (t.bindN i))
  | .allS s p => .forallE S (p.write H q (t.bindS s))
  | .truths (h := h) ps => listConj h (fun r => (ps r).write H q t)

def Entry (f i x : Num M) : Prop := FiniteDiagramCode.Reads f (pair i x)

private def Test.read (H : Nat) (q : Fin k → Unary) (t : Values M) : Test k → Prop
  | .eq x y => t.num x = t.num y
  | .small i n => DiagramColumns.below (t.num i) (t.num n)
  | .entry f i x => Entry (t.num f) (t.num i) (t.num x)
  | .inChart C x => member (t.num x) (t.chart C).field
  | .wo C => IsWellOrder (t.chart C)
  | .lt C x y => (t.chart C).lt (t.num x) (t.num y)
  | .iso C x D y => InitialIso (t.chart C) (t.num x) (t.chart D) (t.num y)
  | .belowType C x D y => Below (t.chart C) (t.num x) (t.chart D) (t.num y)
  | .row r C x y => atPair (ordinary H r) (t.chart C) (t.num x) (t.num y)
  | .top r C x => atPoint (q r) (t.chart C) (t.num x)
  | .and p r => p.read H q t ∧ r.read H q t
  | .imp p r => p.read H q t → r.read H q t
  | .allN i p => ∀ x, p.read H q (t.bindN i x)
  | .someN i p => ∃ x, p.read H q (t.bindN i x)
  | .allS s p => ∀ x, p.read H q (t.bindS s x)
  | .truths ps => ∀ r, (ps r).read H q t

private theorem correct (H : Nat) (q : Fin k → Unary) (p : Test k) (t : Terms B) (η : Env M B []) :
    (p.write H q t).satisfies η ↔ p.read H q (t.eval η) := by
  induction p generalizing B with
  | eq | inChart => rfl
  | small => exact DiagramColumns.below_read ..
  | entry => exact FiniteDiagramCode.readAt_iff ..
  | wo => exact OrdinalChart.wellOrder_read ..
  | lt => exact OrdinalChart.lt_read ..
  | iso => exact OrdinalChart.initialIso_read ..
  | belowType => exact OrdinalChart.below_read ..
  | row => exact appTwo_read ..
  | top => exact appOne_read ..
  | and p r hp hr => exact and_congr (hp t η) (hr t η)
  | imp p r hp hr => exact imp_congr (hp t η) (hr t η)
  | allN i p ih => exact forall_congr' (fun x => (ih _ _).trans (by rw [bindN_eval]))
  | someN i p ih => exact exists_congr (fun x => (ih _ _).trans (by rw [bindN_eval]))
  | allS i p ih => exact forall_congr' (fun x => (ih _ _).trans (by rw [bindS_eval]))
  | truths ps ih => exact (listConj_read _ _ _).trans (forall_congr' (fun j => ih j t η))

private def coord (i : Slot) (p : Test k) : Test k := .allN i (.imp (.small i .width) p)
private def atValue (f i x : Slot) (p : Test k) : Test k := .allN x (.imp (.entry f i x) p)

private def tuple (f : Slot) : Test k :=
  coord .index <| .someN .srcPt <| .and (.entry f .index .srcPt) (atValue f .index .dstPt (.eq .dstPt .srcPt))

private def input : Test k := .and (tuple .original) (coord .index (atValue .original .index .srcPt (.inChart .source .srcPt)))

private def output (H : Nat) : Test k :=
  .and (tuple .image) <| coord .index <| atValue .original .index .srcPt <| atValue .image .index .dstPt <|
    .and (.lt .target .dstPt .upper) <|
    .and (.imp (.belowType .source .srcPt .target .upper) (.iso .source .srcPt .target .dstPt)) <|
    .and (.truths (fun l : Fin k => .imp (.top l .source .srcPt) (.row l.val .target .dstPt .upper))) <|
    coord .otherIndex <| atValue .original .otherIndex .otherSrc <| atValue .image .otherIndex .otherDst <|
      .and (.imp (.lt .source .srcPt .otherSrc) (.lt .target .dstPt .otherDst))
        (.truths (fun l : Fin H => .imp (.row l.val .source .srcPt .otherSrc) (.row l.val .target .dstPt .otherDst)))

private def step (H k : Nat) : Test k :=
  .allS (.target,.field) <| .allS (.target,.order) <| .allN .upper <|
  .imp (.wo .target) <| .imp (.inChart .target .upper) <| .imp (.iso .base .lower .target .upper) <|
  .allS (.source,.field) <| .allS (.source,.order) <| .imp (.wo .source) <|
  .allN .width <| .allN .original <| .imp input (.someN .image (output H))

private def args : Terms [N,S,S] where
  num := fun _ => bv .here
  set := fun v => match v.2 with
    | .field => bv (.there (.there .here))
    | .order => bv (.there .here)

/-- A source tuple may lie anywhere in an arbitrary internal well-order. -/
def Tuple (n f : Num M) : Prop :=
  ∀ i, below i n → ∃ x, Entry f i x ∧ ∀ y, Entry f i y → y = x

def InChart (A : Code M) (n f : Num M) : Prop :=
  Tuple n f ∧ ∀ i, below i n → ∀ x, Entry f i x → member x A.field

/-- Pins are exactly the source coordinates whose ordinal types are below
the target point. Both equality and comparison of types use internal graphs. -/
def Copies (H : Nat) (q : Fin k → Unary) (A T : Code M) (b n f g : Num M) : Prop :=
  Tuple n g ∧ ∀ i, below i n → ∀ x, Entry f i x → ∀ y, Entry g i y →
    T.lt y b ∧ (Below A x T b → InitialIso A x T y) ∧
    (∀ l : Fin k, atPoint (q l) A x → atPair (ordinary H l.val) T y b) ∧
    ∀ j, below j n → ∀ u, Entry f j u → ∀ v, Entry g j v →
      (A.lt x u → T.lt y v) ∧ ∀ l : Fin H,
        atPair (ordinary H l.val) A x u → atPair (ordinary H l.val) T y v

def Reflects (H : Nat) (q : Fin k → Unary) (A : Code M) (a : Num M) : Prop :=
  ∀ (T : Code M) (b : Num M), IsWellOrder T → member b T.field → InitialIso A a T b →
    ∀ (W : Code M), IsWellOrder W → ∀ n f, InChart W n f → ∃ g, Copies H q W T b n f g

def next (H : Nat) (q : Fin k → Unary) : Unary := (step H k).write H q args

set_option maxRecDepth 6000 in
theorem next_read (H : Nat) (q : Fin k → Unary) (A : Code M) (a : Num M) :
    atPoint (next H q) A a ↔ Reflects H q A a := by
  apply (correct H q (step H k) args (CodedLeastTuple.pushLabel Env.empty A a)).trans
  constructor
  · intro h T b wt hb iso W ww
    exact h T.field T.order b wt hb iso W.field W.order ww
  · intro h tf to_ b wt hb iso wf wo
    exact h ⟨tf,to_⟩ b wt hb iso ⟨wf,wo⟩

/-- Row k is compiled from the already constructed rows with index < k. -/
def formula (H : Nat) (k : Nat) : Unary :=
  next H (fun l : Fin k => formula H l.val)
termination_by k

theorem formula_read (H k : Nat) (A : Code M) (a : Num M) :
    atPoint (formula H k) A a ↔ Reflects H (fun l : Fin k => formula H l.val) A a := by
  rw [formula]
  exact next_read ..

/-- The vocabulary accepted by the numerical least-diagram construction. -/
def vocabulary (H : Nat) : PositiveDiagram.Predicates H [] where
  row := fun l => ordinary H l.val
  top := fun l => formula H l.val

theorem presentationInvariant (hM : Theory.Models M Z2) (H k : Nat) {A T : Code M} {a b : Num M}
    (iso : InitialIso A a T b) : atPoint (formula H k) A a ↔ atPoint (formula H k) T b := by
  rw [formula_read,formula_read]
  constructor
  · intro h W c ww hc tc
    exact h W c ww hc (iso.trans hM tc)
  · intro h W c ww hc ac
    exact h W c ww hc ((iso.symm hM).trans hM ac)

end Z2BM4.FormalEndpoint
