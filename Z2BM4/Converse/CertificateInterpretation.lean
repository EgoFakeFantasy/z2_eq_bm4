import Z2BM4.Converse.CertificateSyntax
import Z2BM4.Converse.CodedRepresentation

/-! Formulas with named numerical slots for interpreting a copy certificate
in a fixed chart. Each quantifier binds one slot in its own scope. -/
namespace Z2BM4.CertificateInterpretation
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real below pair column member zero succ)
universe u
set_option linter.constructorNameAsVariable false
variable {M : Structure.{0,0,0,u} sig}

inductive V where
  | addr | value | base | width | height | bits | word | key | stage | proof | item
  | k | a | b | n | m | lo | hi | ix | sym | actual | j | v | out | lower | upper | A | B
  | trial | alt | tag | x | y | X | Y | z | s | f
  deriving DecidableEq, Inhabited

inductive P where | field | order | hist | table | extra deriving DecidableEq, Inhabited
inductive T where | var (v : V) | zero | succ (t : T) | pair (a b : T)
instance : Coe V T := ⟨T.var⟩
namespace T
def code : T → T → T → T → T → T → T → T := fun k a b n m l h => pair k (pair a (pair b (pair (pair n l) (pair m h))))
def request := code (.var .k) (.var .a) (.var .b) (.var .n) (.var .m) (.var .lo) (.var .hi)
def col (i : T) := succ (pair zero i)
def image (r j : T) := succ (pair (succ zero) (pair r j))
def fact (s x y : T) := pair zero (pair s (pair x y))
def ready (r : T) := pair (succ zero) r
end T

inductive Test where
  | eq (x y : T) | small (x y : T) | beta (f i x : T) | entry (f i x : T)
  | col (g : P) (i x : T) | mem (g : P) (x : T)
  | tuple (n f : T)
  | witness (k a b n m lo hi out : T)
  | and (p q : Test) | or (p q : Test) | iff (p q : Test) | imp (p q : Test)
  | neg (p : Test) | all (v : V) (p : Test) | ex (v : V) (p : Test)

structure Values (M : Structure.{0,0,0,u} sig) where
  n : V → Num M
  p : P → Real M

structure Terms (B F : SortContext sig) where
  n : V → NT B F
  p : P → DiagramFormula.ST B F

def Values.atVar (e : Values M) (i : V) (x : Num M) : Values M :=
  {e with n := fun j => if j=i then x else e.n j}

def Terms.bind (e : Terms B F) (i : V) : Terms (N::B) F :=
  ⟨fun j => if j=i then .bvar .here else (e.n j).weakenBound N,fun j => (e.p j).weakenBound N⟩

def Terms.eval (t : Terms B F) (η : Env M B F) : Values M := ⟨fun v => (t.n v).eval η,fun p => (t.p p).eval η⟩

theorem bind_read (t : Terms B F) (η : Env M B F) (i : V) (x : Num M) :
    (t.bind i).eval (η.pushBound x) = (t.eval η).atVar i x := by
  unfold Terms.eval Terms.bind Values.atVar
  congr 1
  · funext j; split <;> simp_all [Term.eval_weakenBound]
    rfl
  · funext j; exact Term.eval_weakenBound ..

def T.val (e : Values M) : T → Num M
  | .var i => e.n i | .zero => DiagramColumns.zero M | .succ t => DiagramColumns.succ (t.val e) | .pair t s => DiagramColumns.pair (t.val e) (s.val e)

def T.term (e : Terms B F) : T → NT B F
  | .var i => e.n i | .zero => Term.app (σ := sig) Func.zero .nil
  | .succ t => Term.app (σ := sig) Func.succ (.cons (t.term e) .nil)
  | .pair t s => DiagramColumns.pairAt (t.term e) (s.term e)

theorem T.read (a : T) (e : Terms B F) (η : Env M B F) : (a.term e).eval η = a.val (e.eval η) := by
  induction a with
  | var | zero => rfl
  | succ t ih => exact congrArg DiagramColumns.succ ih
  | pair s t hs ht => exact (congrArg (DiagramColumns.pair · _) hs).trans (congrArg (DiagramColumns.pair _) ht)

def Test.holds (e : Values M) : Test → Prop
  | .eq x y => x.val e = y.val e | .small x y => below (x.val e) (y.val e)
  | .beta f i x => CertificateSyntax.Beta (f.val e) (i.val e) (x.val e)
  | .entry f i x => GraphRow.EntryValue (f.val e) (i.val e) (x.val e)
  | .col p x y => column (e.p p) (x.val e) (y.val e) | .mem p x => member (x.val e) (e.p p)
  | .tuple n f => GraphRow.Tuple (n.val e) (f.val e)
  | .witness k a b n m l h v => ReflectionBlock.Witness ⟨e.p .field,e.p .order⟩ (e.p .hist)
      (k.val e) (a.val e) (b.val e) (n.val e) (m.val e) (l.val e) (h.val e) (v.val e)
  | .and p q => p.holds e ∧ q.holds e | .or p q => p.holds e ∨ q.holds e | .iff p q => p.holds e ↔ q.holds e
  | .imp p q => p.holds e → q.holds e | .neg p => ¬p.holds e
  | .all i p => ∀ x, p.holds (e.atVar i x) | .ex i p => ∃ x, p.holds (e.atVar i x)

def Test.form (e : Terms B F) : Test → Formula sig B F
  | .eq x y => .equal (x.term e) (y.term e) | .small x y => DiagramColumns.belowAt (x.term e) (y.term e)
  | .beta f i x => DiagramFormula.entry (f.term e) (i.term e) (x.term e)
  | .entry f i x => GraphRow.entry (f.term e) (i.term e) (x.term e)
  | .col p x y => DiagramColumns.columnAt (e.p p) (x.term e) (y.term e)
  | .mem p x => .rel () (.cons (x.term e) (.cons (e.p p) .nil))
  | .tuple n f => GraphRow.tupleAt (n.term e) (f.term e)
  | .witness k a b n m l h v => BlockIteration.witnessAt (e.p .field) (e.p .order) (e.p .hist)
      (k.term e) (a.term e) (b.term e) (n.term e) (m.term e) (l.term e) (h.term e) (v.term e)
  | .and p q => .conj (p.form e) (q.form e) | .or p q => .disj (p.form e) (q.form e)
  | .iff p q => .iff (p.form e) (q.form e) | .imp p q => .imp (p.form e) (q.form e)
  | .neg p => .neg (p.form e)
  | .all i p => .forallE N (p.form (e.bind i)) | .ex i p => .existsE N (p.form (e.bind i))

theorem Test.read (p : Test) (e : Terms B F) (η : Env M B F) :
    (p.form e).satisfies η ↔ p.holds (e.eval η) := by
  induction p generalizing B with
  | eq | small | beta | entry | col | mem | tuple | witness =>
    simp only [Test.form,Test.holds,DiagramColumns.below_read,DiagramFormula.entry_read,GraphRow.entry_read,
      DiagramColumns.column_read,GraphRow.tuple_read,BlockIteration.witness_read,Formula.satisfies,Arguments.eval,T.read]
    all_goals rfl
  | and _ _ h g => exact and_congr (h e η) (g e η)
  | or _ _ h g => exact or_congr (h e η) (g e η)
  | iff _ _ h g => exact iff_congr (h e η) (g e η)
  | imp _ _ h g => exact imp_congr (h e η) (g e η)
  | neg _ h => exact not_congr (h e η)
  | all v p ih => exact forall_congr' fun x => (ih _ _).trans (by rw [bind_read])
  | ex v p ih => exact exists_congr fun x => (ih _ _).trans (by rw [bind_read])


inductive Slot where | num (i : V) | set (i : P) deriving DecidableEq
def Slot.sort : Slot → sig.SortSymbol | .num _ => N | .set _ => S
def Slot.get (e : Values M) : (s : Slot) → M.Carrier s.sort
  | .num i => e.n i | .set i => e.p i

private def loc (s : Slot) : (xs : List Slot) → s ∈ xs → Variable (xs.map Slot.sort) s.sort
  | [],h => nomatch h
  | t::ts,h => if eq : s=t then eq ▸ .here else .there (loc s ts (List.mem_cons.mp h |>.resolve_left eq))

private def quoteEnv (e : Values M) : (xs : List Slot) → Env M [] (xs.map Slot.sort)
  | [] => Env.empty | t::ts => (quoteEnv e ts).pushFree (e |> t.get)

private theorem loc_eval (e : Values M) {s : Slot} (xs : List Slot) (h : s ∈ xs) :
    (quoteEnv e xs).freeVal (loc s xs h) = s.get e := by
  induction xs with
  | nil => cases h
  | cons t ts ih =>
    by_cases eq : s=t
    · subst t; simp [loc,quoteEnv,Env.pushFree,Assignment.push]
    · simpa [loc,eq,quoteEnv,Env.pushFree,Assignment.push] using ih ((List.mem_cons.mp h).resolve_left eq)

private def slots : List Slot :=
  (List.map Slot.num [V.addr,.value,.base,.width,.height,.bits,.word,.key,.stage,.proof,.item,.k,.a,.b,.n,.m,.lo,.hi,
    .ix,.sym,.actual,.j,.v,.out,.lower,.upper,.A,.B,.trial,.alt,.tag,.x,.y,.X,.Y,.z,.s,.f]) ++
  (List.map Slot.set [P.field,.order,.hist,.table,.extra])

private theorem present (s : Slot) : s ∈ slots := by
  cases s with
  | num i => cases i <;> decide
  | set i => cases i <;> decide

abbrev Reified (e : Values M) := ∃ (F : SortContext sig) (t : Terms [] F) (η : Env M [] F), t.eval η = e

theorem quote (e : Values M) : Reified e := by
  refine ⟨_,⟨fun i => .fvar (loc (.num i) slots (present _)),fun i => .fvar (loc (.set i) slots (present _))⟩,
    quoteEnv e slots,?_⟩
  cases e with
  | mk n p =>
    unfold Terms.eval
    congr 1
    · funext i; exact loc_eval _ slots (present (.num i))
    · funext i; exact loc_eval _ slots (present (.set i))

def Terms.freeN (t : Terms [] F) (i : V) : Terms [] (N::F) :=
  ⟨fun j => if j=i then .fvar .here else (t.n j).weakenFree N, fun j => (t.p j).weakenFree N⟩
def Terms.freeS (t : Terms [] F) (i : P) : Terms [] (S::F) :=
  ⟨fun j => (t.n j).weakenFree S,fun j => if j=i then .fvar .here else (t.p j).weakenFree S⟩
def Values.atSet (e : Values M) (i : P) (g : Real M) : Values M :=
  {e with p := fun j => if j=i then g else e.p j}

theorem freeN_read (t : Terms [] F) (η : Env M [] F) (i : V) (x : Num M) :
    (t.freeN i).eval (η.pushFree x) = (t.eval η).atVar i x := by
  unfold Terms.eval Terms.freeN Values.atVar
  congr 1
  · funext j; split <;> simp_all [Term.eval_weakenFree]; rfl
  · funext j; exact Term.eval_weakenFree ..
theorem freeS_read (t : Terms [] F) (η : Env M [] F) (i : P) (x : Real M) :
    (t.freeS i).eval (η.pushFree x) = (t.eval η).atSet i x := by
  unfold Terms.eval Terms.freeS Values.atSet
  congr 1
  · funext j; exact Term.eval_weakenFree ..
  · funext j; split <;> simp_all [Term.eval_weakenFree]; rfl

theorem realOf (hM : Theory.Models M Z2) (φ : Test) (e : Values M) (i : V) :
    ∃ G : Real M, ∀ v, member v G ↔ φ.holds (e.atVar i v) := by
  obtain ⟨F,t,η,rfl⟩ := quote e
  obtain ⟨G,g⟩ := DiagramColumns.comprehension_read (φ.form (t.freeN i)) (hM _ (.comprehension _)) η
  exact ⟨G,fun v => (g v).trans ((φ.read _ _).trans (by rw [freeN_read]))⟩

theorem graphOf (hM : Theory.Models M Z2) (φ : Test) (e : Values M) (i j : V) :
    ∃ G : Real M, ∀ x y, column G x y ↔ φ.holds ((e.atVar j y).atVar i x) := by
  obtain ⟨F,t,η,rfl⟩ := quote e
  obtain ⟨G,g⟩ := FirstGap.graphOfFormula hM (φ.form ((t.freeN j).freeN i)) η
  exact ⟨G,fun x y => (g x y).trans ((φ.read _ _).trans (by rw [freeN_read,freeN_read]))⟩

theorem induction (hM : Theory.Models M Z2) (φ : Test) (e : Values M) (i : V) (Q : Num M → Prop)
    (spec : ∀ n, φ.holds (e.atVar i n) ↔ Q n) (base : Q (zero M)) (step : ∀ n, Q n → Q (succ n)) : ∀ n, Q n := by
  obtain ⟨F,t,η,rfl⟩ := quote e
  apply DiagramColumns.inductionOnFormula hM (φ.form (t.freeN i)) η Q _ base step
  exact fun n => (φ.read _ _).trans (by rw [freeN_read]; exact spec n)

end Z2BM4.CertificateInterpretation
