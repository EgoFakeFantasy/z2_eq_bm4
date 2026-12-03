import Z2BM4.Source.SchemaChallenge
import Z2BM4.Source.Foundation.Logic.FirstOrder.Derivation.Core

/-! A row-recursion step in the Hilbert language of Z₂. Tuple length is an
object number. Tuples use a single number coding the two parameters of Gödel’s β function.
Only the label order and the history are set parameters. -/
namespace Z2BM4.DiagramFormula
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1StructuralExample (SortName)

abbrev N := SortName.num
abbrev S := SortName.set
abbrev NT (B F : SortContext sig) := Term sig B F N
abbrev ST (B F : SortContext sig) := Term sig B F S

private inductive NumVar | lower | upper | rowIndex | height | length | firstIndex | secondIndex | testRow | oldFirst | oldSecond | newFirst | newSecond | originalCode | imageCode deriving DecidableEq

universe u₁ u₂
private def replace {I : Type u₁} {V : Type u₂} [DecidableEq I] (env : I → V) (i : I) (v : V) (j : I) :=
  if j = i then v else env j

private inductive Test
  | eq (a b : NumVar)
  | small (a b : NumVar)
  | less (x y : NumVar)
  | atIndex (code i x : NumVar)
  | row (l x y : NumVar)
  | conj (p q : Test) | imp (p q : Test)
  | allN (i : NumVar) (p : Test) | someN (i : NumVar) (p : Test)

private def add (x y : NT B F) : NT B F := Term.app (σ := sig) Func.add (.cons x (.cons y .nil))
private def succ (x : NT B F) : NT B F := Term.app (σ := sig) Func.succ (.cons x .nil)
private def mul (x y : NT B F) : NT B F := Term.app (σ := sig) Func.mul (.cons x (.cons y .nil))
private def pair (x y : NT B F) : NT B F := add (mul (add x y) (add x y)) x
private def member (x : NT B F) (s : ST B F) : Formula sig B F := .rel () (.cons x (.cons s .nil))
private def numLess (x y : NT B F) : Formula sig B F :=
  .existsE N (.equal (add (x.weakenBound N) (succ (.bvar .here))) (y.weakenBound N))

/-- The two arithmetic graphs use the pairing convention and β modulus of
BMS-Well-Ordering-Lean's PrimitiveFormulas. -/
private def pairIs (x y code : NT B F) : Formula sig B F :=
  .disj (.conj (numLess x y) (.equal (add (mul y y) x) code))
    (.conj (.neg (numLess x y)) (.equal (add (add (mul x x) x) y) code))

private def shift2 (x : NT B F) : NT (N::N::B) F := (x.weakenBound N).weakenBound N

private def beta (b c i v : NT B F) : Formula sig B F :=
  let m := succ (mul (succ (shift2 i)) (shift2 c))
  .existsE N (.existsE N (.conj
    (.equal (shift2 b) (add (mul (.bvar (.there .here)) m) (shift2 v)))
    (.equal (add (shift2 v) (succ (.bvar .here))) m)))

def entry (code i v : NT B F) : Formula sig B F :=
  let b : NT (N::N::B) F := .bvar (.there .here)
  let c : NT (N::N::B) F := .bvar .here
  .existsE N (.existsE N (.conj (pairIs b c (shift2 code)) (beta b c (shift2 i) (shift2 v))))

private structure Terms (B F : SortContext sig) where
  num : NumVar → NT B F
  order : ST B F
  history : ST B F
  level : NT B F
  pivot : NT B F

private def Terms.lift (env : Terms B F) (s : SortName) : Terms (s::B) F :=
  ⟨fun i => (env.num i).weakenBound s,
    env.order.weakenBound s,env.history.weakenBound s,env.level.weakenBound s,env.pivot.weakenBound s⟩
private def Terms.numBinder (env : Terms B F) (i : NumVar) : Terms (N::B) F :=
  {env.lift N with num := replace (env.lift N).num i (.bvar .here)}
/-- A numerical tuple decoder may use any formula of the two-sorted language. -/
abbrev EntrySyntax := ∀ {B F : SortContext sig}, NT B F → NT B F → NT B F → Formula sig B F

private def Test.write (lookup : EntrySyntax) (p : Test) (env : Terms B F) : Formula sig B F := match p with
  | .eq a b => .equal (env.num a) (env.num b)
  | .small a b => numLess (env.num a) (env.num b)
  | .less a b => member (pair (env.num a) (env.num b)) env.order
  | .atIndex code i x => lookup (env.num code) (env.num i) (env.num x)
  | .row l x y =>
    let yl := env.num y
    let k := env.num l
    .conj (.disj (member (pair yl env.pivot) env.order)
      (.conj (.equal yl env.pivot) (numLess k env.level)))
      (member (pair k (pair (env.num x) yl)) env.history)
  | .conj p q => .conj (p.write lookup env) (q.write lookup env)
  | .imp p q => .imp (p.write lookup env) (q.write lookup env)
  | .allN i p => .forallE N (p.write lookup (env.numBinder i))
  | .someN i p => .existsE N (p.write lookup (env.numBinder i))

/-- A tuple has exactly one value at each of its internal indices. Outside
the specified length the entries are immaterial. -/
private def tuple (s : NumVar) : Test :=
  .allN .firstIndex (.imp (.small .firstIndex .length) (.someN .oldFirst (.conj (.atIndex s .firstIndex .oldFirst)
    (.allN .oldSecond (.imp (.atIndex s .firstIndex .oldSecond) (.eq .oldSecond .oldFirst))))))

private def atValue (s : NumVar) (i x : NumVar) (body : Test) : Test :=
  .allN x (.imp (.atIndex s i x) body)
private def atCoord (i : NumVar) (body : Test) : Test :=
  .allN i (.imp (.small i .length) body)

private def input : Test := .conj (tuple .originalCode) <|
  atCoord .firstIndex <| atValue .originalCode .firstIndex .oldFirst <| (.less .oldFirst .upper)

private def output : Test := .conj (tuple .imageCode) <|
  atCoord .firstIndex <| atValue .originalCode .firstIndex .oldFirst <| atValue .imageCode .firstIndex .newFirst <|
    .conj (.less .newFirst .lower) <| .conj (.imp (.less .oldFirst .lower) (.eq .newFirst .oldFirst)) <| .conj
      (.allN .testRow (.imp (.small .testRow .rowIndex) (.imp (.row .testRow .oldFirst .upper) (.row .testRow .newFirst .lower)))) <|
      atCoord .secondIndex <| atValue .originalCode .secondIndex .oldSecond <| atValue .imageCode .secondIndex .newSecond <|
        .conj (.imp (.less .oldFirst .oldSecond) (.less .newFirst .newSecond))
          (.allN .testRow (.imp (.small .testRow .height) (.imp (.row .testRow .oldFirst .oldSecond) (.row .testRow .newFirst .newSecond))))

private def step : Test := .conj (.less .lower .upper) <| .conj (.small .rowIndex .height) <|
  .allN .length <| .allN .originalCode <| .imp input (.someN .imageCode output)

abbrev Parameters : SortContext sig := [N,N,N,S,S]
private def args : Terms [] (N :: Parameters) where
  num
    | .lower => .fvar .here
    | .upper => .fvar (.there .here)
    | .rowIndex => .fvar (.there (.there .here))
    | .height => .fvar (.there (.there (.there .here)))
    | _ => .fvar .here
  order := .fvar (.there (.there (.there (.there .here))))
  history := .fvar (.there (.there (.there (.there (.there .here)))))
  level := .fvar (.there (.there .here))
  pivot := .fvar (.there .here)

/-- Free variables, in order, are the proposed lower endpoint, upper endpoint,
row, height bound, order graph and history graph. -/
def rowStepWith (lookup : EntrySyntax) : OpenFormula sig (N :: Parameters) := step.write lookup args

/-- Arithmetic version using the β function. -/
abbrev rowStep : OpenFormula sig (N :: Parameters) := rowStepWith @entry

def numberQuantifiers {B F : SortContext sig} : Formula sig B F → Bool
  | .forallE SortName.num φ | .existsE SortName.num φ => numberQuantifiers φ
  | .forallE SortName.set _ | .existsE SortName.set _ => false
  | .neg φ => numberQuantifiers φ
  | .conj φ ψ | .disj φ ψ | .imp φ ψ | .iff φ ψ => numberQuantifiers φ && numberQuantifiers ψ
  | .truth | .falsum | .rel .. | .equal .. => true

theorem rowStep_numberQuantifiers : numberQuantifiers rowStep = true := rfl

/-- The axiom of comprehension gives one object-level derivation for the
whole next row, including every tuple length quantified over in rowStep. -/
def constructRow : HilbertDerivation Z2 []
    ((Metatheory.Formula.forall_close (Item1Comprehension.comprehension language.toMembership rowStep)).fromSentence) :=
  .theory_axiom (.comprehension rowStep)


section Reading

universe u
variable {M : Structure.{0,0,0,u} sig}
private abbrev Num (M : Structure.{0,0,0,u} sig) := M.Carrier N
private abbrev SetVal (M : Structure.{0,0,0,u} sig) := M.Carrier S

private def plus (x y : Num M) : Num M := M.funcInterp Func.add (.cons x (.cons y .nil))
private def times (x y : Num M) : Num M := M.funcInterp Func.mul (.cons x (.cons y .nil))
private def next (x : Num M) : Num M := M.funcInterp Func.succ (.cons x .nil)
private def packed (x y : Num M) : Num M := plus (times (plus x y) (plus x y)) x
private def contains (s : SetVal M) (x : Num M) := M.relInterp () (.cons x (.cons s .nil))
private def indexLess (x y : Num M) := ∃ d, plus x (next d) = y
def labelLess (o : SetVal M) (x y : Num M) := contains o (packed x y)
def historyEntry (history : SetVal M) (l x y : Num M) := contains history (packed l (packed x y))
def precedesStage (o : SetVal M) (b k l y : Num M) : Prop :=
  labelLess o y b ∨ (y = b ∧ indexLess l k)

private def pairValue (b c q : Num M) : Prop :=
  (indexLess b c ∧ plus (times c c) b = q) ∨
    (¬indexLess b c ∧ plus (plus (times b b) b) c = q)

private def betaValue (b c i v : Num M) : Prop :=
  let m := next (times (next i) c)
  ∃ q d, b = plus (times q m) v ∧ plus v (next d) = m

/-- The entry relation refers only to arithmetic operations of the model. -/
def EntryValue (code i v : M.Carrier N) : Prop :=
  ∃ b c, pairValue b c code ∧ betaValue b c i v

private theorem small_read (η : Env M B F) (x y : NT B F) :
    (numLess x y).satisfies η ↔ indexLess (x.eval η) (y.eval η) := by
  simp only [numLess,Formula.satisfies,add,succ,Term.eval,Arguments.eval,Term.eval_weakenBound]
  rfl

private theorem beta_read (η : Env M B F) (b c i v : NT B F) :
    (beta b c i v).satisfies η ↔ betaValue (b.eval η) (c.eval η) (i.eval η) (v.eval η) := by
  simp only [beta,Formula.satisfies,add,succ,mul,Term.eval,Arguments.eval,shift2,Term.eval_weakenBound]
  rfl

theorem entry_read (η : Env M B F) (code i v : NT B F) :
    (entry code i v).satisfies η ↔ EntryValue (code.eval η) (i.eval η) (v.eval η) := by
  simp only [entry,Formula.satisfies,pairIs,small_read,beta_read,shift2,Term.eval_weakenBound,
    add,mul,Term.eval,Arguments.eval]
  rfl

abbrev EntryRelation (M : Structure.{0,0,0,u} sig) := Num M → Num M → Num M → Prop

/-- The formula and relation decode the same entry under every assignment. -/
def Decodes (lookup : EntrySyntax) (rel : EntryRelation M) : Prop :=
  ∀ {B F} (η : Env M B F) (f i x : NT B F),
    (lookup f i x).satisfies η ↔ rel (f.eval η) (i.eval η) (x.eval η)

private def Test.read (rel : EntryRelation M) (p : Test) (num : NumVar → Num M) (order : Num M → Num M → Prop)
    (edges : Num M → Num M → Num M → Prop) : Prop := match p with
  | .eq a b => num a = num b
  | .small a b => indexLess (num a) (num b)
  | .less x y => order (num x) (num y)
  | .atIndex s i x => rel (num s) (num i) (num x)
  | .row l x y => edges (num l) (num x) (num y)
  | .conj p q => p.read rel num order edges ∧ q.read rel num order edges
  | .imp p q => p.read rel num order edges → q.read rel num order edges
  | .allN i p => ∀ x, p.read rel (replace num i x) order edges
  | .someN i p => ∃ x, p.read rel (replace num i x) order edges

private def Terms.active (env : Terms B F) (η : Env M B F) (l x y : Num M) :=
  precedesStage (env.order.eval η) (env.pivot.eval η) (env.level.eval η) l y ∧ historyEntry (env.history.eval η) l x y

private theorem Test.correct (lookup : EntrySyntax) (rel : EntryRelation M) (reads : Decodes lookup rel)
    (p : Test) (env : Terms B F) (η : Env M B F) :
    (p.write lookup env).satisfies η ↔
      p.read rel (fun i => (env.num i).eval η) (labelLess (env.order.eval η)) (env.active η) := by
  induction p generalizing B F with
  | eq | less => rfl
  | small => exact small_read ..
  | atIndex => exact reads ..
  | row => simp only [Test.write,Formula.satisfies,small_read]; rfl
  | conj p q hp hq => exact and_congr (hp env η) (hq env η)
  | imp p q hp hq => exact imp_congr (hp env η) (hq env η)
  | allN i p ih | someN i p ih =>
    first | apply forall_congr' | apply exists_congr
    intro x
    have h := ih (env.numBinder i) (η.pushBound (sort := N) x)
    have nums : (fun j => ((env.numBinder i).num j).eval (η.pushBound (sort := N) x)) =
        replace (fun j => (env.num j).eval η) i x := by
      funext j
      by_cases eq : j = i
      · subst j; simp only [Terms.numBinder,replace]; rfl
      · simp only [Terms.numBinder,replace,if_neg eq,Terms.lift,Term.eval_weakenBound]
    have edgeEq : (env.numBinder i).active (η.pushBound (sort := N) x) = env.active η := by
      funext l u v
      simp only [Terms.active,Terms.numBinder,Terms.lift,Term.eval_weakenBound]
    rw [nums,edgeEq] at h
    simpa only [Terms.numBinder,Terms.lift,Term.eval_weakenBound] using h

def assignment (a b k h : M.Carrier N) (o hist : M.Carrier S) : Env M [] (N :: Parameters) :=
  ((((((Env.empty (M := M)).pushFree (sort := S) hist).pushFree (sort := S) o).pushFree (sort := N) h).pushFree
    (sort := N) k).pushFree (sort := N) b).pushFree (sort := N) a

/-- Agreement on the strict predecessors of (b,k) suffices for computing
the next row. This includes every internal tuple length and every lower
endpoint a. No well-foundedness of the model's external carrier is used. -/
theorem rowStepWith_local (lookup : EntrySyntax) (rel : EntryRelation M) (reads : Decodes lookup rel)
    (a b k h : M.Carrier N) (o history other : M.Carrier S)
    (agree : ∀ l x y, precedesStage o b k l y → (historyEntry history l x y ↔ historyEntry other l x y)) :
    (rowStepWith lookup).satisfies (assignment a b k h o history) ↔
      (rowStepWith lookup).satisfies (assignment a b k h o other) := by
  have eq : (fun l x y => precedesStage o b k l y ∧ historyEntry history l x y) =
      (fun l x y => precedesStage o b k l y ∧ historyEntry other l x y) :=
    funext fun l => funext fun x => funext fun y => propext (and_congr_right (agree l x y))
  rw [rowStepWith,Test.correct lookup rel reads,Test.correct lookup rel reads]
  change step.read rel _ (labelLess o) (fun l x y => precedesStage o b k l y ∧ historyEntry history l x y) ↔
    step.read rel _ (labelLess o) (fun l x y => precedesStage o b k l y ∧ historyEntry other l x y)
  rw [eq]
  have same : (fun i => (args.num i).eval (assignment a b k h o history)) =
      (fun i => (args.num i).eval (assignment a b k h o other)) := by funext i; cases i <;> rfl
  rw [same]

/-- The order parameter is only queried at pairs. Different reals coding
the same strict relation therefore give the same recursion value. -/
theorem rowStepWith_order_congr (lookup : EntrySyntax) (rel : EntryRelation M) (reads : Decodes lookup rel)
    (a b k h : M.Carrier N) (o o' history : M.Carrier S)
    (order : ∀ x y, labelLess o x y ↔ labelLess o' x y) :
    (rowStepWith lookup).satisfies (assignment a b k h o history) ↔
      (rowStepWith lookup).satisfies (assignment a b k h o' history) := by
  have orderEq : labelLess o = labelLess o' :=
    funext fun x => funext fun y => propext (order x y)
  have stages : precedesStage o b k = precedesStage o' b k := by
    unfold precedesStage
    rw [orderEq]
  rw [rowStepWith,Test.correct lookup rel reads,Test.correct lookup rel reads]
  change step.read rel _ (labelLess o) (fun l x y => precedesStage o b k l y ∧ historyEntry history l x y) ↔
    step.read rel _ (labelLess o') (fun l x y => precedesStage o' b k l y ∧ historyEntry history l x y)
  rw [orderEq,stages]
  have same : (fun i => (args.num i).eval (assignment a b k h o history)) =
      (fun i => (args.num i).eval (assignment a b k h o' history)) := by funext i; cases i <;> rfl
  rw [same]

theorem rowStep_local (a b k h : Num M) (o H K : SetVal M)
    (agree : ∀ l x y, precedesStage o b k l y → (historyEntry H l x y ↔ historyEntry K l x y)) :
    rowStep.satisfies (assignment a b k h o H) ↔ rowStep.satisfies (assignment a b k h o K) :=
  rowStepWith_local @entry EntryValue (fun η => entry_read η) a b k h o H K agree

theorem rowStep_order_congr (a b k h : Num M) (o o' H : SetVal M)
    (order : ∀ x y, labelLess o x y ↔ labelLess o' x y) :
    rowStep.satisfies (assignment a b k h o H) ↔ rowStep.satisfies (assignment a b k h o' H) :=
  rowStepWith_order_congr @entry EntryValue (fun η => entry_read η) a b k h o o' H order

/-- Numerical positions use the model's own strict arithmetic order. -/
def indexBelow (i n : Num M) : Prop := indexLess i n

/-- A single numerical tuple code supplies a unique value at each internal
position below n. Values at positions outside the tuple are irrelevant. -/
def TupleWith (rel : EntryRelation M) (n f : Num M) : Prop :=
  ∀ i, indexBelow i n → ∃ x, rel f i x ∧ ∀ y, rel f i y → y = x

def TupleBelowWith (rel : EntryRelation M) (lt : Num M → Num M → Prop) (n f b : Num M) : Prop :=
  TupleWith rel n f ∧ ∀ i, indexBelow i n → ∀ x, rel f i x → lt x b

/-- The two codes use the same index set. Each image is below a, every
input already below a is fixed, and the specified interior and boundary
edges are preserved. The last two variables of e are the endpoints. -/
def CopiesWith (rel : EntryRelation M) (lt : Num M → Num M → Prop) (e : Num M → Num M → Num M → Prop)
    (h k a b n f g : Num M) : Prop :=
  TupleWith rel n g ∧ ∀ i, indexBelow i n → ∀ x, rel f i x → ∀ y, rel g i y →
    lt y a ∧ (lt x a → y = x) ∧ (∀ l, indexBelow l k → e l x b → e l y a) ∧
    ∀ j, indexBelow j n → ∀ u, rel f j u → ∀ v, rel g j v →
      (lt x u → lt y v) ∧ ∀ l, indexBelow l h → e l x u → e l y v

def CodedReflectsWith (rel : EntryRelation M) (lt : Num M → Num M → Prop) (e : Num M → Num M → Num M → Prop)
    (h k a b : Num M) : Prop :=
  ∀ n f, TupleBelowWith rel lt n f b → ∃ g, CopiesWith rel lt e h k a b n f g

private theorem rowStep_guarded (lookup : EntrySyntax) (rel : EntryRelation M) (reads : Decodes lookup rel)
    (a b k h : Num M) (o H : SetVal M) :
    (rowStepWith lookup).satisfies (assignment a b k h o H) ↔ labelLess o a b ∧ indexBelow k h ∧
      CodedReflectsWith rel (labelLess o) (fun l x y => precedesStage o b k l y ∧ historyEntry H l x y) h k a b := by
  rw [rowStepWith,Test.correct lookup rel reads]
  rfl

/-- Reading of the actual recursion step, with plain history
edges. All recursion-stage guards hold at the places the formula tests. -/
theorem rowStepWith_copy (lookup : EntrySyntax) (rel : EntryRelation M) (reads : Decodes lookup rel)
    (a b k h : Num M) (o H : SetVal M)
    (trans : ∀ {x y z}, labelLess o x y → labelLess o y z → labelLess o x z) :
    (rowStepWith lookup).satisfies (assignment a b k h o H) ↔ labelLess o a b ∧ indexBelow k h ∧
      CodedReflectsWith rel (labelLess o) (historyEntry H) h k a b := by
  rw [rowStep_guarded lookup rel reads]
  apply and_congr_right
  intro ab
  apply and_congr_right
  intro _
  constructor
  · intro c n f source
    obtain ⟨g,tg,all⟩ := c n f source
    refine ⟨g,tg,?_⟩
    intro i hi x fx y gy
    obtain ⟨ya,fix,bound,inside⟩ := all i hi x fx y gy
    refine ⟨ya,fix,fun l lk edge => (bound l lk ⟨.inr ⟨rfl,lk⟩,edge⟩).2,?_⟩
    intro j hj u fu v gv
    obtain ⟨order,edges⟩ := inside j hj u fu v gv
    exact ⟨order,fun l lh edge => (edges l lh ⟨.inl (source.2 j hj u fu),edge⟩).2⟩
  · intro c n f source
    obtain ⟨g,tg,all⟩ := c n f source
    refine ⟨g,tg,?_⟩
    intro i hi x fx y gy
    obtain ⟨ya,fix,bound,inside⟩ := all i hi x fx y gy
    refine ⟨ya,fix,fun l lk edge => ⟨.inl ab,bound l lk edge.2⟩,?_⟩
    intro j hj u fu v gv
    obtain ⟨order,edges⟩ := inside j hj u fu v gv
    have vb := trans (all j hj u fu v gv).1 ab
    exact ⟨order,fun l lh edge => ⟨.inl vb,edges l lh edge.2⟩⟩

abbrev Tuple := @TupleWith M EntryValue
abbrev TupleBelow := @TupleBelowWith M EntryValue
abbrev Copies := @CopiesWith M EntryValue
abbrev CodedReflects := @CodedReflectsWith M EntryValue

theorem rowStep_copy (a b k h : Num M) (o H : SetVal M)
    (trans : ∀ {x y z}, labelLess o x y → labelLess o y z → labelLess o x z) :
    rowStep.satisfies (assignment a b k h o H) ↔ labelLess o a b ∧ indexBelow k h ∧
      CodedReflects (labelLess o) (historyEntry H) h k a b :=
  rowStepWith_copy @entry EntryValue (fun η => entry_read η) a b k h o H trans

end Reading

end Z2BM4.DiagramFormula
