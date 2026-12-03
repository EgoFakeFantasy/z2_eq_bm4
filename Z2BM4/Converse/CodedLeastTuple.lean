import Z2BM4.Converse.LeastRealization
import Z2BM4.Converse.OrdinalChart

/-! A tuple of ordinal types uses one real. Its first two columns give the
field and order of a common well-order. Column two records the address of
each tuple entry. The ordinal at an address is its strict initial segment.
Minimizing over realizer codes allows the common well-order to change. -/
namespace Z2BM4.CodedLeastTuple
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Real Num member column columnAt pair pairAt below)
open OrdinalChart (Code InitialIso Below Minimum)
open LeastRealization (STerm At AtPair Tests)

universe u
variable {M : Structure.{0,0,0,u} sig}
private abbrev n0 {B F} : NT B F := .app (σ := sig) Func.zero .nil
private abbrev next {B F} (x : NT B F) : NT B F := .app (σ := sig) Func.succ (.cons x .nil)
private abbrev z := DiagramColumns.zero
private abbrev s {M : Structure.{0,0,0,u} sig} := @DiagramColumns.succ M
private abbrev wk {B F : SortContext sig} {sort} (t : Term sig B F sort) := t.weakenBound N
private abbrev bv {B F : SortContext sig} {sort} (v : Variable B sort) : Term sig B F sort := .bvar v
private abbrev fv {B F : SortContext sig} {sort} (v : Variable F sort) : Term sig B F sort := .fvar v
private abbrev memAt (x : NT B F) (A : STerm B F) : Formula sig B F :=
  .rel () (.cons x (.cons A .nil))

private def slice (t : STerm B F) (k : NT B F) (a : STerm B F) : Formula sig B F :=
  .forallE N (.iff (memAt (bv .here) (wk a)) (columnAt (wk t) (wk k) (bv .here)))

def address (t : STerm B F) (i a : NT B F) : Formula sig B F :=
  columnAt t (next (next n0)) (pairAt i a)

private theorem evalPair (i j : NT B F) (η : Env M B F) :
    (pairAt i j).eval η = pair (i.eval η) (j.eval η) := rfl

theorem address_read (t : STerm B F) (i a : NT B F) (η : Env M B F) :
    (address t i a).satisfies η ↔ column (t.eval η) (s (s (z M))) (pair (i.eval η) (a.eval η)) := Iff.rfl

/-- A well-order code and the unique address for entry i of t. -/
structure Label (t : Real M) (i : Num M) (A : Code M) (a : Num M) : Prop where
  fieldBits : ∀ x, member x A.field ↔ column t (z M) x
  orderBits : ∀ x, member x A.order ↔ column t (s (z M)) x
  addressBits : column t (s (s (z M))) (pair i a)
  unique : ∀ x, column t (s (s (z M))) (pair i x) → x = a
  inField : member a A.field
  wellOrder : OrdinalChart.IsWellOrder A

private def labelAt (t : STerm B F) (i : NT B F) (f o : STerm B F) (a : NT B F) : Formula sig B F :=
  .conj (slice t n0 f) <| .conj (slice t (next n0) o) <| .conj (address t i a) <|
  .conj (.forallE N (.imp (address (wk t) (wk i) (bv .here)) (.equal (bv .here) (wk a)))) <|
  .conj (memAt a f) (OrdinalChart.wellOrderAt f o)

private theorem label_read (t : STerm B F) (i : NT B F) (f o : STerm B F) (a : NT B F)
    (η : Env M B F) : (labelAt t i f o a).satisfies η ↔
    Label (t.eval η) (i.eval η) ⟨f.eval η,o.eval η⟩ (a.eval η) := by
  simp only [labelAt,slice,address,Formula.satisfies,evalPair,
    OrdinalChart.wellOrder_read,DiagramColumns.column_read,
    memAt,Arguments.eval,wk,Term.eval_weakenBound]
  constructor
  · rintro ⟨hf,ho,ad,hu,ha,hw⟩
    exact ⟨hf,ho,ad,hu,ha,hw⟩
  · intro h
    exact ⟨h.fieldBits,h.orderBits,h.addressBits,h.unique,h.inField,h.wellOrder⟩

theorem Label.determined (hM : Theory.Models M Z2) {t : Real M} {i a b : Num M} {A B : Code M}
    (ha : Label t i A a) (hb : Label t i B b) : A = B ∧ a = b := by
  have ext : ∀ f g : Real M, (∀ x, member x f ↔ member x g) → f = g := hM _ .extensionality
  have ef := ext A.field B.field (fun x => (ha.fieldBits x).trans (hb.fieldBits x).symm)
  have eo := ext A.order B.order (fun x => (ha.orderBits x).trans (hb.orderBits x).symm)
  exact ⟨by cases A; cases B; congr, hb.unique a ha.addressBits⟩

abbrev Lab (B : SortContext sig) := N::S::S::B
abbrev liftLabel {B F : SortContext sig} {k} (t : Term sig B F k) : Term sig (Lab B) F k :=
  ((t.weakenBound S).weakenBound S).weakenBound N
private abbrev fieldT {B F} : STerm (Lab B) F := bv (.there (.there .here))
private abbrev orderT {B F} : STerm (Lab B) F := bv (.there .here)
private abbrev pointT {B F} : NT (Lab B) F := bv .here

def withLabel (t : STerm B F) (i : NT B F) (p : Formula sig (Lab B) F) :
    Formula sig B F := .existsE S (.existsE S (.existsE N
      (.conj (labelAt (liftLabel t) (liftLabel i) fieldT orderT pointT) p)))

def pushLabel (η : Env M B F) (A : Code M) (a : Num M) : Env M (Lab B) F :=
  ((η.pushBound (sort := S) A.field).pushBound (sort := S) A.order).pushBound (sort := N) a

theorem withLabel_read (t : STerm B F) (i : NT B F) (p : Formula sig (Lab B) F)
    (η : Env M B F) : (withLabel t i p).satisfies η ↔
    ∃ A a, Label (t.eval η) (i.eval η) A a ∧ p.satisfies (pushLabel η A a) := by
  simp only [withLabel, Formula.satisfies, label_read, liftLabel, Term.eval_weakenBound]
  constructor
  · rintro ⟨f,o,a,h,hp⟩
    exact ⟨⟨f,o⟩,a,h,hp⟩
  · rintro ⟨⟨f,o⟩,a,h,hp⟩
    exact ⟨f,o,a,h,hp⟩

inductive Comparison | equal | strict

def Comparison.test (c : Comparison) : Formula sig [N,S,S] F :=
  let i := bv (.here : Variable [N,S,S] N)
  let t := bv (.there (.there .here) : Variable [N,S,S] S)
  let v := bv (.there .here : Variable [N,S,S] S)
  withLabel t i <| withLabel (liftLabel v) (liftLabel i) <|
    match c with
    | .equal => OrdinalChart.initialIsoAt (liftLabel fieldT) (liftLabel orderT) (liftLabel pointT)
        fieldT orderT pointT
    | .strict => OrdinalChart.belowAt (liftLabel fieldT) (liftLabel orderT) (liftLabel pointT)
        fieldT orderT pointT

def Comparison.rel (c : Comparison) (A : Code M) (a : Num M) (B : Code M) (b : Num M) : Prop :=
  match c with | .equal => InitialIso A a B b | .strict => Below A a B b

theorem comparison_read (c : Comparison) (η : Env M [] F) (t v : Real M) (i : Num M) :
    AtPair c.test η t v i ↔ ∃ A a B b, Label t i A a ∧ Label v i B b ∧ c.rel A a B b := by
  cases c <;> simp only [AtPair, Comparison.test, withLabel_read, OrdinalChart.initialIso_read,
    OrdinalChart.below_read, liftLabel, pushLabel, Term.eval_weakenBound, Comparison.rel]
  all_goals
    constructor
    · rintro ⟨A,a,ha,B,b,hb,h⟩; exact ⟨A,a,B,b,ha,hb,h⟩
    · rintro ⟨A,a,B,b,ha,hb,h⟩; exact ⟨A,a,ha,B,b,hb,h⟩

/-- Any fixed native predicate may specify the desired diagram. Enforce that
all requested coordinates actually designate points of an internal well-order. -/
def tests (width : Variable F N) (allowed : Formula sig [S] F) : Tests F where
  valid := .conj allowed (.forallE N (.imp
    (DiagramColumns.belowAt (bv .here) (fv width)) (withLabel (bv (.there .here)) (bv .here) .truth)))
  same := Comparison.equal.test
  smaller := Comparison.strict.test

theorem valid_read (width : Variable F N) (allowed : Formula sig [S] F) (η : Env M [] F) (t : Real M) :
    At (tests width allowed).valid η t ↔ At allowed η t ∧
      ∀ i, below i (η.freeVal width) → ∃ A a, Label t i A a := by
  simp only [At,tests,Formula.satisfies,DiagramColumns.below_read,withLabel_read, and_true]
  rfl

private theorem comparison_trans (hM : Theory.Models M Z2) (c : Comparison) (η : Env M [] F)
    {u t v : Real M} {i : Num M} (ut : AtPair c.test η u t i)
    (tv : AtPair Comparison.equal.test η t v i) : AtPair c.test η u v i := by
  obtain ⟨A,a,B,b,ha,hb,h₁⟩ := (comparison_read c η u t i).mp ut
  obtain ⟨B',b',C,e,hb',hc,h₂⟩ := (comparison_read .equal η t v i).mp tv
  obtain ⟨rfl,rfl⟩ := hb.determined hM hb'
  apply (comparison_read c η u v i).mpr
  refine ⟨A,a,C,e,ha,hc,?_⟩
  cases c with
  | equal => exact h₁.trans hM h₂
  | strict => exact OrdinalChart.pullBelow hM hb.wellOrder.trans hc.wellOrder.trans h₁ h₂

private abbrev ChartParams (F : SortContext sig) := N::N::S::S::S::F
private def carry : VariableRenaming F (ChartParams F) :=
  fun a => .there (.there (.there (.there (.there a))))

/-- At free input q, ask for a complete viable tuple agreeing with old below i
and attaining the initial segment at q of the supplied chart. -/
private def achievable (c : Tests F) : OpenFormula sig (ChartParams F) :=
  let i : NT [S] (ChartParams F) := fv (.there .here)
  let old : STerm [S] (ChartParams F) := fv (.there (.there .here))
  .existsE S <| .conj (LeastRealization.applySet c.valid carry (bv .here)) <|
    .conj (LeastRealization.matchAt c carry (bv .here) old i) <|
      withLabel (bv .here) i (OrdinalChart.initialIsoAt fieldT orderT pointT
        (fv (.there (.there (.there .here)))) (fv (.there (.there (.there (.there .here))))) (fv .here))

private def chartEnv (η : Env M [] F) (i : Num M) (old : Real M) (W : Code M) :=
  ((((η.pushFree (sort := S) W.order).pushFree (sort := S) W.field).pushFree
    (sort := S) old).pushFree (sort := N) i)

private theorem achievable_read (c : Tests F) (η : Env M [] F) (i : Num M)
    (old : Real M) (W : Code M) (q : Num M) :
    (achievable c).satisfies ((chartEnv η i old W).pushFree (sort := N) q) ↔
    ∃ t, At c.valid η t ∧ LeastRealization.Match c η t old i ∧
      ∃ A a, Label t i A a ∧ InitialIso A a W q := by
  simp only [achievable,Formula.satisfies,LeastRealization.applySet_read,
    LeastRealization.match_read,withLabel_read,OrdinalChart.initialIso_read]
  have orig : LeastRealization.params ((chartEnv η i old W).pushFree (sort := N) q) carry = η := by
    apply Env.ext
    · intro _ v; cases v
    · intro _ v; rfl
  apply exists_congr; intro t
  change (At c.valid (LeastRealization.params ((chartEnv η i old W).pushFree q) carry) t ∧
    LeastRealization.Match c (LeastRealization.params ((chartEnv η i old W).pushFree q) carry) t old i ∧
    ∃ A a, Label t i A a ∧ InitialIso A a W q) ↔ _
  rw [orig]

private structure Located (M : Structure sig) (i : Num M) where
  tuple : Real M
  chart : Code M
  point : Num M
  label : Label tuple i chart point

private theorem coordinateMinima (hM : Theory.Models M Z2) (width : Variable F N)
    (allowed : Formula sig [S] F) (η : Env M [] F) :
    LeastRealization.CoordinateMinima (tests width allowed) η (η.freeVal width) := by
  let c := tests width allowed
  intro i iw old oldOk
  have labels := ((valid_read width allowed η old).mp oldOk).2
  obtain ⟨W,p,hp⟩ := labels i iw
  let feasible (x : Located M i) := At c.valid η x.tuple ∧ LeastRealization.Match c η x.tuple old i
  have read q : (achievable c).satisfies ((chartEnv η i old W).pushFree q) ↔
      ∃ x : Located M i, feasible x ∧ InitialIso x.chart x.point W q := by
    rw [achievable_read]
    constructor
    · rintro ⟨t,valid,matchOld,A,a,ha,iso⟩
      exact ⟨⟨t,A,a,ha⟩,⟨valid,matchOld⟩,iso⟩
    · rintro ⟨x,⟨valid,matchOld⟩,iso⟩
      exact ⟨x.tuple,valid,matchOld,x.chart,x.point,x.label,iso⟩
  have oldMatch : LeastRealization.Match c η old old i := by
    intro j ji
    obtain ⟨A,a,ha⟩ := labels j (DiagramPairing.below_trans hM ji iw)
    exact (comparison_read .equal η old old j).mpr ⟨A,a,A,a,ha,ha,OrdinalChart.InitialIso.refl hM A a⟩
  have start := (read p).mpr ⟨⟨old,W,p,hp⟩,⟨oldOk,oldMatch⟩,OrdinalChart.InitialIso.refl hM W p⟩
  obtain ⟨best,_,⟨ok,agree⟩,_,_,least⟩ := OrdinalChart.leastCoordinate hM
    Located.chart Located.point feasible W hp.wellOrder.minimum hp.wellOrder.trans
    (fun x => x.label.wellOrder.trans) (achievable c) (chartEnv η i old W) read ⟨p,hp.inField,start⟩
  refine ⟨best.tuple,ok,agree,fun v hv matchOld smaller => ?_⟩
  obtain ⟨A,a,B,b,ha,hb,less⟩ := (comparison_read .strict η v best.tuple i).mp smaller
  obtain ⟨eqA,eqB⟩ := hb.determined hM best.label
  exact least ⟨v,A,a,ha⟩ ⟨hv,matchOld⟩ (eqA ▸ eqB ▸ less)

/-- For any fixed native diagram predicate and every internal width, if a
well-formed tuple realizes it, some realizing tuple is lexicographically
minimal by the ordinal types of its entries. All orders and isomorphisms
are codes in M. There is no chart-minimum or choice premise. -/
theorem existsLeast (hM : Theory.Models M Z2) (width : Variable F N)
    (allowed : Formula sig [S] F) (η : Env M [] F)
    (realizable : ∃ t, At (tests width allowed).valid η t) :
    ∃ t, LeastRealization.Minimal (tests width allowed) η (η.freeVal width) (η.freeVal width) t :=
  LeastRealization.leastTuple hM _ η _ realizable
    (fun x y => comparison_trans hM .equal η x y)
    (fun x y => comparison_trans hM .strict η x y) (coordinateMinima hM width allowed η)

private def prependWidth (w : Variable F N) (rest : VariableRenaming G F) :
    VariableRenaming (N::G) F :=
  fun x => match x with | .here => w | .there p => rest p

private def useWidth (w : Variable F N) : VariableRenaming (N::N::F) F :=
  prependWidth w (prependWidth w VariableRenaming.id)

/-- A fixed object formula recognizes a least realizing tuple. It can be
quantified over when forming the graph of the names of ordinal types. -/
def leastAt (w : Variable F N) (allowed : Formula sig [S] F) : Formula sig [S] F :=
  (LeastRealization.minimalAt (tests w allowed)).rename (.free (useWidth w))

theorem least_read (w : Variable F N) (allowed : Formula sig [S] F) (η : Env M [] F) (t : Real M) :
    At (leastAt w allowed) η t ↔
      LeastRealization.Minimal (tests w allowed) η (η.freeVal w) (η.freeVal w) t := by
  unfold At leastAt
  rw [Formula.satisfies_rename]
  apply Iff.trans _ (LeastRealization.minimalAt_read _ _ _ _ _)
  apply Iff.of_eq; apply congrArg (fun e => (LeastRealization.minimalAt (tests w allowed)).satisfies e)
  apply Env.ext
  · intro _ p; cases p with | here => rfl | there p => cases p
  · intro _ p; cases p with
    | here => rfl
    | there p => cases p <;> rfl

private def equalCoordinate : OpenFormula sig [N,S,S] :=
  LeastRealization.applyPair (Comparison.equal.test (F := [])) (fun v => nomatch v)
    (fv (.there (.there .here))) (fv (.there .here)) (fv .here)

/-- Two least realizing tuples can have different codes and carriers. Their
initial-segment types agree at every index of the internal width. -/
theorem least_unique (hM : Theory.Models M Z2) (w : Variable F N) (allowed : Formula sig [S] F)
    (η : Env M [] F) {t v : Real M} (ht : At (leastAt w allowed) η t)
    (hv : At (leastAt w allowed) η v) :
    ∀ i, below i (η.freeVal w) → AtPair Comparison.equal.test η t v i := by
  have tmin := (least_read w allowed η t).mp ht
  have vmin := (least_read w allowed η v).mp hv
  let ρ := ((Env.empty (M := M)).pushFree (sort := S) t).pushFree (sort := S) v
  obtain ⟨E,hE⟩ := DiagramColumns.comprehension_read equalCoordinate (hM _ (.comprehension _)) ρ
  have eqAt j : member j E ↔ AtPair Comparison.equal.test η t v j := by
    apply (hE j).trans
    rw [equalCoordinate, LeastRealization.applyPair_read,comparison_read,comparison_read]
    rfl
  suffices ∀ j, below j (η.freeVal w) → member j E from fun j jw => (eqAt j).mp (this j jw)
  apply LeastDiagram.prefixInduction hM _ E
  intro i iw earlier
  obtain ⟨A,a,ha⟩ := ((valid_read w allowed η t).mp tmin.1).2 i iw
  obtain ⟨B,b,hb⟩ := ((valid_read w allowed η v).mp vmin.1).2 i iw
  rcases OrdinalChart.comparable hM ha.wellOrder hb.wellOrder a b with eq | lt | gt
  · exact (eqAt i).mpr ((comparison_read .equal η t v i).mpr ⟨A,a,B,b,ha,hb,eq⟩)
  · have prior : LeastRealization.Match (tests w allowed) η t v i :=
      fun j ji => (eqAt j).mp (earlier j ji)
    exact (vmin.2 t tmin.1 i iw iw prior
      ((comparison_read .strict η t v i).mpr ⟨A,a,B,b,ha,hb,lt⟩)).elim
  · have prior : LeastRealization.Match (tests w allowed) η v t i := by
      intro j ji
      obtain ⟨A',a',B',b',ha',hb',e⟩ := (comparison_read .equal η t v j).mp ((eqAt j).mp (earlier j ji))
      exact (comparison_read .equal η v t j).mpr ⟨B',b',A',a',hb',ha',e.symm hM⟩
    exact (tmin.2 v vmin.1 i iw iw prior
      ((comparison_read .strict η v t i).mpr ⟨B,b,A,a,hb,ha,gt⟩)).elim

end Z2BM4.CodedLeastTuple
