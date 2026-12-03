import Z2BM4.Converse.FirstGap

/-! Ordinal types of a model of Z₂. Equality of two pointed codes is witnessed
by an isomorphism graph in its own real domain. The order on the quotient
compares the strict initial segments represented by those points. -/
namespace Z2BM4.OrdinalTypes
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real member column zero succ)
open OrdinalChart (Code IsWellOrder InitialIso Below)
universe u
variable {M : Structure.{0,0,0,u} sig} (hM : Theory.Models M Z2)

structure Label (M : Structure.{0,0,0,u} sig) where
  code : Code M
  wellOrder : IsWellOrder code
  point : Num M
  inField : member point code.field

private def isoSetoid : Setoid (Label M) where
  r x y := InitialIso x.code x.point y.code y.point
  iseqv := ⟨fun x => InitialIso.refl hM x.code x.point,
    fun iso => iso.symm hM, fun f g => f.trans hM g⟩

abbrev OrdType := Quotient (isoSetoid hM)
def typeOf (x : Label M) : OrdType hM := Quotient.mk _ x

theorem type_eq {x y : Label M} :
    typeOf hM x = typeOf hM y ↔ InitialIso x.code x.point y.code y.point :=
  ⟨Quotient.exact,fun iso => Quotient.sound (s := isoSetoid hM) iso⟩

include hM in
private theorem moveBelow {a b c d : Label M}
    (ac : InitialIso a.code a.point c.code c.point) (bd : InitialIso b.code b.point d.code d.point)
    (lower : Below a.code a.point b.code b.point) : Below c.code c.point d.code d.point := by
  obtain ⟨r,rd,ar⟩ := OrdinalChart.pullBelow hM b.wellOrder.trans d.wellOrder.trans lower bd
  exact ⟨r,rd,(ac.symm hM).trans hM ar⟩

def lt : OrdType hM → OrdType hM → Prop :=
  Quotient.lift₂ (fun a b : Label M => Below a.code a.point b.code b.point)
    (fun a b c d ac bd => propext ⟨moveBelow hM (a := a) (b := b) (c := c) (d := d) ac bd,
      moveBelow hM (a := c) (b := d) (c := a) (d := b) (ac.symm hM) (bd.symm hM)⟩)

theorem type_lt {x y : Label M} :
    lt hM (typeOf hM x) (typeOf hM y) ↔ Below x.code x.point y.code y.point := Iff.rfl

theorem irrefl (x : OrdType hM) : ¬ lt hM x x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    rintro ⟨i,ix,iso⟩
    exact OrdinalChart.noProperIso hM x.wellOrder.minimum x.wellOrder.trans ix iso

theorem trans {x y z : OrdType hM} : lt hM x y → lt hM y z → lt hM x z := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      induction z using Quotient.inductionOn with
      | _ c =>
        rintro ab ⟨j,jc,bj⟩
        obtain ⟨i,ij,ai⟩ := OrdinalChart.pullBelow hM b.wellOrder.trans c.wellOrder.trans ab bj
        exact ⟨i,c.wellOrder.trans ij jc,ai⟩

theorem trichotomy (x y : OrdType hM) : lt hM x y ∨ x = y ∨ lt hM y x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      rcases OrdinalChart.comparable hM x.wellOrder y.wellOrder x.point y.point with iso | l | r
      · exact .inr (.inl (Quotient.sound iso))
      · exact .inl l
      · exact .inr (.inr r)

theorem points_compare (A : Code M) (wo : IsWellOrder A) {i j : Num M}
    (hi : member i A.field) (hj : member j A.field) :
    A.lt i j ↔ lt hM (typeOf hM ⟨A,wo,i,hi⟩) (typeOf hM ⟨A,wo,j,hj⟩) := by
  refine ⟨fun edge => ⟨i,edge,InitialIso.refl hM A i⟩,?_⟩
  rintro ⟨z,zj,iz⟩
  exact (OrdinalChart.point_unique hM wo hi zj.1 (InitialIso.refl hM A i) iz).symm ▸ zj

private abbrev memAt (x : NT B F) (P : DiagramFormula.ST B F) : Formula sig B F :=
  .rel () (.cons x (.cons P .nil))
private abbrev zt : NT B F := .app (σ := sig) Func.zero .nil
private abbrev st (x : NT B F) : NT B F := .app (σ := sig) Func.succ (.cons x .nil)
private abbrev bv {B F} {s} (j : Variable B s) : Term sig B F s := .bvar j
private abbrev fv {B F} {s} (j : Variable F s) : Term sig B F s := .fvar j

/-- The chart for a pointed ordinal type has as its field the actual strict
predecessors of the point, with the original numerical addresses. -/
theorem chartForLabel (l : Label M) :
    ∃ (W : Code M) (C : FirstGap.Positions W (lt hM) (typeOf hM l)),
      IsWellOrder W ∧ ∀ i, member i W.field → ∃ hi : member i l.code.field,
        C.initial i = typeOf hM ⟨l.code,l.wellOrder,i,hi⟩ := by
  classical
  let A := l.code
  let η := (((Env.empty (M := M)).pushFree (sort := S) A.order).pushFree
    (sort := S) A.field).pushFree (sort := N) l.point
  let body : OpenFormula sig [N,N,S,S] := OrdinalChart.ltAt (fv (.there (.there .here)))
    (fv (.there (.there (.there .here)))) (fv .here) (fv (.there .here))
  obtain ⟨D,d⟩ := DiagramColumns.comprehension_read body (hM _ (.comprehension body)) η
  have field (i) : member i D ↔ A.lt i l.point := d i
  let W : Code M := ⟨D,A.order⟩
  have edge {i j} (di : member i D) (dj : member j D) : W.lt i j ↔ A.lt i j :=
    ⟨fun e => ⟨((field _).mp di).1,((field _).mp dj).1,e.2.2⟩,fun e => ⟨di,dj,e.2.2⟩⟩
  have wW : IsWellOrder W := {
    irrefl := fun i e => l.wellOrder.irrefl i ((edge e.1 e.2.1).mp e)
    trans := fun ij jk => (edge ij.1 jk.2.1).mpr
      (l.wellOrder.trans ((edge ij.1 ij.2.1).mp ij) ((edge jk.1 jk.2.1).mp jk))
    compare := fun i j di dj => (l.wellOrder.compare i j ((field _).mp di).1 ((field _).mp dj).1).imp_right
      (Or.imp (edge di dj).mpr (edge dj di).mpr)
    minimum := by
      intro P inhabited
      let φ : OpenFormula sig [N,S,S] := .conj (memAt (fv .here) (fv (.there .here)))
        (memAt (fv .here) (fv (.there (.there .here))))
      obtain ⟨Q,q⟩ := DiagramColumns.comprehension_read φ (hM _ (.comprehension φ))
        (((Env.empty (M := M)).pushFree (sort := S) D).pushFree (sort := S) P)
      have keep i : member i Q ↔ member i P ∧ member i D := q i
      obtain ⟨i,di,pi⟩ := inhabited
      obtain ⟨x,_,qx,least⟩ := l.wellOrder.minimum Q ⟨i,((field _).mp di).1,(keep _).mpr ⟨pi,di⟩⟩
      obtain ⟨px,dx⟩ := (keep _).mp qx
      exact ⟨x,dx,px,fun j jx pj => least j ((edge jx.1 dx).mp jx) ((keep j).mpr ⟨pj,jx.1⟩)⟩ }
  let init (i : Num M) := if p : member i A.field then typeOf hM ⟨A,l.wellOrder,i,p⟩ else typeOf hM l
  have atPoint (i) (hi : member i A.field) : init i = typeOf hM ⟨A,l.wellOrder,i,hi⟩ := dif_pos hi
  refine ⟨W,⟨init,?_,?_,?_⟩,wW,?_⟩
  · intro i di
    have il := (field _).mp di
    rw [atPoint i il.1]
    exact (points_compare hM A l.wellOrder il.1 l.inField).mp il
  · intro v
    induction v using Quotient.inductionOn with
    | _ v =>
      rintro ⟨i,il,iso⟩
      exact ⟨i,(field i).mpr il,(atPoint _ il.1).trans ((type_eq hM).mpr (iso.symm hM))⟩
  · intro i j di dj
    have fi := ((field _).mp di).1
    have fj := ((field _).mp dj).1
    rw [atPoint _ fi,atPoint _ fj]
    exact (edge di dj).trans (points_compare hM A l.wellOrder fi fj)

  · intro i di
    exact ⟨((field i).mp di).1,atPoint i ((field i).mp di).1⟩

theorem chartForType (t : OrdType hM) :
    ∃ W : Code M, IsWellOrder W ∧ Nonempty (FirstGap.Positions W (lt hM) t) := by
  induction t using Quotient.inductionOn with
  | _ l =>
    obtain ⟨W,C,wo,_⟩ := chartForLabel hM l
    exact ⟨W,wo,⟨C⟩⟩

private structure Extended (A : Code M) where
  code : Code M
  field : ∀ x, member x code.field ↔ x = zero M ∨ ∃ i, member i A.field ∧ x = succ i
  edge : ∀ x y, code.lt x y ↔ ∃ i, member i A.field ∧ x = succ i ∧
    (y = zero M ∨ ∃ j, A.lt i j ∧ y = succ j)

private def extField : OpenFormula sig [N,S] :=
  .disj (.equal (fv .here) zt) <| .existsE N (.conj (memAt (bv .here) (fv (.there .here)))
    (.equal (fv .here) (st (bv .here))))

private def extRelation : OpenFormula sig [N,N,S,S] :=
  let f : DiagramFormula.ST [N] [N,N,S,S] := fv (.there (.there .here))
  let o : DiagramFormula.ST [N,N] [N,N,S,S] := fv (.there (.there (.there .here)))
  .existsE N <| .conj (memAt (bv .here) f) <| .conj (.equal (fv (.there .here)) (st (bv .here))) <|
    .disj (.equal (fv .here) zt) <| .existsE N <| .conj
      (OrdinalChart.ltAt (f.weakenBound N) o (bv (.there .here)) (bv .here))
      (.equal (fv .here) (st (bv .here)))

include hM in
private theorem extendOrder (A : Code M) : Nonempty (Extended A) := by
  obtain ⟨D,d⟩ := DiagramColumns.comprehension_read extField (hM _ (.comprehension extField))
    ((Env.empty (M := M)).pushFree (sort := S) A.field)
  have field x : member x D ↔ x = zero M ∨ ∃ i, member i A.field ∧ x = succ i := d x
  let η := ((Env.empty (M := M)).pushFree (sort := S) A.order).pushFree (sort := S) A.field
  obtain ⟨G,g⟩ := DiagramColumns.truthGraph hM (fun _ _ _ _ => DiagramPairing.injective hM) extRelation η
  have edge x y : column G x y ↔ ∃ i, member i A.field ∧ x = succ i ∧
      (y = zero M ∨ ∃ j, A.lt i j ∧ y = succ j) := g x y
  refine ⟨⟨⟨D,G⟩,field,fun x y => ⟨fun h => (edge x y).mp h.2.2,?_⟩⟩⟩
  rintro ⟨i,hi,xi,last⟩
  refine ⟨(field _).mpr (.inr ⟨i,hi,xi⟩),(field _).mpr (last.imp_right ?_),(edge _ _).mpr ⟨i,hi,xi,last⟩⟩
  exact fun ⟨j,ij,yj⟩ => ⟨j,ij.2.1,yj⟩

include hM in
private theorem nonzero (v : Num M) : succ v ≠ zero M :=
  (show ∀ i : Num M, succ i ≠ zero M from hM _ .nonzero) v

include hM in
private theorem cancel {a b : Num M} : succ a = succ b → a = b :=
  (show ∀ i j : Num M, succ i = succ j → i = j from hM _ .injective) a b

variable {A : Code M}

include hM in
private theorem Extended.atSucc (E : Extended A) {x y : Num M} :
    E.code.lt x (succ y) ↔ ∃ z, A.lt z y ∧ x = succ z := by
  refine ⟨?_,fun ⟨z,zy,eq⟩ => (E.edge _ _).mpr ⟨z,zy.1,eq,.inr ⟨y,zy,rfl⟩⟩⟩
  intro lt
  obtain ⟨z,_,eq,no | ⟨j,zj,eqj⟩⟩ := (E.edge _ _).mp lt
  · exact (nonzero hM y no).elim
  · exact ⟨z,(cancel hM eqj).symm ▸ zj,eq⟩

include hM in
private theorem Extended.oldLt (E : Extended A) {x y : Num M} :
    E.code.lt (succ x) (succ y) ↔ A.lt x y := by
  rw [E.atSucc hM]
  exact ⟨fun ⟨z,zy,eq⟩ => (cancel hM eq).symm ▸ zy,fun xy => ⟨x,xy,rfl⟩⟩

include hM in
private theorem Extended.notFromTop (E : Extended A) {x : Num M} : ¬ E.code.lt (zero M) x := by
  intro bad
  obtain ⟨i,_,eq,_⟩ := (E.edge _ _).mp bad
  exact nonzero hM i eq.symm

private theorem Extended.belowTop (E : Extended A) {x : Num M} :
    E.code.lt x (zero M) ↔ ∃ i, member i A.field ∧ x = succ i :=
  ⟨fun lt => let ⟨i,fi,eq,_⟩ := (E.edge _ _).mp lt; ⟨i,fi,eq⟩,
    fun ⟨i,fi,eq⟩ => (E.edge _ _).mpr ⟨i,fi,eq,.inl rfl⟩⟩

include hM in
private theorem Extended.wellOrder (E : Extended A) (wo : IsWellOrder A) : IsWellOrder E.code where
  irrefl x := by
    intro xx
    obtain ⟨i,_,rfl,_⟩ := (E.edge _ _).mp xx
    exact wo.irrefl i ((E.oldLt hM).mp xx)
  trans := by
    intro x y z xy yz
    obtain ⟨i,fi,rfl,yTop | ⟨j,ij,rfl⟩⟩ := (E.edge _ _).mp xy
    · exact (E.notFromTop hM (yTop ▸ yz)).elim
    · obtain ⟨v,_,eq,zTop | ⟨w,vw,rfl⟩⟩ := (E.edge _ _).mp yz
      · exact zTop ▸ E.belowTop.mpr ⟨i,fi,rfl⟩
      · exact (E.oldLt hM).mpr (wo.trans ij ((cancel hM eq).symm ▸ vw))
  compare x y fx fy := by
    rcases (E.field x).mp fx with rfl | ⟨i,fi,rfl⟩ <;>
      rcases (E.field y).mp fy with rfl | ⟨j,fj,rfl⟩
    · exact .inl rfl
    · exact .inr (.inr (E.belowTop.mpr ⟨j,fj,rfl⟩))
    · exact .inr (.inl (E.belowTop.mpr ⟨i,fi,rfl⟩))
    · exact (wo.compare i j fi fj).imp (congrArg succ)
        (Or.imp (E.oldLt hM).mpr (E.oldLt hM).mpr)
  minimum := by
    intro P inh
    by_cases hit : ∃ i, member i A.field ∧ member (succ i) P
    · let φ : OpenFormula sig [N,S] := memAt (st (fv .here)) (fv (.there .here))
      obtain ⟨Q,q⟩ := DiagramColumns.comprehension_read φ (hM _ (.comprehension φ))
        ((Env.empty (M := M)).pushFree (sort := S) P)
      have kept (i) : member i Q ↔ member (succ i) P := q i
      obtain ⟨i,fi,pi⟩ := hit
      obtain ⟨j,fj,qj,least⟩ := wo.minimum Q ⟨i,fi,(kept i).mpr pi⟩
      refine ⟨succ j,(E.field _).mpr (.inr ⟨j,fj,rfl⟩),(kept _).mp qj,?_⟩
      intro z zj pz
      obtain ⟨v,vj,rfl⟩ := (E.atSucc hM).mp zj
      exact least _ vj ((kept _).mpr pz)
    · obtain ⟨i,fi,pi⟩ := inh
      rcases (E.field i).mp fi with rfl | ⟨j,fj,rfl⟩
      · refine ⟨zero M,fi,pi,?_⟩
        intro z zt pz
        obtain ⟨j,fj,rfl⟩ := E.belowTop.mp zt
        exact hit ⟨j,fj,pz⟩
      · exact (hit ⟨j,fj,pi⟩).elim

private def shiftGraph : OpenFormula sig [N,N,N,S,S] :=
  .conj (OrdinalChart.ltAt (fv (.there (.there (.there .here)))) (fv (.there (.there (.there (.there .here)))))
    (fv (.there .here)) (fv (.there (.there .here)))) (.equal (fv .here) (st (fv (.there .here))))

include hM in
private theorem Extended.shiftIso (E : Extended A) (i : Num M) : InitialIso A i E.code (succ i) := by
  let η := (((Env.empty (M := M)).pushFree (sort := S) A.order).pushFree
    (sort := S) A.field).pushFree (sort := N) i
  obtain ⟨G,raw⟩ := DiagramColumns.truthGraph hM (fun _ _ _ _ => DiagramPairing.injective hM) shiftGraph η
  have graph (x y) : column G x y ↔ A.lt x i ∧ y = succ x := raw x y
  refine ⟨G,?_,fun x xi => ⟨_,(graph x _).mpr ⟨xi,rfl⟩⟩,?_,?_⟩
  · intro x y xy
    obtain ⟨xi,rfl⟩ := (graph _ _).mp xy
    exact ⟨xi,(E.oldLt hM).mpr xi⟩
  · intro y yi
    obtain ⟨x,xi,rfl⟩ := (E.atSucc hM).mp yi
    exact ⟨_,(graph _ _).mpr ⟨xi,rfl⟩⟩
  · intro x y z w xy zw
    obtain ⟨_,rfl⟩ := (graph _ _).mp xy
    obtain ⟨_,rfl⟩ := (graph _ _).mp zw
    exact ⟨⟨congrArg succ,cancel hM⟩,(E.oldLt hM).symm⟩

/-- Adjoining a greatest point inside the model gives the ordinal type of the
entire code, including the empty code. The chart uses the original numerical
points and identifies their types with their strict initial segments. -/
theorem wholeOrder (A : Code M) (wo : IsWellOrder A) :
    ∃ (top : OrdType hM) (chart : FirstGap.Positions A (lt hM) top),
      ∀ i (hi : member i A.field), chart.initial i = typeOf hM ⟨A,wo,i,hi⟩ := by
  classical
  obtain ⟨E⟩ := extendOrder hM A
  let top := typeOf hM ⟨E.code,E.wellOrder hM wo,zero M,(E.field _).mpr (.inl rfl)⟩
  let init (i : Num M) := if p : member i A.field then typeOf hM ⟨A,wo,i,p⟩ else top
  have attr (i) (hi : member i A.field) : init i = typeOf hM ⟨A,wo,i,hi⟩ := dif_pos hi
  refine ⟨top,⟨init,?_,?_,?_⟩,attr⟩
  · intro i hi
    rw [attr _ hi]
    exact ⟨succ i,E.belowTop.mpr ⟨i,hi,rfl⟩,E.shiftIso hM i⟩
  · intro t
    induction t using Quotient.inductionOn with
    | _ t =>
      rintro ⟨j,jTop,iso⟩
      obtain ⟨i,hi,rfl⟩ := E.belowTop.mp jTop
      exact ⟨i,hi,(attr _ hi).trans ((type_eq hM).mpr ((E.shiftIso hM i).trans hM (iso.symm hM)))⟩
  · intro i j fi fj
    rw [attr _ fi,attr _ fj]
    exact points_compare hM A wo fi fj

/-- The internal graph that tests whether name n denotes the initial segment at
i. One graph per presented order suffices. -/
def NamesOnCharts (A : FirstGap.Names M (OrdType hM) (lt hM)) : Prop :=
  ∀ (W : Code M) (wo : IsWellOrder W), ∃ G : Real M, ∀ i (fi : member i W.field) n,
    column G i n ↔ member n A.order.field ∧ A.denotes n (typeOf hM ⟨W,wo,i,fi⟩)

/-- Comprehension supplies the chart graphs from numerical tests with the
order code and the naming parameters in scope. -/
theorem namesOnChartsOfFormula (A : FirstGap.Names M (OrdType hM) (lt hM))
    (F : SortContext sig) (φ : OpenFormula sig (N::N::F))
    (params : Code M → Env M [] F)
    (read : ∀ (W : Code M) (wo : IsWellOrder W) i (fi : member i W.field) n,
      φ.satisfies (((params W).pushFree n).pushFree i) ↔
        member n A.order.field ∧ A.denotes n (typeOf hM ⟨W,wo,i,fi⟩)) :
    NamesOnCharts hM A := by
  intro W wo
  obtain ⟨G,g⟩ := FirstGap.graphOfFormula hM φ (params W)
  exact ⟨G,fun i fi n => (g i n).trans (read W wo i fi n)⟩

theorem namesWellOrdered (A : FirstGap.Names M (OrdType hM) (lt hM))
    (graphs : NamesOnCharts hM A)
    (separates : ∀ i j t, member i A.order.field → member j A.order.field →
      A.denotes i t → A.denotes j t → i=j) : IsWellOrder A.order where
  irrefl i bad := by
    obtain ⟨t,ti⟩ := A.total i bad.1
    exact irrefl hM t ((A.compare bad.1 bad.1 ti ti).mp bad)
  trans := by
    intro i j k ij jk
    obtain ⟨s,si⟩ := A.total i ij.1
    obtain ⟨t,tj⟩ := A.total j ij.2.1
    obtain ⟨v,vk⟩ := A.total k jk.2.1
    exact (A.compare ij.1 jk.2.1 si vk).mpr
      (trans hM ((A.compare ij.1 ij.2.1 si tj).mp ij) ((A.compare jk.1 jk.2.1 tj vk).mp jk))
  compare i j hi hj := by
    obtain ⟨s,si⟩ := A.total i hi
    obtain ⟨t,tj⟩ := A.total j hj
    rcases trichotomy hM s t with st | rfl | ts
    · exact .inr (.inl ((A.compare hi hj si tj).mpr st))
    · exact .inl (separates i j _ hi hj si tj)
    · exact .inr (.inr ((A.compare hj hi tj si).mpr ts))
  minimum := by
    apply FirstGap.namesWellFounded hM A (fun xy yz => trans hM xy yz)
    intro t
    induction t using Quotient.inductionOn with
    | _ l =>
      intro _
      obtain ⟨W,C,wo,point⟩ := chartForLabel hM l
      obtain ⟨G,g⟩ := graphs l.code l.wellOrder
      refine ⟨W,C,G,wo.minimum,?_⟩
      intro i hi n
      obtain ⟨fi,eq⟩ := point i hi
      exact eq.symm ▸ g i fi n

/-- The least omitted type is an actual type of internally coded well-orders.
The naming relation needs chart graphs and one canonical index per named type. -/
theorem firstOmitted (A : FirstGap.Names M (OrdType hM) (lt hM)) (graphs : NamesOnCharts hM A)
    (separates : ∀ i j t, member i A.order.field → member j A.order.field →
      A.denotes i t → A.denotes j t → i=j) :
    ∃ a : OrdType hM, ¬ A.named a ∧ ∀ t, lt hM t a → A.named t := by
  let wo := namesWellOrdered hM A graphs separates
  obtain ⟨top,C,point⟩ := wholeOrder hM A.order wo
  obtain ⟨G,g⟩ := graphs A.order wo
  have chartMatch : FirstGap.Matches A C G := fun i fi n => (point i fi).symm ▸ g i fi n
  rcases FirstGap.firstGap hM A wo.minimum top C (fun xy yz => trans hM xy yz) G chartMatch with
    gap | ⟨i,_,gap⟩
  · exact ⟨top,gap⟩
  · exact ⟨C.initial i,gap⟩

private def outsideChart : OpenFormula sig [N,S,S] :=
  .neg (.existsE N (.conj (memAt (bv .here) (fv (.there .here)))
    (DiagramColumns.columnAt (fv (.there (.there .here))) (bv .here) (fv .here))))

/-- The first omitted type and the next named type, when one exists. The
test for being above the gap only asks whether a numerical name occurs
anywhere in its lower chart. -/
theorem gapEndpoints (A : FirstGap.Names M (OrdType hM) (lt hM)) (graphs : NamesOnCharts hM A)
    (separates : ∀ i j t, member i A.order.field → member j A.order.field →
      A.denotes i t → A.denotes j t → i=j) :
    ∃ a, ¬ A.named a ∧ (∀ t, lt hM t a → A.named t) ∧
      ((∀ t, A.named t ↔ lt hM t a) ∨
        ∃ b, A.named b ∧ lt hM a b ∧ ∀ t, lt hM t b → (A.named t ↔ lt hM t a)) := by
  let wo := namesWellOrdered hM A graphs separates
  have unique {i s t} (fi : member i A.order.field) (si : A.denotes i s) (ti : A.denotes i t) : s = t := by
    rcases trichotomy hM s t with st | eq | ts
    · exact (wo.irrefl i ((A.compare fi fi si ti).mpr st)).elim
    · exact eq
    · exact (wo.irrefl i ((A.compare fi fi ti si).mpr ts)).elim
  obtain ⟨a,missing,before⟩ := firstOmitted hM A graphs separates
  refine ⟨a,missing,before,?_⟩
  induction a using Quotient.inductionOn with
  | _ l =>
    obtain ⟨W,C,_,point⟩ := chartForLabel hM l
    obtain ⟨G,g⟩ := graphs l.code l.wellOrder
    let η := ((Env.empty (M := M)).pushFree (sort := S) G).pushFree (sort := S) W.field
    apply FirstGap.nextNamed hM A wo.minimum _ missing before (trichotomy hM) outsideChart η
    intro i t fi ti
    have found : (∃ p, member p W.field ∧ column G p i) ↔ lt hM t (typeOf hM l) := by
      constructor
      · rintro ⟨p,fp,pi⟩
        obtain ⟨f,eq⟩ := point p fp
        have same : t = C.initial p := (unique fi ti ((g p f i).mp pi).2).trans eq.symm
        exact same.symm ▸ C.below p fp
      · intro ta
        obtain ⟨p,fp,eq⟩ := C.covers t ta
        obtain ⟨f,pointEq⟩ := point p fp
        exact ⟨p,fp,(g p f i).mpr ⟨fi,(eq.symm.trans pointEq) ▸ ti⟩⟩
    change (¬ ∃ p, member p W.field ∧ column G p i) ↔ lt hM (typeOf hM l) t
    rw [found]
    refine ⟨fun absent => ?_,fun atype ta => irrefl hM _ (trans hM atype ta)⟩
    rcases trichotomy hM t (typeOf hM l) with ta | eq | atype
    · exact (absent ta).elim
    · exact (missing ⟨i,fi,(congrArg (A.denotes i) eq).mp ti⟩).elim
    · exact atype

end Z2BM4.OrdinalTypes
