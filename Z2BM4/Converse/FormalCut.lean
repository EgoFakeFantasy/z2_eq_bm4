import Z2BM4.Converse.FormalEndpoint
import Z2BM4.Converse.CommonChart
import Z2BM4.Converse.SegmentRows

/-! From closure under the finite formal-endpoint vocabulary to ordinary
seed labels inside one coded well-order. All tuple lengths belong to the
model. The row indices range over the prescribed external height. -/
namespace Z2BM4.FormalEndpoint
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S)
open DiagramColumns (Num Real member below column)
open OrdinalChart (Code IsWellOrder InitialIso Below)
universe u
variable {M : Structure.{0,0,0,u} sig}

theorem ordinary_invariant (hM : Theory.Models M Z2) (H r : Nat) {A B : Code M}
    (wa : IsWellOrder A) (wb : IsWellOrder B) {x y z t : Num M}
    (fx : member x A.field) (fy : member y B.field) (fz : member z A.field) (ft : member t B.field)
    (xy : InitialIso A x B y) (zt : InitialIso A z B t) :
    atPair (ordinary H r) A x z ↔ atPair (ordinary H r) B y t := by
  obtain ⟨o,E,ord,rows⟩ := DiagramRecursion.rows hM A wa (number M H)
  obtain ⟨o',E',ord',rows'⟩ := DiagramRecursion.rows hM B wb (number M H)
  rw [ordinary_read hM A wa H r x z fz ord rows,ordinary_read hM B wb H r y t ft ord' rows']
  exact OrdinaryReflection.pointInvariant hM wa wb ord ord' rows rows' fx fz fy ft xy zt

theorem invariant (hM : Theory.Models M Z2) (H : Nat) :
    CommonChart.Invariant (vocabulary H) (Env.empty (M := M)) where
  top := fun r _ _ _ _ _ _ _ _ iso => (presentationInvariant hM H r.val iso).mp
  row := fun r _ _ wa wb _ _ _ _ fx fy fz ft xy zt =>
    (ordinary_invariant hM H r.val wa wb fx fy fz ft xy zt).mp

/-- For an existing copy, change the presentation of the target point and
push the actual output word along the graph of the specified isomorphism. -/
private theorem moveCopy (hM : Theory.Models M Z2) {H k : Nat} (q : Fin k → Unary)
    {W A B : Code M} (wa : IsWellOrder A) (wb : IsWellOrder B) {a b n f g : Num M}
    (iso : InitialIso A a B b) (src : InChart W n f) (cp : Copies H q W A a n f g) :
    ∃ v, Copies H q W B b n f v := by
  obtain ⟨G,graph⟩ := iso
  have gb : GraphRow.TupleBelow A.lt n g a := ⟨cp.1,by
    intro i hi z gz
    obtain ⟨u,fu,_⟩ := src.1 i hi
    exact (cp.2 i hi _ fu _ gz).1⟩
  obtain ⟨v,vb,aligned⟩ := (OrdinaryReflection.tupleTransport hM graph).1 n g gb
  have point {z w : Num M} (zw : column G z w) : InitialIso A z B w := by
    obtain ⟨J,j,_⟩ := graph.restrict hM wa.trans wb.trans zw
    exact ⟨J,j⟩
  refine ⟨v,vb.1,?_⟩
  intro i hi x fx y vy
  obtain ⟨z,gz,_⟩ := cp.1 i hi
  have zy := aligned i hi z gz y vy
  obtain ⟨za,fix,bdy,inside⟩ := cp.2 i hi x fx z gz
  have yb := vb.2 i hi y vy
  refine ⟨yb,fun xb => (fix (OrdinalChart.pullBelow hM wb.trans wa.trans xb
    ((show InitialIso A a B b from ⟨G,graph⟩).symm hM))).trans hM (point zy),?_,?_⟩
  · intro r edge
    exact (ordinary_invariant hM H r.val wa wb za.1 yb.1 za.2.1 yb.2.1 (point zy) ⟨G,graph⟩).mp (bdy r edge)
  · intro j hj t ft u vu
    obtain ⟨s,gs,_⟩ := cp.1 j hj
    have su := aligned j hj s gs u vu
    obtain ⟨ord,rows⟩ := inside j hj t ft s gs
    exact ⟨fun lt => (graph.2.2.2 _ _ _ _ zy su).2.mp (ord lt),fun r e =>
      (ordinary_invariant hM H r.val wa wb za.1 yb.1 (graph.1 _ _ su).1.1 (graph.1 _ _ su).2.1
        (point zy) (point su)).mp (rows r e)⟩

/-- The universal target-chart condition can be checked in any one
presentation. The source still ranges over every well-order of the model. -/
theorem formula_here (hM : Theory.Models M Z2) (H k : Nat) (A : Code M) (wo : IsWellOrder A)
    (a : Num M) (af : member a A.field) :
    atPoint (formula H k) A a ↔ ∀ (W : Code M), IsWellOrder W → ∀ n f, InChart W n f →
      ∃ g, Copies H (fun r : Fin k => formula H r.val) W A a n f g := by
  rw [formula_read]
  refine ⟨fun h => h A a wo af (InitialIso.refl hM A a),?_⟩
  intro localCopy B b wb _ iso W ww n f src
  obtain ⟨g,c⟩ := localCopy W ww n f src
  exact moveCopy hM _ wo wb iso src c

theorem below_number (hM : Theory.Models M Z2) (n : Num M) (h : Nat) :
    below n (number M h) ↔ ∃ r : Fin h, n = number M r.val := by
  induction h with
  | zero => exact ⟨fun lt => (DiagramColumns.below_zero hM n lt).elim,fun ⟨r,_⟩ => Fin.elim0 r⟩
  | succ h ih =>
    rw [number,DiagramColumns.below_succ hM,ih]
    constructor
    · rintro (⟨r,eq⟩ | eq)
      · exact ⟨r.castSucc,eq⟩
      · exact ⟨Fin.last h,eq⟩
    · rintro ⟨r,eq⟩
      by_cases lt : r.val < h
      · exact .inl ⟨⟨r.val,lt⟩,eq⟩
      · have same : r.val = h := Nat.le_antisymm (Nat.le_of_lt_succ r.isLt) (Nat.le_of_not_lt lt)
        exact .inr (eq.trans (congrArg (number M) same))

private def OrdinaryCopies (H k : Nat) (A : Code M) (a b n f g : Num M) : Prop :=
  Tuple n g ∧ ∀ i, below i n → ∀ x, Entry f i x → ∀ y, Entry g i y →
    A.lt y a ∧ (A.lt x a → y = x) ∧
    (∀ r : Fin k, atPair (ordinary H r.val) A x b → atPair (ordinary H r.val) A y a) ∧
    ∀ j, below j n → ∀ u, Entry f j u → ∀ v, Entry g j v →
      (A.lt x u → A.lt y v) ∧ ∀ r : Fin H, atPair (ordinary H r.val) A x u → atPair (ordinary H r.val) A y v

private theorem ordinaryCopies_read (hM : Theory.Models M Z2) (H k : Nat) (A : Code M)
    (wo : IsWellOrder A) {o E : Real M} (ord : ∀ x y, DiagramFormula.labelLess o x y ↔ A.lt x y)
    (rows : DiagramRecursion.RowsOn A (number M H) o E) {a b n f g : Num M}
    (af : member a A.field) (bf : member b A.field) (src : GraphRow.TupleBelow A.lt n f b) :
    GraphRow.Copies A.lt (DiagramFormula.historyEntry E) (number M H) (number M k) a b n f g ↔
      OrdinaryCopies H k A a b n f g := by
  have hit l (n : Nat) (r : Fin n) (x z : Num M) (zf : member z A.field) (eq : l = number M r.val) :
      atPair (ordinary H r.val) A x z ↔ DiagramFormula.historyEntry E l x z :=
    eq ▸ ordinary_read hM A wo H r.val x z zf ord rows
  constructor
  · rintro ⟨tg,cp⟩
    refine ⟨tg,?_⟩
    intro i hi x fx y gy
    obtain ⟨ya,fix,bdy,inside⟩ := cp i hi x fx y gy
    refine ⟨ya,fix,fun r e => (hit _ k r y a af rfl).mpr
      (bdy _ ((below_number hM _ k).mpr ⟨r,rfl⟩) ((hit _ k r x b bf rfl).mp e)),?_⟩
    intro j hj u fu v gv
    obtain ⟨lt,edge⟩ := inside j hj u fu v gv
    exact ⟨lt,fun r e => (hit _ H r y v (cp j hj u fu v gv).1.1 rfl).mpr
      (edge _ ((below_number hM _ H).mpr ⟨r,rfl⟩) ((hit _ H r x u (src.2 j hj u fu).1 rfl).mp e))⟩
  · rintro ⟨tg,cp⟩
    refine ⟨tg,?_⟩
    intro i hi x fx y gy
    obtain ⟨ya,fix,bdy,inside⟩ := cp i hi x fx y gy
    refine ⟨ya,fix,?_,?_⟩
    · intro l lk e
      obtain ⟨r,eq⟩ := (below_number hM l k).mp lk
      exact (hit _ k r y a af eq).mp (bdy r ((hit _ k r x b bf eq).mpr e))
    · intro j hj u fu v gv
      obtain ⟨lt,edge⟩ := inside j hj u fu v gv
      refine ⟨lt,?_⟩
      intro l lh e
      obtain ⟨r,eq⟩ := (below_number hM l H).mp lh
      exact (hit _ H r y v (cp j hj u fu v gv).1.1 eq).mp (edge r ((hit _ H r x u (src.2 j hj u fu).1 eq).mpr e))

private theorem ordinary_here (hM : Theory.Models M Z2) (H k : Nat) (hk : k < H)
    (A : Code M) (wo : IsWellOrder A) {a b : Num M} (lt : A.lt a b) :
    atPair (ordinary H k) A a b ↔ ∀ n f, GraphRow.TupleBelow A.lt n f b → ∃ g, OrdinaryCopies H k A a b n f g := by
  obtain ⟨o,E,ord,rows⟩ := DiagramRecursion.rows hM A wo (number M H)
  rw [ordinary_read hM A wo H k a b lt.2.1 ord rows,OrdinaryReflection.row_iff wo ord rows b lt.2.1]
  have small := (below_number hM (number M k) H).mpr ⟨⟨k,hk⟩,rfl⟩
  refine ⟨fun h n f src => ?_,fun h => ⟨lt,small,fun n f src => ?_⟩⟩
  · obtain ⟨g,c⟩ := h.2.2 n f src
    exact ⟨g,(ordinaryCopies_read hM H k A wo ord rows lt.1 lt.2.1 src).mp c⟩
  · obtain ⟨g,c⟩ := h n f src
    exact ⟨g,(ordinaryCopies_read hM H k A wo ord rows lt.1 lt.2.1 src).mpr c⟩

/-- Closing a cut under least-diagram witnesses must preserve the unary
tests of the ambient formal endpoint at the copied coordinates. -/
def CutCopies (H : Nat) (W A : Code M) (a n f g : Num M) : Prop :=
  Tuple n g ∧ ∀ i, below i n → ∀ x, Entry f i x → ∀ y, Entry g i y →
    A.lt y a ∧ (Below W x A a → InitialIso W x A y) ∧
    (∀ r : Fin H, atPoint (formula H r.val) W x → atPoint (formula H r.val) A y) ∧
    ∀ j, below j n → ∀ u, Entry f j u → ∀ v, Entry g j v →
      (W.lt x u → A.lt y v) ∧ ∀ r : Fin H,
        atPair (ordinary H r.val) W x u → atPair (ordinary H r.val) A y v

def ClosedCut (H : Nat) (A : Code M) (a : Num M) : Prop :=
  ∀ (W : Code M), IsWellOrder W → ∀ n f, InChart W n f → ∃ g, CutCopies H W A a n f g

/-- Inside a cut closed under ambient diagrams, a source formal boundary
edge is equivalent to the corresponding ordinary edge to the cut point.
The induction is on the external row index; the input length is arbitrary. -/
theorem agreement (hM : Theory.Models M Z2) {A : Code M} (wo : IsWellOrder A) {a : Num M}
    (H : Nat) (cut : ClosedCut H A a) (k : Nat) : k < H → ∀ x, A.lt x a →
    (atPoint (formula H k) A x ↔ atPair (ordinary H k) A x a) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro kh x xa
    rw [formula_here hM H k A wo x xa.1, ordinary_here hM H k kh A wo xa]
    constructor
    · intro allCharts n f src
      obtain ⟨g,tg,cp⟩ := allCharts A wo n f ⟨src.1,fun i hi u hu => (src.2 i hi u hu).1⟩
      refine ⟨g,tg,?_⟩
      intro i hi u fu v gv
      obtain ⟨vx,fix,keep,inside⟩ := cp i hi u fu v gv
      refine ⟨vx,?_,?_,inside⟩
      · intro ux
        have same := fix ⟨u,ux,InitialIso.refl hM A u⟩
        exact OrdinalChart.point_unique hM wo vx.1 ux.1 same (InitialIso.refl hM A u)
      · intro r eu
        exact keep r ((ih r.val r.isLt (Nat.lt_trans r.isLt kh) u (src.2 i hi u fu)).mpr eu)
    · intro small W ww n f src
      obtain ⟨g,tg,toCut⟩ := cut W ww n f src
      have ga : GraphRow.TupleBelow A.lt n g a := ⟨tg,by
        intro i hi u gu
        obtain ⟨s,fs,_⟩ := src.1 i hi
        exact (toCut i hi s fs u gu).1⟩
      obtain ⟨t,tt,toX⟩ := small n g ga
      refine ⟨t,tt,?_⟩
      intro i hi s fs v tv
      obtain ⟨u,gu,_⟩ := tg i hi
      obtain ⟨ua,pinU,bdyU,insideU⟩ := toCut i hi s fs u gu
      obtain ⟨vx,pinV,bdyV,insideV⟩ := toX i hi u gu v tv
      refine ⟨vx,?_,?_,?_⟩
      · rintro ⟨z,zx,sz⟩
        have su := pinU ⟨z,wo.trans zx xa,sz⟩
        have uz : u = z := OrdinalChart.point_unique hM wo ua.1 zx.1 su sz
        exact (pinV (uz ▸ zx)) ▸ su
      · intro l e
        exact bdyV l ((ih l.val l.isLt (Nat.lt_trans l.isLt kh) u ua).mp
          (bdyU ⟨l.val,Nat.lt_trans l.isLt kh⟩ e))
      · intro j hj s' fs' v' tv'
        obtain ⟨u',gu',_⟩ := tg j hj
        obtain ⟨orderU,eU⟩ := insideU j hj s' fs' u' gu'
        obtain ⟨orderV,eV⟩ := insideV j hj u' gu' v' tv'
        exact ⟨fun e => orderV (orderU e),fun l e => eV l (eU l e)⟩

theorem cutAtTop (hM : Theory.Models M Z2) {A : Code M} (wo : IsWellOrder A) {a : Num M}
    (af : member a A.field) (H : Nat) (cut : ClosedCut H A a) (k : Fin H) :
    atPoint (formula H k.val) A a := by
  apply (formula_here hM H k.val A wo a af).mpr
  intro W ww n f src
  obtain ⟨g,tg,cp⟩ := cut W ww n f src
  refine ⟨g,tg,?_⟩
  intro i hi x fx y gy
  obtain ⟨ya,fix,keep,rest⟩ := cp i hi x fx y gy
  refine ⟨ya,fix,?_,rest⟩
  intro l e
  have bound := Nat.lt_trans l.isLt k.isLt
  exact (agreement hM wo H cut l.val bound y ya).mp (keep ⟨l.val,bound⟩ e)

/-- A closed formal-endpoint cut supplies both seed labels on one internal
well-order. All rows belong to one height and use the same point p. -/
theorem seedBelowCut (hM : Theory.Models M Z2) {A : Code M} (wo : IsWellOrder A) {a : Num M}
    (af : member a A.field) (H : Nat) (cut : ClosedCut H A a) :
    ∃ p, A.lt p a ∧ ∀ r : Fin H, atPair (ordinary H r.val) A p a := by
  let z := DiagramColumns.zero M
  let n := DiagramColumns.succ z
  let f := SegmentRows.singleton a
  have zi : below z n := (DiagramColumns.below_succ hM _ _).mpr (.inr rfl)
  have fa : Entry f z a := (SegmentRows.singleton_read hM a z a).mpr ⟨rfl,rfl⟩
  have src : InChart A n f := ⟨SegmentRows.singleton_tuple hM a,by
    intro i _ x fx
    exact ((SegmentRows.singleton_read hM a i x).mp fx).2 ▸ af⟩
  obtain ⟨g,tg,cp⟩ := cut A wo n f src
  obtain ⟨p,gp,_⟩ := tg z zi
  obtain ⟨pa,_,keep,_⟩ := cp z zi a fa p gp
  refine ⟨p,pa,fun r => ?_⟩
  exact (agreement hM wo H cut r.val r.isLt p pa).mp (keep r (cutAtTop hM wo af H cut r))

/-- The copy may fill the original field. Adjoin a greatest point in a
coded chart and place the old lower and upper labels strictly below it.
This supplies the extra bound used by an initial matrix representation. -/
theorem boundedSeed (hM : Theory.Models M Z2) {A : Code M} (wo : IsWellOrder A) {a : Num M}
    (af : member a A.field) (H : Nat) (cut : ClosedCut H A a) :
    ∃ (B : Code M) (o hist : Real M) (p b c : Num M), IsWellOrder B ∧
      (∀ x y, DiagramFormula.labelLess o x y ↔ B.lt x y) ∧
      DiagramRecursion.RowsOn B (number M H) o hist ∧ B.lt p b ∧ B.lt b c ∧
      ∀ k, below k (number M H) → DiagramFormula.historyEntry hist k p b := by
  obtain ⟨u,ua,edge⟩ := seedBelowCut hM wo af H cut
  obtain ⟨top,chart,points⟩ := OrdinalTypes.wholeOrder hM A wo
  obtain ⟨t,rfl⟩ := Quotient.exists_rep top
  have smaller := chart.below a af
  rw [points a af] at smaller
  obtain ⟨b,bc,ab⟩ := (OrdinalTypes.type_lt hM (y := t)).mp smaller
  obtain ⟨p,pb,up⟩ := ab.restrict hM wo.trans t.wellOrder.trans ua
  obtain ⟨o,hist,ord,rows⟩ := DiagramRecursion.rows hM t.code t.wellOrder (number M H)
  refine ⟨t.code,o,hist,p,b,t.point,t.wellOrder,ord,rows,pb,bc,?_⟩
  intro k kh
  obtain ⟨r,rfl⟩ := (below_number hM k H).mp kh
  exact (ordinary_read hM _ t.wellOrder H r.val p b bc.1 ord rows).mp
    ((ordinary_invariant hM H r.val wo t.wellOrder ua.1 pb.1 af bc.1 up ab).mp (edge r))

end Z2BM4.FormalEndpoint
