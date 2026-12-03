import Z2BM4.Converse.ReflectionBlock
import Z2BM4.Converse.DiagramLabels

/-! Iteration of the finite block replacement at a model-internal number of
rounds. Each entry of the trajectory records its own prefix length and word. -/
namespace Z2BM4.BlockIteration
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT ST historyEntry)
open DiagramColumns (Num Real zero succ below member column pair)
open GraphRow (Tuple TupleBelow EntryValue tupleAt tuple_read)
open OrdinalChart (Code IsWellOrder)
universe u
variable {M : Structure.{0,0,0,u} sig}
private abbrev bv {B F : SortContext sig} {k} (v : Variable B k) : Term sig B F k := .bvar v
private abbrev fv {B F : SortContext sig} {k} (v : Variable F k) : Term sig B F k := .fvar v
private abbrev wk {B F : SortContext sig} {k} (t : Term sig B F k) := t.weakenBound N
private abbrev suc (t : NT B F) : NT B F := .app (σ := sig) Func.succ (.cons t .nil)
private abbrev zro : NT B F := .app (σ := sig) Func.zero .nil

structure Path (G : Real M) (start n p : Num M) : Prop where
  total : Tuple (succ n) p
  initial : EntryValue p (zero M) start
  edges : ∀ i, below i n → ∀ x y, EntryValue p i x → EntryValue p (succ i) y → column G x y
  live : ∃ x y, EntryValue p n x ∧ column G x y

private def pathStage : OpenFormula sig [N,N,S] :=
  let n := fv (.here : Variable [N,N,S] N)
  let start := fv (.there .here : Variable [N,N,S] N)
  let G := fv (.there (.there .here) : Variable [N,N,S] S)
  .existsE N <| .conj (tupleAt (suc (wk n)) (bv .here)) <|
    .conj (GraphRow.entry (bv .here) zro (wk start)) <|
    .conj (.forallE N <| .imp (DiagramColumns.belowAt (bv .here) (wk (wk n))) <|
      .forallE N <| .forallE N <|
        let i := bv (.there (.there .here))
        let x := bv (.there .here)
        let y := bv .here
        let p := bv (.there (.there (.there .here)))
        .imp (GraphRow.entry p i x) <| .imp (GraphRow.entry p (suc i) y) <|
          DiagramColumns.columnAt (wk (wk (wk (wk G)))) x y) <|
    .existsE N <| .existsE N <|
       .conj (GraphRow.entry (bv (.there (.there .here))) (wk (wk (wk n))) (bv (.there .here)))
         (DiagramColumns.columnAt (wk (wk (wk G))) (bv (.there .here)) (bv .here))

private def pathParams (G : Real M) (start : Num M) : Env M [] [N,S] :=
  ((Env.empty (M := M)).pushFree (sort := S) G).pushFree (sort := N) start

private theorem pathStage_read (G : Real M) (start n : Num M) :
    pathStage.satisfies ((pathParams G start).pushFree n) ↔
      ∃ p, Path G start n p := by
  simp only [pathStage,Formula.satisfies,GraphRow.entry_read,DiagramColumns.below_read,
    DiagramColumns.column_read,tuple_read,wk,Term.eval_weakenBound]
  constructor
  · rintro ⟨p,ft,fi,ed,el⟩; exact ⟨p,ft,fi,ed,el⟩
  · rintro ⟨p,h⟩; exact ⟨p,h.total,h.initial,h.edges,h.live⟩

private theorem ltSucc (hM : Theory.Models M Z2) (n : Num M) :
    below n (succ n) := (DiagramColumns.below_succ hM n n).mpr (.inr rfl)

private theorem noSelf (hM : Theory.Models M Z2) (n : Num M) : ¬ below n n := by
  have add0 : ∀ i : Num M, DiagramPairing.add i (zero M) = i := hM _ .addZero
  simpa only [add0] using DiagramPairing.not_add_below hM n (zero M)

private theorem succMono (hM : Theory.Models M Z2) {i j : Num M} (ij : below i j) : below (succ i) (succ j) := by
  rcases DiagramPairing.below_trichotomy hM (succ i) j with ij' | eq | ji
  · exact (DiagramColumns.below_succ hM _ _).mpr (.inl ij')
  · exact eq ▸ ltSucc hM _
  · rcases (DiagramColumns.below_succ hM j i).mp ji with ji | rfl
    · exact (noSelf hM i (DiagramPairing.below_trans hM ij ji)).elim
    · exact (noSelf hM _ ij).elim

/-- A single numerical trajectory records all stages, including when n is
nonstandard. Only liveness of the start and of targets of edges is required. -/
theorem path (hM : Theory.Models M Z2) (G : Real M) (start n : Num M) (ini : ∃ y, column G start y)
    (step : ∀ {x y}, column G x y → ∃ z, column G y z) : ∃ p, Path G start n p := by
  refine DiagramColumns.inductionOnFormula hM pathStage (pathParams G start) (fun i => ∃ p, Path G start i p) ?_ ?_ ?_ n
  · intro i
    exact pathStage_read (M := M) G start i
  · obtain ⟨y,hy⟩ := ini
    have here := (SegmentRows.singleton_read hM start (zero M) start).mpr ⟨rfl,rfl⟩
    exact ⟨SegmentRows.singleton start,SegmentRows.singleton_tuple hM start,here,
      fun i hi => (DiagramColumns.below_zero hM i hi).elim,⟨start,y,here,hy⟩⟩
  · rintro j ⟨p,hp⟩
    obtain ⟨x,y,px,xy⟩ := hp.live
    obtain ⟨z,yz⟩ := step xy
    obtain ⟨q,read⟩ := DiagramLabels.appendPoint hM (succ j) p y hp.total
    have old i (hi : below i (succ j)) v : EntryValue q i v ↔ EntryValue p i v := by
      rw [read]
      exact ⟨fun h => h.elim (fun e => (noSelf hM _ (e.1 ▸ hi)).elim) And.right,
        fun pv => .inr ⟨hi,pv⟩⟩
    have endAt v : EntryValue q (succ j) v ↔ v=y := by
      rw [read]; simp [noSelf hM]
    have firstBelow : below (zero M) (succ j) := by
      rcases DiagramPairing.below_trichotomy hM (zero M) j with hj | eq | hj
      · exact (DiagramColumns.below_succ hM _ _).mpr (.inl hj)
      · exact (DiagramColumns.below_succ hM _ _).mpr (.inr eq)
      · exact (DiagramColumns.below_zero hM _ hj).elim
    refine ⟨q,?_,(old _ firstBelow _).mpr hp.initial,?_,⟨y,z,(endAt y).mpr rfl,yz⟩⟩
    · intro i hi
      rcases (DiagramColumns.below_succ hM i _).mp hi with hi | rfl
      · obtain ⟨v,pv,uniq⟩ := hp.total i hi
        exact ⟨v,(old i hi v).mpr pv,fun v' qv => uniq v' ((old i hi v').mp qv)⟩
      · exact ⟨y,(endAt y).mpr rfl,fun v => (endAt v).mp⟩
    · intro i hi x' y' px' py'
      rcases (DiagramColumns.below_succ hM i j).mp hi with ij | rfl
      · exact hp.edges i ij x' y' ((old i hi _).mp px') ((old _ (succMono hM ij) _).mp py')
      · obtain ⟨v,_,onlyV⟩ := hp.total i hi
        have eq := (onlyV x' ((old i hi x').mp px')).trans (onlyV x px).symm
        rw [eq,(endAt y').mp py']
        exact xy


/-- Both ends of a round are numerical pairs of a prefix width and the
corresponding word. The incoming word is retained verbatim on its domain. -/
def Round (W : Code M) (H : Real M) (k a b z g s t : Num M) : Prop :=
  ∃ w f q image, s = pair w f ∧ t = pair (DiagramPairing.add w z) q ∧
    TupleBelow W.lt w f a ∧ ReflectionBlock.Witness W H k a b w z f g image ∧
    TupleBelow W.lt (DiagramPairing.add w z) q a ∧
    (∀ i, below i w → ∀ x, EntryValue q i x ↔ EntryValue f i x) ∧
    ∀ j, below j z → ∀ y, EntryValue q (DiagramPairing.add w j) y ↔ EntryValue image j y

private inductive Slot | src | dst | rank | lo | hi | width | block | oldWidth | newWidth | old | new | image
  | indexI | indexJ | oldX | oldY | newX | newY | rowIndex deriving DecidableEq
private structure Terms (B F : SortContext sig) where
  num : Slot → NT B F
  field : ST B F
  order : ST B F
  hist : ST B F
private structure Values (M : Structure.{0,0,0,u} sig) where
  num : Slot → Num M
  W : Code M
  hist : Real M
private def Terms.eval (t : Terms B F) (η : Env M B F) : Values M :=
  ⟨fun i => (t.num i).eval η,⟨t.field.eval η,t.order.eval η⟩,t.hist.eval η⟩
private def Terms.bind (t : Terms B F) (i : Slot) : Terms (N::B) F :=
  ⟨fun j => if j=i then bv .here else wk (t.num j),wk t.field,wk t.order,wk t.hist⟩
private def Values.bind (v : Values M) (i : Slot) (n : Num M) : Values M :=
  {v with num := fun j => if j=i then n else v.num j}
private theorem bind_read (t : Terms B F) (η : Env M B F) (i : Slot) (x : Num M) :
    (t.bind i).eval (η.pushBound x) = (t.eval η).bind i x := by
  unfold Terms.eval Terms.bind Values.bind
  simp only [wk,Term.eval_weakenBound]
  congr 1
  funext j
  by_cases eq : j=i
  · simp only [if_pos eq]; rfl
  · simp only [if_neg eq,Term.eval_weakenBound]

private inductive Test
  | pairEq (s x y : Slot) | addEq (s x y : Slot) | small (i w : Slot)
  | lt (x y : Slot) | row (l x y : Slot) | tuple (w f : Slot)
  | entry (f i x : Slot) | shifted (f w j x : Slot)
  | both (p q : Test) | imp (p q : Test) | iff (p q : Test)
  | all (i : Slot) (p : Test) | someN (i : Slot) (p : Test)

private abbrev sumAt (i j : NT B F) : NT B F := .app (σ := sig) Func.add (.cons i (.cons j .nil))
private def Test.write (t : Terms B F) : Test → Formula sig B F
  | .pairEq s x y => .equal (t.num s) (DiagramColumns.pairAt (t.num x) (t.num y))
  | .addEq s x y => .equal (t.num s) (sumAt (t.num x) (t.num y))
  | .small i w => DiagramColumns.belowAt (t.num i) (t.num w)
  | .lt x y => OrdinalChart.ltAt t.field t.order (t.num x) (t.num y)
  | .row l x y => DiagramColumns.columnAt t.hist (t.num l) (DiagramColumns.pairAt (t.num x) (t.num y))
  | .tuple w f => tupleAt (t.num w) (t.num f)
  | .entry f i x => GraphRow.entry (t.num f) (t.num i) (t.num x)
  | .shifted f w j x => GraphRow.entry (t.num f) (sumAt (t.num w) (t.num j)) (t.num x)
  | .both p q => .conj (p.write t) (q.write t)
  | .imp p q => .imp (p.write t) (q.write t)
  | .iff p q => .iff (p.write t) (q.write t)
  | .all i p => .forallE N (p.write (t.bind i))
  | .someN i p => .existsE N (p.write (t.bind i))

private def Test.holds (t : Values M) : Test → Prop
  | .pairEq s x y => t.num s = pair (t.num x) (t.num y)
  | .addEq s x y => t.num s = DiagramPairing.add (t.num x) (t.num y)
  | .small i w => DiagramColumns.below (t.num i) (t.num w)
  | .lt x y => t.W.lt (t.num x) (t.num y)
  | .row l x y => historyEntry t.hist (t.num l) (t.num x) (t.num y)
  | .tuple w f => Tuple (t.num w) (t.num f)
  | .entry f i x => EntryValue (t.num f) (t.num i) (t.num x)
  | .shifted f w j x => EntryValue (t.num f) (DiagramPairing.add (t.num w) (t.num j)) (t.num x)
  | .both p q => p.holds t ∧ q.holds t
  | .imp p q => p.holds t → q.holds t
  | .iff p q => p.holds t ↔ q.holds t
  | .all i p => ∀ x, p.holds (t.bind i x)
  | .someN i p => ∃ x, p.holds (t.bind i x)

private theorem Test.correct (p : Test) (t : Terms B F) (η : Env M B F) :
    (p.write t).satisfies η ↔ p.holds (t.eval η) := by
  induction p generalizing B with
  | pairEq | addEq => rfl
  | row => exact DiagramColumns.column_read ..
  | lt => exact OrdinalChart.lt_read ..
  | small => exact DiagramColumns.below_read ..
  | tuple => exact tuple_read ..
  | entry | shifted => exact GraphRow.entry_read ..
  | both p q hp hq => exact and_congr (hp t η) (hq t η)
  | imp p q hp hq => exact imp_congr (hp t η) (hq t η)
  | iff p q hp hq => exact iff_congr (hp t η) (hq t η)
  | all i p ih => exact forall_congr' (fun x => (ih _ _).trans (by rw [bind_read]))
  | someN i p ih => exact exists_congr (fun x => (ih _ _).trans (by rw [bind_read]))

private def indices (i w : Slot) (p : Test) : Test := .all i (.imp (.small i w) p)
private def values (f i x : Slot) (p : Test) : Test := .all x (.imp (.entry f i x) p)
private def bound (w f : Slot) : Test := .both (.tuple w f) <|
  indices .indexI w <| values f .indexI .oldX <| .lt .oldX .lo
private def witnessTest : Test :=
  .both (bound .width .image) <|
  .both (indices .indexI .oldWidth <| values .old .indexI .oldX <| indices .indexJ .width <| values .image .indexJ .newY <|
    .lt .oldX .newY) <|
  .both (indices .indexI .oldWidth <| values .old .indexI .oldX <| indices .indexJ .width <| values .block .indexJ .oldY <|
    values .image .indexJ .newY <| .all .rowIndex <| .imp (.row .rowIndex .oldX .oldY) (.row .rowIndex .oldX .newY)) <|
  .both (indices .indexJ .width <| values .block .indexJ .oldY <| values .image .indexJ .newY <| indices .indexI .width <|
    values .block .indexI .oldX <| values .image .indexI .newX <| .both (.imp (.lt .oldY .oldX) (.lt .newY .newX)) <|
      .all .rowIndex <| .imp (.row .rowIndex .oldY .oldX) (.row .rowIndex .newY .newX)) <|
  indices .indexJ .width <| values .block .indexJ .oldY <| values .image .indexJ .newY <| indices .rowIndex .rank <|
    .imp (.row .rowIndex .oldY .hi) (.row .rowIndex .newY .lo)

private def witnessTerms (field order E : DiagramFormula.ST B F) (k a b w z f g v : NT B F) : Terms B F where
  num
    | .rank => k | .lo => a | .hi => b | .oldWidth => w | .width => z
    | .old => f | .block => g | .image => v | _ => k
  field := field
  order := order
  hist := E

/-- The block witness as a native formula, uniformly in the two words and all the pivot data. -/
def witnessAt (field order E : DiagramFormula.ST B F) (k a b w z f g v : NT B F) : Formula sig B F :=
  witnessTest.write (witnessTerms field order E k a b w z f g v)

theorem witness_read (field order E : DiagramFormula.ST B F) (k a b w z f g v : NT B F) (η : Env M B F) :
    (witnessAt field order E k a b w z f g v).satisfies η ↔ ReflectionBlock.Witness
      ⟨field.eval η,order.eval η⟩ (E.eval η) (k.eval η) (a.eval η) (b.eval η) (w.eval η) (z.eval η)
      (f.eval η) (g.eval η) (v.eval η) := by
  apply (witnessTest.correct _ _).trans
  simp only [witnessTest,bound,indices,values,Test.holds,Values.bind,Terms.eval,witnessTerms,
    reduceCtorEq,if_true,if_false]
  exact ⟨fun ⟨bd,ord,pre,ins,edge⟩ => ⟨bd,ord,pre,ins,edge⟩,
    fun r => ⟨r.bounded,r.prefixOrder,r.prefixRows,r.inside,r.boundary⟩⟩

private def roundTest : Test :=
  .someN .oldWidth <| .someN .old <| .someN .new <| .someN .image <| .someN .newWidth <|
  .both (.addEq .newWidth .oldWidth .width) <|
  .both (.pairEq .src .oldWidth .old) <| .both (.pairEq .dst .newWidth .new) <|
  .both (bound .oldWidth .old) <| .both witnessTest <| .both (bound .newWidth .new) <|
  .both (indices .indexI .oldWidth <| .all .oldX <| .iff (.entry .new .indexI .oldX) (.entry .old .indexI .oldX)) <|
  indices .indexJ .width <| .all .oldY <| .iff (.shifted .new .oldWidth .indexJ .oldY) (.entry .image .indexJ .oldY)

private abbrev Inputs : SortContext sig := [N,N,N,N,N,N,N,S,S,S]
private def terms : Terms [] Inputs where
  num
    | .src => fv .here
    | .dst => fv (.there .here)
    | .rank => fv (.there (.there .here))
    | .lo => fv (.there (.there (.there .here)))
    | .hi => fv (.there (.there (.there (.there .here))))
    | .width => fv (.there (.there (.there (.there (.there .here)))))
    | .block => fv (.there (.there (.there (.there (.there (.there .here))))))
    | _ => fv .here
  hist := fv (.there (.there (.there (.there (.there (.there (.there .here)))))))
  field := fv (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))
  order := fv (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))

theorem roundGraph (hM : Theory.Models M Z2) (W : Code M) (H : Real M) (k a b z g : Num M) :
    ∃ T : Real M, ∀ s t, column T s t ↔ Round W H k a b z g s t := by
  let η := ((((((((Env.empty (M := M)).pushFree (sort := S) W.order).pushFree (sort := S) W.field).pushFree
    (sort := S) H).pushFree (sort := N) g).pushFree (sort := N) z).pushFree (sort := N) b).pushFree
    (sort := N) a).pushFree (sort := N) k
  obtain ⟨T,graph⟩ := FirstGap.graphOfFormula hM (roundTest.write terms) η
  refine ⟨T,fun s t => (graph s t).trans ((roundTest.correct terms _).trans ?_)⟩
  simp only [roundTest,witnessTest,bound,indices,values,Test.holds,Values.bind,Terms.eval,terms,η,
    reduceCtorEq,if_true,if_false,Term.eval,Env.pushFree]
  constructor
  · rintro ⟨w,f,q,image,v,rfl,src,dst,bound,wit,nBound,front,back⟩
    obtain ⟨im,ord,pre,inside,boundary⟩ := wit
    exact ⟨w,f,q,image,src,dst,bound,⟨im,ord,pre,inside,boundary⟩,nBound,front,back⟩
  · rintro ⟨w,f,q,image,src,dst,bound,wit,nBound,front,back⟩
    exact ⟨w,f,q,image,DiagramPairing.add w z,rfl,src,dst,bound,⟨wit.bounded,wit.prefixOrder,wit.prefixRows,
      wit.inside,wit.boundary⟩,nBound,front,back⟩

/-- One word contains a legal succession of block replacements at every
internal round. The original upper block is held fixed. The retained prefix
is the actual growing prefix word recorded at the preceding round. -/
theorem iterate (hM : Theory.Models M Z2) {W : Code M} (wo : IsWellOrder W)
    {h k a b w z f g : Num M} {o H : Real M} (ord : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W h o H) (bf : member b W.field) (ab : historyEntry H k a b)
    (low : TupleBelow W.lt w f a) (high : TupleBelow W.lt z g b)
    (starts : ∀ j, below j z → ∀ y, EntryValue g j y → W.lt a y ∨ a=y) (n : Num M) :
    ∃ p, Tuple (succ n) p ∧ EntryValue p (zero M) (pair w f) ∧
      ∀ i, below i n → ∀ s t, EntryValue p i s → EntryValue p (succ i) t → Round W H k a b z g s t := by
  have next {u v} (uv : TupleBelow W.lt u v a) :
      ∃ t, Round W H k a b z g (pair u v) t := by
    obtain ⟨image,wit⟩ := ReflectionBlock.reflect hM wo ord rows bf ab uv high starts
    obtain ⟨q,qt,front,back⟩ := ReflectionBlock.join hM uv.1 wit.bounded.1
    refine ⟨pair (DiagramPairing.add u z) q,u,v,q,image,rfl,rfl,uv,wit,⟨qt,?_⟩,front,back⟩
    intro i hi x qx
    rcases (DiagramPairing.split_add hM i u z).mp hi with iw | ⟨j,jz,rfl⟩
    · exact uv.2 i iw x ((front i iw x).mp qx)
    · exact wit.bounded.2 j jz x ((back j jz x).mp qx)
  obtain ⟨G,edges⟩ := roundGraph hM W H k a b z g
  obtain ⟨u,hu⟩ := next low
  obtain ⟨p,hp⟩ := path hM G (pair w f) n ⟨u,(edges _ _).mpr hu⟩ (by
    intro s t st
    obtain ⟨w',f',q,image,_,rfl,_,_,belowA,_,_⟩ := (edges s t).mp st
    obtain ⟨v,r⟩ := next belowA
    exact ⟨v,(edges _ _).mpr r⟩)
  exact ⟨p,hp.total,hp.initial,fun i hi s t ps pt => (edges s t).mp (hp.edges i hi s t ps pt)⟩

def widthAfter (w z i : Num M) :=
  DiagramPairing.add w (M.funcInterp .mul (.cons z (.cons i .nil)))

private def widthAt (w z i : NT B F) : NT B F := sumAt w (.app (σ := sig) Func.mul (.cons z (.cons i .nil)))

/-- A path entry points to the actual prefix after i replacements. -/
def PrefixAt (W : Code M) (a n w z f p i : Num M) :=
  below i n ∨ i=n → ∃ q, EntryValue p i (pair (widthAfter w z i) q) ∧
    TupleBelow W.lt (widthAfter w z i) q a ∧ ∀ j, below j w → ∀ x, EntryValue q j x ↔ EntryValue f j x

private def prefixAt (field order : DiagramFormula.ST B F) (a n w z f p i : NT B F) : Formula sig B F :=
  let d := widthAt w z i
  .imp (.disj (DiagramColumns.belowAt i n) (.equal i n)) <| .existsE N <|
    .conj (GraphRow.entry (wk p) (wk i) (DiagramColumns.pairAt (wk d) (bv .here))) <|
    .conj (.conj (tupleAt (wk d) (bv .here)) <|
      .forallE N <| .imp (DiagramColumns.belowAt (bv .here) (wk (wk d))) <| .forallE N <|
        .imp (GraphRow.entry (bv (.there (.there .here))) (bv (.there .here)) (bv .here)) <|
          OrdinalChart.ltAt (wk (wk (wk field))) (wk (wk (wk order))) (bv .here) (wk (wk (wk a)))) <|
    .forallE N <| .imp (DiagramColumns.belowAt (bv .here) (wk (wk w))) <| .forallE N <|
      .iff (GraphRow.entry (bv (.there (.there .here))) (bv (.there .here)) (bv .here))
        (GraphRow.entry (wk (wk (wk f))) (bv (.there .here)) (bv .here))

private theorem pair_eval (x y : NT B F) (η : Env M B F) :
    (DiagramColumns.pairAt x y).eval η = pair (x.eval η) (y.eval η) := rfl

private theorem prefix_read (field order : DiagramFormula.ST B F) (a n w z f p i : NT B F) (η : Env M B F) :
    (prefixAt field order a n w z f p i).satisfies η ↔
      PrefixAt ⟨field.eval η,order.eval η⟩ (a.eval η) (n.eval η) (w.eval η) (z.eval η) (f.eval η) (p.eval η) (i.eval η) := by
  simp only [prefixAt,Formula.satisfies,tuple_read,DiagramColumns.below_read,GraphRow.entry_read,
    OrdinalChart.lt_read,pair_eval,wk,Term.eval_weakenBound]
  rfl

private abbrev PrefixParams : SortContext sig := [N,N,N,N,N,N,S,S]
private def prefixParams (W : Code M) (a n w z f p : Num M) : Env M [] PrefixParams :=
  ((((((((Env.empty (M := M)).pushFree (sort := S) W.order).pushFree (sort := S) W.field).pushFree
    (sort := N) p).pushFree (sort := N) f).pushFree (sort := N) z).pushFree (sort := N) w).pushFree
    (sort := N) n).pushFree (sort := N) a
private def prefixStage : OpenFormula sig (N::PrefixParams) :=
  prefixAt (fv (.there (.there (.there (.there (.there (.there (.there .here))))))))
    (fv (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))
    (fv (.there .here)) (fv (.there (.there .here))) (fv (.there (.there (.there .here))))
    (fv (.there (.there (.there (.there .here))))) (fv (.there (.there (.there (.there (.there .here))))))
    (fv (.there (.there (.there (.there (.there (.there .here))))))) (fv .here)

/-- Every intermediate word, including the last one, retains the initial
prefix and has width w + z*i and all labels strictly below the pivot a. -/
theorem prefixes (hM : Theory.Models M Z2) {W : Code M} {H : Real M} {k a b z g w f n p : Num M}
    (low : TupleBelow W.lt w f a) (total : Tuple (succ n) p) (start : EntryValue p (zero M) (pair w f))
    (steps : ∀ i, below i n → ∀ s t, EntryValue p i s → EntryValue p (succ i) t → Round W H k a b z g s t) :
    ∀ i, PrefixAt W a n w z f p i := by
  refine DiagramColumns.inductionOnFormula hM prefixStage (prefixParams W a n w z f p)
    (PrefixAt W a n w z f p) ?_ ?_ ?_
  · intro i
    exact prefix_read _ _ _ _ _ _ _ _ _ _
  · intro _
    have mz : ∀ t : Num M, M.funcInterp .mul (.cons t (.cons (zero M) .nil)) = zero M := hM _ .mulZero
    have az : ∀ t : Num M, DiagramPairing.add t (zero M) = t := hM _ .addZero
    simpa only [widthAfter,mz,az] using
      (show ∃ q, EntryValue p (zero M) (pair w q) ∧ TupleBelow W.lt w q a ∧
        ∀ j, below j w → ∀ x, EntryValue q j x ↔ EntryValue f j x from
        ⟨f,start,low,fun _ _ _ => Iff.rfl⟩)
  · intro i ih hi
    have index : below i n := hi.elim (fun sm => DiagramPairing.below_trans hM (ltSucc hM i) sm)
      (fun eq => eq ▸ ltSucc hM i)
    have nextIndex := (DiagramColumns.below_succ hM (succ i) n).mpr hi
    obtain ⟨v,pv,_,kept⟩ := ih (.inl index)
    obtain ⟨t,pt,_⟩ := total (succ i) nextIndex
    obtain ⟨u,s,q,image,eq,rfl,_,_,bd,front,_⟩ := steps i index _ _ pv pt
    obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM eq
    have ms : ∀ z i : Num M, M.funcInterp .mul (.cons z (.cons (succ i) .nil)) =
        DiagramPairing.add (M.funcInterp .mul (.cons z (.cons i .nil))) z := hM _ .mulSucc
    have count : widthAfter w z (succ i) = DiagramPairing.add (widthAfter w z i) z := by
      simp only [widthAfter,ms,DiagramPairing.add_assoc hM]
    rw [count]
    exact ⟨q,pt,bd,fun j hj x => (front j ((DiagramPairing.split_add hM j w _).mpr (.inl hj)) x).trans (kept j hj x)⟩

end Z2BM4.BlockIteration
