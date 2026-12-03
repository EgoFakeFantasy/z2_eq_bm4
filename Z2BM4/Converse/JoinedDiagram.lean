import Z2BM4.Converse.TupleAppend
import Z2BM4.Converse.TupleOrder

/-! A binary join of positive diagrams. Witness diagrams are put first, so
minimization preserves their types even if the second diagram is an arbitrary
extension. If both blocks are least, their entire concatenation stays fixed. -/
namespace Z2BM4.JoinedDiagram
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramColumns (Num Real below)
open TupleDiagram (Complete Preserves Valid Fact)
open TupleOrder (value labelType Point Least)
open OrdinalChart (Code IsWellOrder)
open OrdinalTypes (OrdType)
open CodedLeastTuple (Label)
open PositiveDiagram (Predicates)
open TupleAppend (add)
universe u
variable {M : Structure.{0,0,0,u} sig} (hM : Theory.Models M Z2) (δ : OrdType hM)

include hM δ in
theorem carrier (t : Real M) : ∃ A : Code M, IsWellOrder A ∧
    ∀ i B a, Label t i B a → B = A := by
  by_cases ok : ∃ i, Point t i
  · obtain ⟨i,A,a,p⟩ := ok
    exact ⟨A,p.wellOrder,fun _ _ _ q => CommonChart.labelCharts hM q p⟩
  · induction δ using Quotient.inductionOn with
    | _ l => exact ⟨l.code,l.wellOrder,fun i B a p => (ok ⟨i,B,a,p⟩).elim⟩

/-- All coordinates of the small tuple occur at the given positions in the big one. -/
def Slice (u big : Real M) (w : Num M) (atIndex : Num M → Num M) :=
  ∀ i, below i w → Point big (atIndex i) ∧ value hM δ u i = value hM δ big (atIndex i)

private theorem appendSlice {u v big : Real M} {B : Code M} (wb : IsWellOrder B)
    (r : CommonChart.Recharted u B v) (placed : TupleAppend.AtChart B big)
    {w : Num M} (uc : Complete u w) (room : ∀ i A a, Label u i A a → CommonChart.Covers A B)
    (idx : Num M → Num M) (addr : ∀ i, below i w → ∀ a, TupleAppend.address big (idx i) a ↔ TupleAppend.address v i a) :
    Slice hM δ u big w idx := by
  intro i hi
  obtain ⟨A,a,pa⟩ := uc i hi
  obtain ⟨b,pb,ab⟩ := r.liftLabel hM wb (room i A a pa) pa
  have hb := (TupleAppend.AtChart.label_iff placed (TupleAppend.atChartOfRechart r) (addr i hi) b).mpr pb
  exact ⟨⟨B,b,hb⟩,(TupleOrder.value_label hM δ pa).trans
    (((OrdinalTypes.type_eq hM).mpr ab).trans (TupleOrder.value_label hM δ hb).symm)⟩

theorem append (u v : Real M) (w z : Num M) (uc : Complete u w) (vc : Complete v z) :
    ∃ big, Complete big (add w z) ∧ Slice hM δ u big w id ∧ Slice hM δ v big z (add w) := by
  obtain ⟨A,wa,au⟩ := carrier hM δ u
  obtain ⟨B,wb,bv⟩ := carrier hM δ v
  obtain ⟨C,wc,ac,bc⟩ := CommonChart.commonTwo hM A B wa wb
  obtain ⟨u',ru⟩ := CommonChart.rechart hM u C
  obtain ⟨v',rv⟩ := CommonChart.rechart hM v C
  obtain ⟨big,placement,left,right⟩ := TupleAppend.append hM C u' v' w z
  have l := appendSlice hM δ wc ru placement uc (fun i A a pa => (au i A a pa).symm ▸ ac) id left
  have r := appendSlice hM δ wc rv placement vc (fun i B b pb => (bv i B b pb).symm ▸ bc) (add w) right
  refine ⟨big,fun i hi => ?_,l,r⟩
  rcases (TupleAppend.split hM i w z).mp hi with iw | ⟨j,jz,rfl⟩
  · exact (l i iw).1
  · exact (r j jz).1

theorem project (t : Real M) (w z : Num M) (tc : Complete t (add w z)) :
    ∃ v, Complete v z ∧ Slice hM δ v t z (add w) := by
  obtain ⟨v,pr⟩ := TupleAppend.project hM t w
  have part (i) (iz : below i z) : Point v i ∧ Point t (add w i) ∧
      value hM δ v i = value hM δ t (add w i) := by
    obtain ⟨A,a,pa⟩ := tc _ ((DiagramPairing.below_add_left_iff hM w i z).mpr iz)
    have pb := (pr.label_iff i A a).mpr pa
    exact ⟨⟨A,a,pb⟩,⟨A,a,pa⟩,(TupleOrder.value_label hM δ pb).trans (TupleOrder.value_label hM δ pa).symm⟩
  exact ⟨v,fun i hi => (part i hi).1,fun i hi => (part i hi).2⟩

theorem restrictHom (P : Predicates h F) (η : Env M [] F) (inv : CommonChart.Invariant P η)
    {u u' v v' : Real M} {w z : Num M} {pos : Num M → Num M} (uc : Complete u w) (vc : Complete v w)
    (left : Slice hM δ u u' w pos) (right : Slice hM δ v v' w pos)
    (fits : ∀ i, below i w → below (pos i) z) (hom : Preserves P η z u' v') : Preserves P η w u v := by
  intro s i j iw jw yes
  obtain ⟨u'i,ei⟩ := left i iw
  obtain ⟨u'j,ej⟩ := left j jw
  obtain ⟨v'i,fi⟩ := right i iw
  obtain ⟨v'j,fj⟩ := right j jw
  have old := TupleOrder.transferFact hM δ P η inv (uc i iw) (uc j jw) u'i u'j ei ej s yes
  exact TupleOrder.transferFact hM δ P η inv v'i v'j (vc i iw) (vc j jw) fi.symm fj.symm s
    (hom s _ _ (fits i iw) (fits j jw) old)

private structure Minimum (P : Predicates h F) (η : Env M [] F) (w z : Num M) (u v : Real M)
    (big best : Real M) (c : Num M) : Prop where
  original : Valid P η (add w z) c big
  minimal : Least P η (add w z) c best
  first : Slice hM δ u big w id
  second : Slice hM δ v big z (add w)
  hom : Preserves P η (add w z) big best

private theorem minimize (P : Predicates h F) (η : Env M [] F)
    {w z : Num M} {u v : Real M} (uc : Complete u w) (vc : Complete v z) :
    ∃ big best c, Minimum hM δ P η w z u v big best c := by
  obtain ⟨big,wf,l,r⟩ := append hM δ u v w z uc vc
  obtain ⟨c,test⟩ := TupleDiagram.fullKey hM P η _ big wf
  have ok := (test big).mpr ⟨wf,fun _ _ _ _ _ => id⟩
  obtain ⟨best,least⟩ := CodedLeastTuple.existsLeast hM .here (DiagramKey.allowed P)
    (DiagramKey.inputs η (add w z) c) ⟨big,ok⟩
  exact ⟨big,best,c,ok,least,l,r,((test best).mp least.1).2⟩

private theorem disallow {α β : OrdType hM} (ab : ¬OrdinalTypes.lt hM α β)
    (ba : ¬OrdinalTypes.lt hM β α) : α=β :=
  (OrdinalTypes.trichotomy hM α β).resolve_left ab |>.resolve_right ba

private theorem firstFixed {P : Predicates h F} {η : Env M [] F} (inv : CommonChart.Invariant P η)
    {w z c cu : Num M} {u v big best : Real M} (q : Minimum hM δ P η w z u v big best c)
    (least : Least P η w cu u) : ∀ i, below i w → value hM δ big i = value hM δ best i := by
  have fits i (hw : below i w) := (TupleAppend.split hM i w z).mpr (.inl hw)
  have uc := TupleOrder.complete hM least.1
  have bc := TupleOrder.complete hM q.minimal.1
  have small : Complete best w := fun i hi => bc i (fits i hi)
  have copy := restrictHom hM δ P η inv uc small q.first (fun i hi => ⟨small i hi,rfl⟩) fits q.hom
  have valid := TupleDiagram.preserves_valid hM least.1 small copy
  apply TupleOrder.agreePrefix hM δ (fun i hi => (q.first i hi).1) small
  intro i hi prior
  apply disallow hM (TupleOrder.least_no hM δ q.minimal q.original (fits i hi) prior)
  have replace : value hM δ u i = value hM δ big i := (q.first i hi).2
  rw [← replace]
  exact TupleOrder.least_no hM δ least valid hi fun j ji => (prior j ji).symm.trans
    (q.first j (DiagramPairing.below_trans hM ji hi)).2.symm

/-- Adjoining an arbitrary tuple to a least parameter block preserves all
parameter types in the least joined realization. The positive facts of the
whole original concatenation, including those linking the two blocks, survive. -/
theorem extend (P : Predicates h F) (η : Env M [] F) (inv : CommonChart.Invariant P η)
    {w z cu : Num M} {u v : Real M} (least : Least P η w cu u) (vc : Complete v z) :
    ∃ big best c, Least P η (add w z) c best ∧ Slice hM δ u big w id ∧
      Slice hM δ v big z (add w) ∧ Preserves P η (add w z) big best ∧
      ∀ i, below i w → value hM δ big i = value hM δ best i := by
  obtain ⟨big,best,c,q⟩ := minimize hM δ P η (TupleOrder.complete hM least.1) vc
  exact ⟨big,best,c,q.minimal,q.first,q.second,q.hom,firstFixed hM δ inv q least⟩

/-- Two least defining tuples can be combined into one least defining tuple
on the entire sum of their internal widths. -/
theorem merge (P : Predicates h F) (η : Env M [] F) (inv : CommonChart.Invariant P η)
    {w z cu cv : Num M} {u v : Real M} (lu : Least P η w cu u) (lv : Least P η z cv v) :
    ∃ best c, Least P η (add w z) c best ∧
      (∀ i, below i w → value hM δ u i = value hM δ best i) ∧
      ∀ j, below j z → value hM δ v j = value hM δ best (add w j) := by
  obtain ⟨big,best,c,q⟩ := minimize hM δ P η (TupleOrder.complete hM lu.1) (TupleOrder.complete hM lv.1)
  have fixed := firstFixed hM δ inv q lu
  have wc := TupleOrder.complete hM q.minimal.1
  obtain ⟨tail,tc,sh⟩ := project hM δ best w z wc
  have fits i (hz : below i z) := (DiagramPairing.below_add_left_iff hM w i z).mpr hz
  have vc := TupleOrder.complete hM lv.1
  have lift := restrictHom hM δ P η inv vc tc q.second sh fits q.hom
  have valid := TupleDiagram.preserves_valid hM lv.1 tc lift
  have same : ∀ i, below i z → value hM δ v i = value hM δ tail i := by
    apply TupleOrder.agreePrefix hM δ vc tc
    intro i iz earlier
    apply disallow hM _ (TupleOrder.least_no hM δ lv valid iz (fun j ji => (earlier j ji).symm))
    rw [(q.second i iz).2,(sh i iz).2]
    apply TupleOrder.least_no hM δ q.minimal q.original (fits i iz)
    intro k hk
    rcases (TupleAppend.split hM k w i).mp hk with kw | ⟨j,ji,rfl⟩
    · exact fixed k kw
    · have jz := DiagramPairing.below_trans hM ji iz
      exact (q.second j jz).2.symm.trans ((earlier j ji).trans (sh j jz).2)
  exact ⟨best,c,q.minimal,fun i hi => (q.first i hi).2.trans (fixed i hi),
    fun i hi => (same i hi).trans (sh i hi).2⟩

end Z2BM4.JoinedDiagram
