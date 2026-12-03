import Z2BM4.Converse.JoinedDiagram
import Z2BM4.Converse.ParameterPrefix

/-! Closure of the least-diagram hull with internally finite parameters.
An additional binary symbol records equality of repeated coordinates in the
positive diagram. It contributes no new row to the matrix interpretation. -/
namespace Z2BM4.HullClosure
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S)
open DiagramColumns (Num Real below column member)
open OrdinalTypes (OrdType)
open OrdinalChart (Code InitialIso)
open CodedLeastTuple (Label)
open TupleDiagram (Complete Fact Preserves)
open TupleOrder (Least value labelType)
open PositiveDiagram (Predicates)
open TupleAppend (add)
universe u
variable {M : Structure.{0,0,0,u} sig} (hM : Theory.Models M Z2)

def withEquality (Q : Predicates h F) : Predicates (h+1) F where
  row := Fin.cases (.equal (.bvar (.there .here)) (.bvar .here)) Q.row
  top := Fin.cases .truth Q.top

include hM in
theorem invariant (Q : Predicates h F) (η : Env M [] F) (inv : CommonChart.Invariant Q η) :
    CommonChart.Invariant (withEquality Q) η where
  row := by
    intro k A B wa wb a b c d fa fb fc fd ab cd
    cases k using Fin.cases with
    | zero =>
      change a = c → b = d
      rintro rfl
      exact OrdinalChart.point_unique hM wb fb fd ab cd
    | succ k => exact inv.row k A B wa wb _ _ _ _ fa fb fc fd ab cd
  top := by
    intro k A B wa wb a b fa fb ab
    cases k using Fin.cases with
    | zero => exact id
    | succ k => exact inv.top k A B wa wb a b fa fb ab

def Named (Q : Predicates h F) (η : Env M [] F) (α : OrdType hM) : Prop :=
  ∃ n, DiagramHull.denotes hM (withEquality Q) η n α

private theorem equalityFact (δ : OrdType hM) (Q : Predicates h F) (η : Env M [] F)
    {v : Real M} {i j : Num M} (ui : TupleOrder.Point v i) (uj : TupleOrder.Point v j) :
    Fact (withEquality Q) η v (.row 0) i j ↔ value hM δ v i = value hM δ v j := by
  obtain ⟨A,a,pa⟩ := ui
  obtain ⟨B,b,pb⟩ := uj
  obtain rfl := CommonChart.labelCharts hM pa pb
  rw [TupleDiagram.fact_read hM _ η pa pb,TupleOrder.value_label hM δ pa,TupleOrder.value_label hM δ pb]
  change a = b ↔ OrdinalTypes.typeOf hM _ = OrdinalTypes.typeOf hM _
  rw [OrdinalTypes.type_eq]
  exact ⟨fun eq => eq ▸ InitialIso.refl hM A a,
    fun iso => OrdinalChart.point_unique hM pa.wellOrder pa.inField pb.inField (InitialIso.refl hM A a) iso⟩

private theorem forget {Q : Predicates h F} {η : Env M [] F} {u v : Real M} {w : Num M}
    (hom : Preserves (withEquality Q) η w u v) : Preserves Q η w u v := by
  intro s
  cases s with
  | order => exact hom .order
  | row k => exact hom (.row k.succ)
  | top k => exact hom (.top k.succ)

include hM in
private theorem pinGraph (u I : Real M) : ∃ G : Real M, ∀ i a, column G i a ↔ member i I ∧ TupleDiagram.Addr u i a := by
  let φ : OpenFormula sig [N,N,S,S] := .conj
    (.rel () (.cons (.fvar .here) (.cons (.fvar (.there (.there .here))) .nil)))
    (CodedLeastTuple.address (.fvar (.there (.there (.there .here)))) (.fvar .here) (.fvar (.there .here)))
  exact FirstGap.graphOfFormula hM φ (((Env.empty (M := M)).pushFree (sort := S) u).pushFree (sort := S) I)

theorem merge (δ : OrdType hM) {P : Predicates h F} {η : Env M [] F} (inv : CommonChart.Invariant P η) :
    ParameterPrefix.Merge hM δ P η := by
  intro w c u z d v lu lv
  obtain ⟨t,key,least,first,second⟩ := JoinedDiagram.merge hM δ P η inv lu lv
  exact ⟨add w z,key,t,least,fun i hi => ⟨i,(TupleAppend.split hM i w z).mpr (.inl hi),first i hi⟩,
    fun j hj => ⟨add w j,(DiagramPairing.below_add_left_iff hM w j z).mpr hj,second j hj⟩⟩

/-- For every complete source tuple and every internal mask of named
parameters, there is one internal tuple of named types reproducing all
positive facts and agreeing with the source at every marked coordinate. -/
theorem copy (δ : OrdType hM) (Q : Predicates h F) (η : Env M [] F) (inv : CommonChart.Invariant Q η)
    (u I : Real M) (n : Num M) (uc : Complete u n)
    (pins : ∀ i, below i n → member i I → Named hM Q η (value hM δ u i)) :
    ∃ v, Complete v n ∧ Preserves Q η n u v ∧
      (∀ i, below i n → Named hM Q η (value hM δ v i)) ∧
      ∀ i, below i n → member i I → value hM δ v i = value hM δ u i := by
  let P := withEquality Q
  have pinv := invariant hM Q η inv
  obtain ⟨A,wa,home⟩ := JoinedDiagram.carrier hM δ u
  obtain ⟨G,g⟩ := pinGraph hM u I
  have point {i p} (hi : below i n) (gp : column G i p) : Label u i A p := by
    obtain ⟨B,b,l⟩ := uc i hi
    obtain rfl := home i B b l
    obtain rfl := l.unique p ((g i p).mp gp).2
    exact l
  have named i (hi : below i n) p (gp : column G i p) :
      ∃ name, LeastNames.Denotes (DiagramKey.allowed P) η name A p := by
    have l := point hi gp
    obtain ⟨name,hn⟩ := pins i hi ((g i p).mp gp).1
    rw [TupleOrder.value_label hM δ l] at hn
    exact ⟨name,(DiagramHull.onChart hM P η name ⟨A,wa,p,l.inField⟩).mp hn⟩
  obtain ⟨w,c,t,lu,includes⟩ := ParameterPrefix.collect hM δ P η (merge hM δ pinv) A G n
    (fun i hi _ _ p q => (point hi q).unique _ ((g i _).mp p).2) named
  obtain ⟨big,best,key,minimal,left,right,hom,fixed⟩ := JoinedDiagram.extend hM δ P η pinv lu uc
  have wc := TupleOrder.complete hM minimal.1
  obtain ⟨v,vc,sh⟩ := JoinedDiagram.project hM δ best w n wc
  have fits i (hi : below i n) := (DiagramPairing.below_add_left_iff hM w i n).mpr hi
  refine ⟨v,vc,forget (JoinedDiagram.restrictHom hM δ P η pinv uc vc right sh fits hom),?_,?_⟩
  · intro i hi
    obtain ⟨B,b,l⟩ := wc (add w i) (fits i hi)
    have val := ((sh i hi).2).trans (TupleOrder.value_label hM δ l)
    rw [val]
    let name := DiagramColumns.pair key (DiagramColumns.pair (add w n) (add w i))
    exact ⟨name,(DiagramHull.onChart hM P η name ⟨B,l.wellOrder,b,l.inField⟩).mpr
      (LeastNames.nameOfLeast hM _ η (fits i hi) minimal l)⟩
  · intro i hi pin
    obtain ⟨B,p,lp⟩ := uc i hi
    obtain rfl := home i B p lp
    obtain ⟨j,jw,_,D,d,ld,dp⟩ := includes i hi p ((g i p).mpr ⟨pin,lp.addressBits⟩)
    have same : value hM δ t j = value hM δ u i := by
      rw [TupleOrder.value_label hM δ ld,TupleOrder.value_label hM δ lp]
      exact (OrdinalTypes.type_eq hM).mpr dp
    have leftFits := (TupleAppend.split hM j w n).mpr (.inl jw)
    have bigEq := ((left j jw).2.symm.trans same).trans (right i hi).2
    have recorded := (equalityFact hM δ Q η (left j jw).1 (right i hi).1).mpr bigEq
    have copied := hom (.row 0) j (add w i) leftFits (fits i hi) recorded
    have equal := (equalityFact hM δ Q η (wc j leftFits) (wc _ (fits i hi))).mp copied
    exact (sh i hi).2.trans (equal.symm.trans ((fixed j jw).symm.trans (((left j jw).2).symm.trans same)))

end Z2BM4.HullClosure
