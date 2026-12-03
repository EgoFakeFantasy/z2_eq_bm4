import Z2BM4.Converse.TupleDiagram
import Z2BM4.Converse.CommonChart

/-! Comparing coordinate types of tuples, independently of their carriers.
Minimality of a diagram is used only at coordinates within its width. -/
namespace Z2BM4.TupleOrder
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S)
open DiagramColumns (Num Real below member)
open OrdinalTypes (OrdType typeOf)
open OrdinalChart (Code IsWellOrder)
open TupleDiagram (Complete Valid Fact)
open PositiveDiagram (Predicates)
open CodedLeastTuple (Label)
universe u
variable {M : Structure.{0,0,0,u} sig} (hM : Theory.Models M Z2)

def Point (t : Real M) (i : Num M) := ∃ A a, Label t i A a

def labelType {t : Real M} {i a : Num M} {A : Code M} (p : Label t i A a) : OrdType hM :=
  typeOf hM ⟨A,p.wellOrder,a,p.inField⟩

/-- Only values within the indicated widths are compared. -/
noncomputable def value (δ : OrdType hM) (t : Real M) (i : Num M) : OrdType hM := by
  classical
  exact if ok : Point t i then labelType hM ok.choose_spec.choose_spec else δ

theorem value_label (δ : OrdType hM) {t : Real M} {i a : Num M} {A : Code M} (p : Label t i A a) :
    value hM δ t i = labelType hM p := by
  have ok : Point t i := ⟨A,a,p⟩
  rw [value,dif_pos ok]
  obtain ⟨e,f⟩ := p.determined hM ok.choose_spec.choose_spec
  unfold labelType
  congr 1
  exact OrdinalTypes.Label.mk.injEq .. |>.mpr ⟨e.symm,f.symm⟩

abbrev Least (P : Predicates h F) (η : Env M [] F) (w c : Num M) (t : Real M) :=
  LeastRealization.Minimal (CodedLeastTuple.tests .here (DiagramKey.allowed P)) (DiagramKey.inputs η w c) w w t

include hM in
theorem complete {P : Predicates h F} {η : Env M [] F} {w c : Num M} {t : Real M}
    (v : Valid P η w c t) : Complete t w := ((TupleDiagram.valid_read hM P η w c t).mp v).1

private def relation (c : CodedLeastTuple.Comparison) (α β : OrdType hM) :=
  match c with | .equal => α=β | .strict => OrdinalTypes.lt hM α β

private theorem compare_at (δ : OrdType hM) (c : CodedLeastTuple.Comparison) (e : Env M [] F)
    {t v : Real M} {i : Num M} (pt : Point t i) (pv : Point v i) :
    LeastRealization.AtPair c.test e t v i ↔ relation hM c (value hM δ t i) (value hM δ v i) := by
  rw [CodedLeastTuple.comparison_read]
  constructor
  · rintro ⟨A,a,B,b,ha,hb,cmp⟩
    rw [value_label hM δ ha,value_label hM δ hb]
    cases c with
    | equal => exact (OrdinalTypes.type_eq hM).mpr cmp
    | strict => exact cmp
  · obtain ⟨A,a,ha⟩ := pt
    obtain ⟨B,b,hb⟩ := pv
    rw [value_label hM δ ha,value_label hM δ hb]
    intro cmp; refine ⟨A,a,B,b,ha,hb,?_⟩
    cases c with
    | equal => exact (OrdinalTypes.type_eq hM).mp cmp
    | strict => exact cmp

theorem least_no (δ : OrdType hM) {P : Predicates h F} {η : Env M [] F} {w c : Num M} {t v : Real M}
    (least : Least P η w c t) (valid : Valid P η w c v) {i : Num M} (iw : below i w)
    (prior : ∀ j, below j i → value hM δ v j = value hM δ t j) :
    ¬ OrdinalTypes.lt hM (value hM δ v i) (value hM δ t i) := by
  have vwf := complete hM valid
  have twf := complete hM least.1
  let e := DiagramKey.inputs η w c
  intro less
  apply least.2 v valid i iw iw _ ((compare_at hM δ .strict e (vwf i iw) (twf i iw)).mpr less)
  intro j ji
  have jw := DiagramPairing.below_trans hM ji iw
  exact (compare_at hM δ .equal e (vwf j jw) (twf j jw)).mpr (prior j ji)

theorem transferFact (δ : OrdType hM) (P : Predicates h F) (η : Env M [] F) (inv : CommonChart.Invariant P η)
    {u v : Real M} {i j k l : Num M} (ui : Point u i) (uj : Point u j) (vk : Point v k) (vl : Point v l)
    (eqi : value hM δ u i = value hM δ v k) (eqj : value hM δ u j = value hM δ v l)
    (s : TupleDiagram.Symbol h) : Fact P η u s i j → Fact P η v s k l := by
  obtain ⟨A,a,pa⟩ := ui
  obtain ⟨A',b,pb⟩ := uj
  obtain rfl := CommonChart.labelCharts hM pa pb
  obtain ⟨B,c,pc⟩ := vk
  obtain ⟨B',d,pd⟩ := vl
  obtain rfl := CommonChart.labelCharts hM pc pd
  rw [value_label hM δ pa,value_label hM δ pc] at eqi
  rw [value_label hM δ pb,value_label hM δ pd] at eqj
  rw [TupleDiagram.fact_read hM P η pa pb s,TupleDiagram.fact_read hM P η pc pd s]
  have ab := (OrdinalTypes.type_eq hM).mp eqi
  have cd := (OrdinalTypes.type_eq hM).mp eqj
  cases s with
  | order =>
    intro edge
    apply (OrdinalTypes.points_compare hM B pc.wellOrder pc.inField pd.inField).mpr
    change OrdinalTypes.lt hM (labelType hM pc) (labelType hM pd)
    rw [← eqi, ← eqj]
    exact (OrdinalTypes.points_compare hM A pa.wellOrder pa.inField pb.inField).mp edge
  | row k => exact inv.row k A B pa.wellOrder pc.wellOrder _ _ _ _ pa.inField pc.inField pb.inField pd.inField ab cd
  | top k => exact inv.top k A B pa.wellOrder pc.wellOrder _ _ pa.inField pc.inField ab

/-- An internally represented equality-of-types test permits induction through
every coordinate of a possibly nonstandard prefix. -/
theorem agreePrefix (δ : OrdType hM) {u v : Real M} {w : Num M} (uw : Complete u w) (vw : Complete v w)
    (step : ∀ i, below i w → (∀ j, below j i → value hM δ u j = value hM δ v j) →
      value hM δ u i = value hM δ v i) : ∀ i, below i w → value hM δ u i = value hM δ v i := by
  let φ : OpenFormula sig [N,S,S] := LeastRealization.applyPair (CodedLeastTuple.Comparison.equal.test (F := []))
    (fun v => nomatch v) (.fvar (.there (.there .here))) (.fvar (.there .here)) (.fvar .here)
  let η := ((Env.empty (M := M)).pushFree (sort := S) u).pushFree (sort := S) v
  obtain ⟨E,e⟩ := DiagramColumns.comprehension_read φ (hM _ (.comprehension _)) η
  have read i (iw : below i w) : member i E ↔ value hM δ u i = value hM δ v i := by
    apply (e i).trans
    exact (LeastRealization.applyPair_read ..).trans (compare_at hM δ .equal _ (uw i iw) (vw i iw))
  suffices ∀ i, below i w → member i E from fun i iw => (read i iw).mp (this i iw)
  apply LeastDiagram.prefixInduction hM
  intro i iw ih
  exact (read i iw).mpr (step i iw (fun j ji => (read j (DiagramPairing.below_trans hM ji iw)).mp (ih j ji)))

end Z2BM4.TupleOrder
