import Z2BM4.Converse.OrdinalTypes
import Z2BM4.Converse.ParameterBlocks
import Z2BM4.Converse.PositiveDiagram

/-! A common internal well-order for the charts of an internally finite
family of tuples, and transfer of their coordinates into that order. -/
namespace Z2BM4.CommonChart
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real below member column pair)
open OrdinalChart (Code IsWellOrder InitialIso)
open OrdinalTypes (OrdType typeOf)
universe u
variable {M : Structure.{0,0,0,u} sig}

def Covers (A B : Code M) : Prop :=
  ∀ a, member a A.field → ∃ b, member b B.field ∧ InitialIso A a B b

theorem Covers.refl (hM : Theory.Models M Z2) (A : Code M) : Covers A A :=
  fun a ha => ⟨a,ha,InitialIso.refl hM _ _⟩

theorem Covers.trans (hM : Theory.Models M Z2) {A B C : Code M}
    (h : Covers A B) (k : Covers B C) : Covers A C := by
  intro a ha
  obtain ⟨b,hb,ab⟩ := h a ha
  obtain ⟨c,hc,bc⟩ := k b hb
  exact ⟨c,hc,ab.trans hM bc⟩

theorem compare (hM : Theory.Models M Z2) (A B : Code M) (wa : IsWellOrder A) (wb : IsWellOrder B) :
    Covers A B ∨ Covers B A := by
  obtain ⟨α,c,e⟩ := OrdinalTypes.wholeOrder hM A wa
  obtain ⟨β,d,f⟩ := OrdinalTypes.wholeOrder hM B wb
  have sub {P Q : Code M} {p q : OrdType hM} (wp : IsWellOrder P) (wq : IsWellOrder Q)
      (src : FirstGap.Positions P (OrdinalTypes.lt hM) p) (tgt : FirstGap.Positions Q (OrdinalTypes.lt hM) q)
      (sp : ∀ i (hi : member i P.field), src.initial i = typeOf hM ⟨P,wp,i,hi⟩)
      (tq : ∀ i (hi : member i Q.field), tgt.initial i = typeOf hM ⟨Q,wq,i,hi⟩)
      (incl : ∀ t, OrdinalTypes.lt hM t p → OrdinalTypes.lt hM t q) : Covers P Q := by
    intro a ha
    obtain ⟨b,hb,eq⟩ := tgt.covers _ (incl _ (src.below a ha))
    exact ⟨b,hb,(OrdinalTypes.type_eq hM).mp ((sp a ha).symm.trans (eq.symm.trans (tq b hb)))⟩
  rcases OrdinalTypes.trichotomy hM α β with lt | eq | gt
  · exact .inl (sub wa wb c d e f (fun _ t => OrdinalTypes.trans hM t lt))
  · exact .inl (sub wa wb c d e f (fun _ t => eq ▸ t))
  · exact .inr (sub wb wa d c f e (fun _ t => OrdinalTypes.trans hM t gt))

private abbrev z := DiagramColumns.zero
private abbrev s {M : Structure.{0,0,0,u} sig} := @DiagramColumns.succ M
private abbrev bv {B F : SortContext sig} {k} (v : Variable B k) : Term sig B F k := .bvar v
private abbrev fv {B F : SortContext sig} {k} (v : Variable F k) : Term sig B F k := .fvar v
private abbrev memAt (x : NT B F) (v : DiagramFormula.ST B F) : Formula sig B F := .rel () (.cons x (.cons v .nil))
private abbrev zero {B F : SortContext sig} : NT B F := .app Func.zero .nil
private abbrev one {B F : SortContext sig} : NT B F := .app Func.succ (.cons zero .nil)
private abbrev liftN {B F : SortContext sig} {k} (t : Term sig B F k) := t.weakenBound N
private abbrev liftS {B F : SortContext sig} {k} (t : Term sig B F k) := t.weakenBound S

/-- The chart stored in columns zero and one of the tuple at index i. -/
def RowChart (rows : Real M) (i : Num M) (A : Code M) : Prop :=
  (∀ x, member x A.field ↔ column rows i (pair (z M) x)) ∧
    ∀ x, member x A.order ↔ column rows i (pair (s (z M)) x)

theorem rowChart_of_label {rows t : Real M} {i j a : Num M} {A : Code M}
    (row : ParameterWitnesses.Row rows i t) (ha : CodedLeastTuple.Label t j A a) : RowChart rows i A :=
  ⟨fun x => (ha.fieldBits x).trans (row _),fun x => (ha.orderBits x).trans (row _)⟩

theorem RowChart.unique (hM : Theory.Models M Z2) {rows : Real M} {i : Num M} {A B : Code M}
    (u : RowChart rows i A) (v : RowChart rows i B) : A = B := by
  have ext : ∀ f g : Real M, (∀ x, member x f ↔ member x g) → f = g := hM _ .extensionality
  have ef := ext _ _ (fun x => (u.1 x).trans (v.1 x).symm)
  have eo := ext _ _ (fun x => (u.2 x).trans (v.2 x).symm)
  cases A; cases B; congr

private def coversAt (af ao bf bo : DiagramFormula.ST B F) : Formula sig B F :=
  .forallE N <| .imp (memAt (bv .here) (liftN af)) <| .existsE N <|
    .conj (memAt (bv .here) (liftN (liftN bf))) <|
    OrdinalChart.initialIsoAt (liftN (liftN af)) (liftN (liftN ao)) (bv (.there .here))
      (liftN (liftN bf)) (liftN (liftN bo)) (bv .here)

private theorem covers_read (af ao bf bo : DiagramFormula.ST B F) (η : Env M B F) :
    (coversAt af ao bf bo).satisfies η ↔ Covers ⟨af.eval η,ao.eval η⟩ ⟨bf.eval η,bo.eval η⟩ := by
  simp only [coversAt,Formula.satisfies, memAt, Arguments.eval, liftN, OrdinalChart.initialIso_read,
    Term.eval_weakenBound]
  rfl

private def rowChartAt (rows : DiagramFormula.ST B F) (i : NT B F) (af ao : DiagramFormula.ST B F) : Formula sig B F :=
  let col := fun (n : NT (N::B) F) => DiagramColumns.columnAt (liftN rows) (liftN i) (DiagramColumns.pairAt n (bv .here))
  .conj (.forallE N (.iff (memAt (bv .here) (liftN af)) (col zero)))
        (.forallE N (.iff (memAt (bv .here) (liftN ao)) (col one)))

private theorem rowChart_read (rows : DiagramFormula.ST B F) (i : NT B F) (af ao : DiagramFormula.ST B F) (η : Env M B F) :
    (rowChartAt rows i af ao).satisfies η ↔ RowChart (rows.eval η) (i.eval η) ⟨af.eval η,ao.eval η⟩ := by
  simp only [rowChartAt,Formula.satisfies,memAt,Arguments.eval,liftN,DiagramColumns.column_read,Term.eval_weakenBound]
  rfl

private def stage : OpenFormula sig [N,S,S,S] :=
  let bf : DiagramFormula.ST [S,S] [N,S,S,S] := bv (.there .here)
  let bo : DiagramFormula.ST [S,S] [N,S,S,S] := bv .here
  .existsE S <| .existsE S <| .conj (OrdinalChart.wellOrderAt bf bo) <|
    .conj (coversAt (fv (.there (.there .here))) (fv (.there (.there (.there .here)))) bf bo) <|
    .forallE N <| .imp (DiagramColumns.belowAt (bv .here) (fv .here)) <| .forallE S <| .forallE S <|
      let af := bv (.there .here)
      let ao := bv .here
      .imp (rowChartAt (fv (.there .here)) (bv (.there (.there .here))) af ao)
        (.imp (OrdinalChart.wellOrderAt af ao) (coversAt af ao (liftS (liftS (liftN bf))) (liftS (liftS (liftN bo)))))

private def args (base : Code M) (rows : Real M) := (((Env.empty (M := M)).pushFree
   (sort := S) base.order).pushFree (sort := S) base.field).pushFree (sort := S) rows

private def Bounded (A : Code M) (rows : Real M) (w : Num M) :=
  ∃ B : Code M, IsWellOrder B ∧ Covers A B ∧
    ∀ i, below i w → ∀ T : Code M, RowChart rows i T → IsWellOrder T → Covers T B

private theorem stage_read (A : Code M) (rows : Real M) (w : Num M) :
    stage.satisfies ((args A rows).pushFree w) ↔ Bounded A rows w := by
  simp only [stage,Formula.satisfies,OrdinalChart.wellOrder_read,covers_read,DiagramColumns.below_read,
    rowChart_read,liftS,liftN,Term.eval_weakenBound]
  constructor
  · rintro ⟨f,o,wo,base,each⟩
    exact ⟨⟨f,o⟩,wo,base,fun i hi ⟨af,ao⟩ => each i hi af ao⟩
  · rintro ⟨⟨f,o⟩,wo,base,each⟩
    exact ⟨f,o,wo,base,fun i hi af ao => each i hi ⟨af,ao⟩⟩

/-- A single well-order contains exact initial-segment types of every field
point of the base chart and of every well-ordered chart stored below w.
The induction on w takes place in the number domain of the model. -/
theorem common (hM : Theory.Models M Z2) (A : Code M) (wo : IsWellOrder A) (rows : Real M) (w : Num M) :
    ∃ B : Code M, IsWellOrder B ∧ Covers A B ∧
      ∀ i, below i w → ∀ T : Code M, RowChart rows i T → IsWellOrder T → Covers T B := by
  apply DiagramColumns.inductionOnFormula hM stage (args A rows) (Bounded A rows) (stage_read A rows) _ _ w
  · exact ⟨A,wo,Covers.refl hM A,fun i hi => (DiagramColumns.below_zero hM i hi).elim⟩
  · rintro k ⟨B,wb,ab,old⟩
    by_cases ex : ∃ T, RowChart rows k T ∧ IsWellOrder T
    · obtain ⟨T,row,wt⟩ := ex
      obtain tb | bt := compare hM T B wt wb
      · refine ⟨B,wb,ab,fun i hi U hu wu => ?_⟩
        rcases (DiagramColumns.below_succ hM _ _).mp hi with prev | rfl
        · exact old i prev U hu wu
        · exact (row.unique hM hu) ▸ tb
      · refine ⟨T,wt,ab.trans hM bt,fun i hi U hu wu => ?_⟩
        rcases (DiagramColumns.below_succ hM _ _).mp hi with prev | rfl
        · exact (old i prev U hu wu).trans hM bt
        · exact (row.unique hM hu) ▸ Covers.refl hM T
    · refine ⟨B,wb,ab,fun i hi U hu wu => ?_⟩
      rcases (DiagramColumns.below_succ hM _ _).mp hi with prev | rfl
      · exact old i prev U hu wu
      · exact (ex ⟨U,hu,wu⟩).elim


theorem commonTwo (hM : Theory.Models M Z2) (A B : Code M) (wa : IsWellOrder A) (wb : IsWellOrder B) :
    ∃ C, IsWellOrder C ∧ Covers A C ∧ Covers B C := by
  rcases compare hM A B wa wb with ab | ba
  · exact ⟨B,wb,ab,Covers.refl hM B⟩
  · exact ⟨A,wa,Covers.refl hM A,ba⟩

/-- Precisely the public columns inspected by a tuple's labels. -/
structure PackedTuple (A : Code M) (graph t : Real M) : Prop where
  fieldBits : ∀ x, member x A.field ↔ column t (z M) x
  orderBits : ∀ x, member x A.order ↔ column t (s (z M)) x
  addressBits : ∀ i a, column t (s (s (z M))) (pair i a) ↔ column graph i a

theorem packTuple (hM : Theory.Models M Z2) (A : Code M) (graph : Real M) :
    ∃ t, PackedTuple A graph t := by
  have nz : ∀ x : Num M, s x ≠ z M := hM _ .nonzero
  have inj : ∀ x y : Num M, s x = s y → x = y := hM _ .injective
  have h12 : s (z M) ≠ s (s (z M)) := fun eq => nz _ (inj _ _ eq).symm
  obtain ⟨t₀,h₀,_⟩ := ParameterWitnesses.overwrite hM graph A.field (z M)
  obtain ⟨t₁,h₁,keep₁⟩ := ParameterWitnesses.overwrite hM t₀ A.order (s (z M))
  obtain ⟨t,h₂,keep₂⟩ := ParameterWitnesses.overwrite hM t₁ graph (s (s (z M)))
  exact ⟨t,fun x => ((h₀ x).trans (keep₁ _ (Ne.symm (nz _)) x)).trans (keep₂ _ (Ne.symm (nz _)) x),
    fun x => (h₁ x).trans (keep₂ _ h12 x),fun i a => (h₂ (pair i a)).symm⟩

theorem PackedTuple.label {A : Code M} {graph t : Real M} (p : PackedTuple A graph t)
    (wo : IsWellOrder A) {i a : Num M} (ga : column graph i a)
    (unique : ∀ x, column graph i x → x=a) (af : member a A.field) : CodedLeastTuple.Label t i A a :=
  ⟨p.fieldBits,p.orderBits,(p.addressBits _ _).mpr ga,fun x hx => unique x ((p.addressBits _ _).mp hx),af,wo⟩

/-- A destination address with exactly the type of the indicated old coordinate. -/
def Target (t : Real M) (B : Code M) (i b : Num M) : Prop :=
  member b B.field ∧ ∃ A a, CodedLeastTuple.Label t i A a ∧ InitialIso A a B b

def targetAt (t bf bo : DiagramFormula.ST B F) (i b : NT B F) : Formula sig B F :=
  .conj (memAt b bf) <| CodedLeastTuple.withLabel t i <|
    OrdinalChart.initialIsoAt (bv (.there (.there .here))) (bv (.there .here)) (bv .here)
      (CodedLeastTuple.liftLabel bf) (CodedLeastTuple.liftLabel bo) (CodedLeastTuple.liftLabel b)

theorem target_read (t bf bo : DiagramFormula.ST B F) (i b : NT B F) (η : Env M B F) :
    (targetAt t bf bo i b).satisfies η ↔ Target (t.eval η) ⟨bf.eval η,bo.eval η⟩ (i.eval η) (b.eval η) := by
  simp only [targetAt,Formula.satisfies,memAt,Arguments.eval,CodedLeastTuple.withLabel_read,
    OrdinalChart.initialIso_read,CodedLeastTuple.liftLabel,CodedLeastTuple.pushLabel,Term.eval_weakenBound]
  rfl

theorem Target.unique (hM : Theory.Models M Z2) {t : Real M} {B : Code M} (wo : IsWellOrder B)
    {i b c : Num M} (hb : Target t B i b) (hc : Target t B i c) : b = c := by
  obtain ⟨bf,A,a,ha,ab⟩ := hb
  obtain ⟨cf,A',a',ha',ac⟩ := hc
  obtain ⟨rfl,rfl⟩ := ha.determined hM ha'
  exact OrdinalChart.point_unique hM wo bf cf ab ac

/-- One real represents the transported tuple. Its address column recognizes
exactly the copies of old coordinate types that occur in B, including at
indices outside the diagram width. -/
structure Recharted (old : Real M) (B : Code M) (t : Real M) : Prop where
  fieldBits : ∀ x, member x B.field ↔ column t (z M) x
  orderBits : ∀ x, member x B.order ↔ column t (s (z M)) x
  addressBits : ∀ i b, column t (s (s (z M))) (pair i b) ↔ Target old B i b

private def targetBody : OpenFormula sig [N,N,S,S,S] :=
  targetAt (fv (.there (.there .here))) (fv (.there (.there (.there .here))))
    (fv (.there (.there (.there (.there .here))))) (fv .here) (fv (.there .here))

theorem rechart (hM : Theory.Models M Z2) (old : Real M) (B : Code M) :
    ∃ t, Recharted old B t := by
  obtain ⟨G,g⟩ := FirstGap.graphOfFormula hM targetBody (((Env.empty (M := M)).pushFree
    (sort := S) B.order).pushFree (sort := S) B.field |>.pushFree (sort := S) old)
  obtain ⟨t,p⟩ := packTuple hM B G
  exact ⟨t,p.fieldBits,p.orderBits,fun i b => (p.addressBits i b).trans ((g i b).trans (target_read _ _ _ _ _ _))⟩

theorem Recharted.liftLabel (hM : Theory.Models M Z2) {t v : Real M} {A B : Code M}
    (r : Recharted t B v) (wb : IsWellOrder B) (ab : Covers A B) {i a : Num M}
    (lab : CodedLeastTuple.Label t i A a) :
    ∃ b, CodedLeastTuple.Label v i B b ∧ InitialIso A a B b := by
  obtain ⟨b,bf,iso⟩ := ab a lab.inField
  have found : Target t B i b := ⟨bf,A,a,lab,iso⟩
  exact ⟨b,⟨r.fieldBits,r.orderBits,(r.addressBits i b).mpr found,fun x hx =>
    ((r.addressBits i x).mp hx).unique hM wb found,bf,wb⟩,iso⟩

theorem labelCharts (hM : Theory.Models M Z2) {t : Real M} {i a j b : Num M} {A B : Code M}
    (ha : CodedLeastTuple.Label t i A a) (hb : CodedLeastTuple.Label t j B b) : A = B := by
  have ext : ∀ f g : Real M, (∀ x, member x f ↔ member x g) → f = g := hM _ .extensionality
  have ef := ext _ _ (fun x => (ha.fieldBits x).trans (hb.fieldBits x).symm)
  have eo := ext _ _ (fun x => (ha.orderBits x).trans (hb.orderBits x).symm)
  cases A; cases B; congr

/-- Invariance used by positive diagrams when moving a tuple into another
initial segment. Both coordinates are points in the same pair of charts. -/
structure Invariant (P : PositiveDiagram.Predicates H F) (η : Env M [] F) : Prop where
  top : ∀ r, ∀ (A B : Code M), IsWellOrder A → IsWellOrder B → ∀ a b,
    member a A.field → member b B.field → InitialIso A a B b →
    (P.top r).satisfies (CodedLeastTuple.pushLabel η A a) →
    (P.top r).satisfies (CodedLeastTuple.pushLabel η B b)
  row : ∀ r, ∀ (A B : Code M), IsWellOrder A → IsWellOrder B → ∀ a b c d,
    member a A.field → member b B.field → member c A.field → member d B.field →
    InitialIso A a B b → InitialIso A c B d →
    (P.row r).satisfies ((CodedLeastTuple.pushLabel η A a).pushBound (sort := N) c) →
    (P.row r).satisfies ((CodedLeastTuple.pushLabel η B b).pushBound (sort := N) d)

theorem Recharted.preserves (hM : Theory.Models M Z2) {t v : Real M} {B : Code M} (r : Recharted t B v)
    (wb : IsWellOrder B) (P : PositiveDiagram.Predicates H F) (w : PositiveDiagram.Words H F)
    (η : Env M [] F) (inv : Invariant P η) (sat : PositiveDiagram.Satisfies P w η t)
    (room : ∀ i, below i (η.freeVal w.width) → ∀ A a, CodedLeastTuple.Label t i A a → Covers A B) :
    PositiveDiagram.Satisfies P w η v := by
  intro i iw
  obtain ⟨A,a,la,top,old⟩ := sat i iw
  obtain ⟨b,lb,ab⟩ := r.liftLabel hM wb (room i iw A a la) la
  refine ⟨B,b,lb,fun k hk => inv.top k A B la.wellOrder wb a b la.inField lb.inField ab (top k hk),?_⟩
  intro j jw d addrd
  obtain ⟨df,C,c,lc,cd⟩ := (r.addressBits j d).mp addrd
  obtain rfl := labelCharts hM la lc
  obtain ⟨order,rows⟩ := old j jw c lc.addressBits
  refine ⟨fun marked => ?_,fun k hk =>
    inv.row k A B la.wellOrder wb a b c d la.inField lb.inField lc.inField df ab cd (rows k hk)⟩
  have cmp := (OrdinalTypes.points_compare hM A la.wellOrder la.inField lc.inField).mp (order marked)
  apply (OrdinalTypes.points_compare hM B wb lb.inField df).mpr
  have e₁ : typeOf hM ⟨A,la.wellOrder,a,la.inField⟩ = typeOf hM ⟨B,wb,b,lb.inField⟩ :=
    (OrdinalTypes.type_eq hM).mpr ab
  have e₂ : typeOf hM ⟨A,la.wellOrder,c,lc.inField⟩ = typeOf hM ⟨B,wb,d,df⟩ :=
    (OrdinalTypes.type_eq hM).mpr cd
  exact e₁ ▸ e₂ ▸ cmp

end Z2BM4.CommonChart
