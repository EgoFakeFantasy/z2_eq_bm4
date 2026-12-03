import Z2BM4.Converse.FormalHullCut

/-! The least omitted type and the next named type form a closed cut.
Pin the upper endpoint as one additional coordinate of the source diagram. -/
namespace Z2BM4.NamedHullCut
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real member below column)
open OrdinalChart (Code IsWellOrder InitialIso)
open CommonChart (Target)
open CodedLeastTuple (Label)
open OrdinalTypes (OrdType typeOf)
universe u
variable {M : Structure.{0,0,0,u} sig}
private abbrev fv {B F : SortContext sig} {k} (v : Variable F k) : Term sig B F k := .fvar v
private abbrev bv {B F : SortContext sig} {k} (v : Variable B k) : Term sig B F k := .bvar v

private def appended : OpenFormula sig [N,N,N,N,N] :=
  let i : NT [] [N,N,N,N,N] := fv .here
  let x : NT [] [N,N,N,N,N] := fv (.there .here)
  let n : NT [] [N,N,N,N,N] := fv (.there (.there .here))
  let f : NT [] [N,N,N,N,N] := fv (.there (.there (.there .here)))
  let b : NT [] [N,N,N,N,N] := fv (.there (.there (.there (.there .here))))
  .disj (.conj (DiagramColumns.belowAt i n) (GraphRow.entry f i x)) (.conj (.equal i n) (.equal x b))

/-- Append the upper endpoint at the fresh index n. Old entries of f
outside its declared length cannot interfere with that position. -/
theorem withEndpoint (hM : Theory.Models M Z2) (W : Code M) (wo : IsWellOrder W)
    {n f b : Num M} (bf : member b W.field) (src : GraphRow.TupleBelow W.lt n f b) :
    ∃ u : Real M, Label u n W b ∧
      ∀ i, below i n → ∀ x, GraphRow.EntryValue f i x → Label u i W x := by
  let η := (((Env.empty (M := M)).pushFree (sort := N) b).pushFree (sort := N) f).pushFree (sort := N) n
  obtain ⟨G,spec⟩ := FirstGap.graphOfFormula hM appended η
  have read i x : column G i x ↔ (below i n ∧ GraphRow.EntryValue f i x) ∨ (i = n ∧ x = b) := by
    apply (spec i x).trans
    simp only [appended,Formula.satisfies,DiagramColumns.below_read,GraphRow.entry_read]
    rfl
  have irr : ¬below n n := by
    have zero : DiagramPairing.add n (DiagramColumns.zero M) = n := (hM _ .addZero) n
    simpa only [zero] using DiagramPairing.not_add_below hM n (DiagramColumns.zero M)
  obtain ⟨u,packed⟩ := CommonChart.packTuple hM W G
  refine ⟨u,packed.label wo ((read n b).mpr (.inr ⟨rfl,rfl⟩)) (fun x hx => ?_) bf,?_⟩
  · exact ((read n x).mp hx).elim (fun h => (irr h.1).elim) And.right
  · intro i iw x fx
    obtain ⟨_,_,unique⟩ := src.1 i iw
    apply packed.label wo ((read i x).mpr (.inl ⟨iw,fx⟩)) _ (src.2 i iw x fx).1
    intro y yes
    exact ((read i y).mp yes).elim (fun old => (unique y old.2).trans (unique x fx).symm)
      (fun last => (irr (last.1 ▸ iw)).elim)

/-- Pin b in an additional coordinate. All copied old coordinates are
strictly below its type, so their namedness places them below the gap a.
The row facts to this last coordinate become the boundary facts at b. -/
theorem closedCut (hM : Theory.Models M Z2) (H : Nat) {W : Code M} (wo : IsWellOrder W)
    {a b : Num M} (ab : W.lt a b) (named : OrdType hM → Prop) (δ : OrdType hM)
    (nb : named (typeOf hM ⟨W,wo,b,ab.2.1⟩))
    (gap : ∀ α, OrdinalTypes.lt hM α (typeOf hM ⟨W,wo,b,ab.2.1⟩) →
      (named α ↔ OrdinalTypes.lt hM α (typeOf hM ⟨W,wo,a,ab.1⟩)))
    (copy : FormalHullCut.NamedCopy hM (FormalEndpoint.vocabulary H) Env.empty named δ)
    {o E : Real M} (ord : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W (FormalEndpoint.number M H) o E) :
    SegmentRows.ClosedCut W E (FormalEndpoint.number M H) a b := by
  let P := FormalEndpoint.vocabulary H
  let η := Env.empty (M := M)
  refine ⟨ab,?_⟩
  intro n f src
  let width := DiagramColumns.succ n
  have last : below n width := (DiagramColumns.below_succ hM n n).mpr (.inr rfl)
  have old i (hin : below i n) : below i width := (DiagramColumns.below_succ hM i n).mpr (.inl hin)
  obtain ⟨u,ub,lab⟩ := withEndpoint hM W wo ab.2.1 src
  have uc : TupleDiagram.Complete u width := by
    intro i hi
    rcases (DiagramColumns.below_succ hM i n).mp hi with hin | rfl
    · obtain ⟨x,fx,_⟩ := src.1 i hin
      exact ⟨W,x,lab i hin x fx⟩
    · exact ⟨W,_,ub⟩
  obtain ⟨pins,spec⟩ := FormalHullCut.pinSet hM W W a f
  obtain ⟨I,added⟩ := DiagramColumns.insertSet (hM _ (.comprehension _)) pins n
  have namedPins i (hi : below i width) (pi : member i I) : named (TupleOrder.value hM δ u i) := by
    rcases (DiagramColumns.below_succ hM i n).mp hi with hin | rfl
    · rcases (added i).mp pi with fromPins | rfl
      · obtain ⟨x,fx,xa⟩ := (spec i).mp fromPins
        rw [TupleOrder.value_label hM δ (lab i hin x fx)]
        exact (gap _ ((OrdinalTypes.points_compare hM W wo (src.2 i hin x fx).1 ab.2.1).mp
          (src.2 i hin x fx))).mpr xa
      · rw [TupleOrder.value_label hM δ ub]; exact nb
    · rw [TupleOrder.value_label hM δ ub]; exact nb
  obtain ⟨v,vc,kept,names,fix⟩ := copy u width I uc namedPins
  have vb : TupleOrder.value hM δ v n = typeOf hM ⟨W,wo,b,ab.2.1⟩ :=
    (fix n last ((added n).mpr (.inr rfl))).trans (TupleOrder.value_label hM δ ub)
  have inside i (hi : below i n) :
      OrdinalTypes.lt hM (TupleOrder.value hM δ v i) (typeOf hM ⟨W,wo,a,ab.1⟩) := by
    obtain ⟨x,fx,_⟩ := src.1 i hi
    have ordFact := (TupleDiagram.fact_read hM P η (lab i hi x fx) ub .order).mpr (src.2 i hi x fx)
    obtain ⟨A,y,ly⟩ := vc i (old _ hi)
    obtain ⟨B,t,lt⟩ := vc n last
    obtain rfl := CommonChart.labelCharts hM ly lt
    have yt := (TupleDiagram.fact_read hM P η ly lt .order).mp (kept .order i n (old _ hi) last ordFact)
    apply (gap _ ?_).mp (names i (old _ hi))
    rw [← vb,TupleOrder.value_label hM δ ly,TupleOrder.value_label hM δ lt]
    exact (OrdinalTypes.points_compare hM A ly.wellOrder ly.inField lt.inField).mp yt
  obtain ⟨g,tg,point⟩ := FormalHullCut.wordBelow hM wo ab.1 δ (fun i hi => vc i (old i hi)) inside
  have gb : GraphRow.TupleBelow W.lt n g b :=
    ⟨tg,fun i hi y gy => wo.trans (point i hi y gy).choose ab⟩
  obtain ⟨s,sb,lab'⟩ := withEndpoint hM W wo ab.2.1 gb
  have sync i (hi : below i width) :
      TupleOrder.Point s i ∧ TupleOrder.value hM δ v i = TupleOrder.value hM δ s i := by
    rcases (DiagramColumns.below_succ hM i n).mp hi with hin | rfl
    · obtain ⟨y,gy,_⟩ := tg i hin
      have l := lab' i hin y gy
      exact ⟨⟨W,y,l⟩,(point i hin y gy).choose_spec.trans (TupleOrder.value_label hM δ l).symm⟩
    · exact ⟨⟨W,_,sb⟩,vb.trans (TupleOrder.value_label hM δ sb).symm⟩
  have transfer : TupleDiagram.Preserves P η width u s := fun sym i j hi hj fact =>
    TupleOrder.transferFact hM δ P η (FormalEndpoint.invariant hM H)
      (vc i hi) (vc j hj) (sync i hi).1 (sync j hj).1 (sync i hi).2 (sync j hj).2 sym
      (kept sym i j hi hj fact)
  refine ⟨g,tg,?_⟩
  intro i hi x fx y gy
  let lx := lab i hi x fx
  let ly := lab' i hi y gy
  obtain ⟨ya,ey⟩ := point i hi y gy
  have fact {j p q} (hj : below j width) (lu : Label u j W p) (ls : Label s j W q)
      (sym : TupleDiagram.Symbol H) (ok : TupleDiagram.trueAt P η W x p sym) : TupleDiagram.trueAt P η W y q sym :=
    (TupleDiagram.fact_read hM P η ly ls sym).mp (transfer sym i j (old i hi) hj
      ((TupleDiagram.fact_read hM P η lx lu sym).mpr ok))
  have row {j p q} (hj : below j width) (lu : Label u j W p) (ls : Label s j W q)
      (l : Num M) (lh : below l (FormalEndpoint.number M H)) (edge : DiagramFormula.historyEntry E l x p) :
      DiagramFormula.historyEntry E l y q := by
    obtain ⟨r,rfl⟩ := (FormalEndpoint.below_number hM l H).mp lh
    exact (FormalEndpoint.ordinary_read hM W wo H r.val y q ls.inField ord rows).mp
      (fact hj lu ls (.row r) ((FormalEndpoint.ordinary_read hM W wo H r.val x p lu.inField ord rows).mpr edge))
  refine ⟨ya,?_,fun l lh => row last ub sb l lh,?_⟩
  · intro xa
    have name := (added i).mpr (.inl ((spec i).mpr ⟨x,fx,⟨x,xa,InitialIso.refl hM W x⟩⟩))
    have eq := ey.symm.trans ((fix i (old i hi) name).trans (TupleOrder.value_label hM δ lx))
    exact OrdinalChart.point_unique hM wo ya.1 lx.inField (InitialIso.refl hM W y) ((OrdinalTypes.type_eq hM).mp eq)
  · intro j hj p fp q gq
    exact ⟨fact (old j hj) (lab _ hj p fp) (lab' _ hj q gq) .order,
      row (old j hj) (lab _ hj p fp) (lab' _ hj q gq)⟩

end Z2BM4.NamedHullCut
