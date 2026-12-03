import Z2BM4.Converse.DiagramLabels
import Z2BM4.Converse.DirectSeed

/-! Bounded representations of numerical ancestry diagrams in a model of Z₂.
The number of columns and the word of ancestry edges belong to the model. -/
namespace Z2BM4.CodedRepresentation

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT ST historyEntry)
open DiagramColumns (Num Real below member pair)
open GraphRow (Tuple EntryValue)
open OrdinalChart (Code)
universe u
variable {M : Structure.{0,0,0,u} sig}

def Edge (word k i j : Num M) := FiniteDiagramCode.Reads word (pair k (pair i j))

structure Rep (W : Code M) (E : Real M) (h w edges f b : Num M) : Prop where
  inField : member b W.field
  total : Tuple w f
  bounded : ∀ i, below i w → ∀ x, EntryValue f i x → W.lt x b
  pairs : ∀ i, below i w → ∀ x, EntryValue f i x →
    ∀ j, below j w → ∀ y, EntryValue f j y →
      (below i j → W.lt x y) ∧ ∀ k, below k h → Edge edges k i j → historyEntry E k x y

private abbrev bv {B F : SortContext sig} (v : Variable B N) : NT B F := .bvar v
private abbrev wk {B F : SortContext sig} {s} (t : Term sig B F s) := t.weakenBound N
private abbrev wk₂ {B F : SortContext sig} {s} (t : Term sig B F s) := wk (wk t)

/-- In the body the newest variable is the value and the one before it is its index. -/
private def forEntry (w f : NT B F) (body : Formula sig (N::N::B) F) : Formula sig B F :=
  .forallE N <| .imp (DiagramColumns.belowAt (bv .here) (wk w)) <| .forallE N <|
    .imp (GraphRow.entry (wk₂ f) (bv (.there .here)) (bv .here)) body

private theorem forEntry_read (w f : NT B F) (body : Formula sig (N::N::B) F) (η : Env M B F) :
    (forEntry w f body).satisfies η ↔ ∀ i, below i (w.eval η) → ∀ x, EntryValue (f.eval η) i x →
      body.satisfies ((η.pushBound i).pushBound x) := by
  simp only [forEntry,Formula.satisfies,GraphRow.entry_read,DiagramColumns.below_read,wk₂,wk,Term.eval_weakenBound]
  rfl

private theorem pair_eval (x y : NT B F) (η : Env M B F) :
    (DiagramColumns.pairAt x y).eval η = pair (x.eval η) (y.eval η) := rfl

private def rowsAt (E : DiagramFormula.ST B F) (h edges i j x y : NT B F) : Formula sig B F :=
  .forallE N <| .imp (DiagramColumns.belowAt (bv .here) (wk h)) <|
    .imp (FiniteDiagramCode.readAt (wk edges) (DiagramColumns.pairAt (bv .here) (DiagramColumns.pairAt (wk i) (wk j))))
      (DiagramColumns.columnAt (wk E) (bv .here) (DiagramColumns.pairAt (wk x) (wk y)))

private theorem rows_read (E : DiagramFormula.ST B F) (h edges i j x y : NT B F) (η : Env M B F) :
    (rowsAt E h edges i j x y).satisfies η ↔ ∀ k, below k (h.eval η) →
      Edge (edges.eval η) k (i.eval η) (j.eval η) → historyEntry (E.eval η) k (x.eval η) (y.eval η) := by
  simp only [rowsAt,Formula.satisfies,FiniteDiagramCode.readAt_iff,DiagramColumns.column_read,DiagramColumns.below_read,
    pair_eval,wk,Term.eval_weakenBound]
  rfl

def repAt (field order E : DiagramFormula.ST B F) (h w edges f b : NT B F) : Formula sig B F :=
  .conj (.rel () (.cons b (.cons field .nil))) <| .conj (GraphRow.tupleAt w f) <|
  .conj (forEntry w f (OrdinalChart.ltAt (wk₂ field) (wk₂ order) (bv .here) (wk₂ b))) <|
    forEntry w f <| forEntry (wk₂ w) (wk₂ f) <|
      let i := bv (.there (.there (.there .here)))
      let x := bv (.there (.there .here))
      let j := bv (.there .here)
      let y := bv .here
      .conj (.imp (DiagramColumns.belowAt i j) (OrdinalChart.ltAt (wk₂ (wk₂ field)) (wk₂ (wk₂ order)) x y))
        (rowsAt (wk₂ (wk₂ E)) (wk₂ (wk₂ h)) (wk₂ (wk₂ edges)) i j x y)

theorem rep_read (field order E : DiagramFormula.ST B F) (h w edges f b : NT B F) (η : Env M B F) :
    (repAt field order E h w edges f b).satisfies η ↔
      Rep ⟨field.eval η,order.eval η⟩ (E.eval η) (h.eval η) (w.eval η) (edges.eval η) (f.eval η) (b.eval η) := by
  simp only [repAt,Formula.satisfies,GraphRow.tuple_read,forEntry_read,OrdinalChart.lt_read,
    rows_read,DiagramColumns.below_read,wk₂,wk,Term.eval_weakenBound]
  exact ⟨fun ⟨bf,tot,bd,ps⟩ => ⟨bf,tot,bd,ps⟩,fun r => ⟨r.inField,r.total,r.bounded,r.pairs⟩⟩

/-- One chart and bound cover every internally finite width and every diagram
whose ancestry edges point forward. -/
theorem initial (hM : Theory.Models M Z2) (H : Nat) :
    ∃ (W : Code M) (o E : Real M) (b : Num M), OrdinalChart.IsWellOrder W ∧
      (∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y) ∧
      DiagramRecursion.RowsOn W (FormalEndpoint.number M (H+1)) o E ∧
      ∀ w edges : Num M, (∀ k i j, below k (FormalEndpoint.number M H) →
        below i w → below j w → Edge edges k i j → below i j) →
        ∃ f, Rep W E (FormalEndpoint.number M H) w edges f b := by
  obtain ⟨W,o,E,b,a,_,wo,ord,rows,ba,_,layers⟩ := DirectSeed.directSeed hM (H+1)
  have hh := (DiagramColumns.below_succ hM (FormalEndpoint.number M H) _).mpr (.inr rfl)
  refine ⟨W,o,E,b,wo,ord,rows,?_⟩
  intro w edges forward
  obtain ⟨f,tot,bd,ps⟩ := DiagramLabels.labels hM W wo ord rows ba.2.1 (layers _ hh) w
  refine ⟨f,ba.1,tot,fun i hi x fx => (bd i hi x fx).1,?_⟩
  intro i hi x fx j hj y fy
  exact ⟨fun ij => (ps i j ij hj x y fx fy).1,fun k kh e =>
    (ps i j (forward k i j kh hi hj e) hj x y fx fy).2 k kh⟩

/-- Reflection lowers the bound for the entire numerical diagram at once.
At the lower bound the new word still has every entry that lay below it. -/
theorem reflect {W : Code M} (wo : OrdinalChart.IsWellOrder W)
    {E o : Real M} {t h k w edges f a b : Num M}
    (order : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W t o E) (ab : historyEntry E k a b)
    (r : Rep W E h w edges f b) :
    W.lt a b ∧ ∃ g, Rep W E h w edges g a ∧
      ∀ i, below i w → ∀ x, EntryValue f i x → W.lt x a → EntryValue g i x := by
  obtain ⟨less,_,move⟩ := (SegmentRows.reflection wo order rows r.inField).mp ab
  obtain ⟨g,total,images⟩ := move w f ⟨r.total,r.bounded⟩
  refine ⟨less,g,⟨less.1,total,?_,?_⟩,?_⟩
  · intro i hi y gy
    obtain ⟨x,fx,_⟩ := r.total i hi
    exact (images i hi x fx y gy).1
  · intro i hi u gu j hj v gv
    obtain ⟨x,fx,_⟩ := r.total i hi
    obtain ⟨y,fy,_⟩ := r.total j hj
    have old := r.pairs i hi x fx j hj y fy
    have both := (images i hi x fx u gu).2.2.2 j hj y fy v gv
    refine ⟨fun ij => both.1 (old.1 ij),?_⟩
    intro l lh marked
    have edge := old.2 l lh marked
    have lt := ((SegmentRows.reflection wo order rows (r.bounded j hj y fy).1).mp edge).2.1
    exact both.2 l lt edge
  · intro i hi x fx xa
    obtain ⟨u,gu,_⟩ := total i hi
    exact (images i hi x fx u gu).2.1 xa ▸ gu

/-- Removing the last column strictly lowers the bound to that column's label.
Every ancestry edge of the prefix must already be an edge of the old diagram. -/
theorem truncate (hM : Theory.Models M Z2) {W : Code M} {E : Real M} {h n old new f b : Num M}
    (r : Rep W E h (DiagramColumns.succ n) old f b)
    (retain : ∀ k i j, below k h → below i n → below j n → Edge new k i j → Edge old k i j) :
    ∃ c, W.lt c b ∧ Rep W E h n new f c := by
  have last := (DiagramColumns.below_succ hM n n).mpr (.inr rfl)
  have keep i (hi : below i n) := (DiagramColumns.below_succ hM i n).mpr (.inl hi)
  obtain ⟨c,fc,_⟩ := r.total n last
  have cb := r.bounded n last c fc
  refine ⟨c,cb,cb.1,fun i hi => r.total i (keep i hi),?_,?_⟩
  · intro i hi x fx
    exact (r.pairs i (keep i hi) x fx n last c fc).1 hi
  · intro i hi x fx j hj y fy
    have p := r.pairs i (keep i hi) x fx j (keep j hj) y fy
    exact ⟨p.1,fun k kh e => p.2 k kh (retain k i j kh hi hj e)⟩

end Z2BM4.CodedRepresentation
