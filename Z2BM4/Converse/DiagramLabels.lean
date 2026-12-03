import Z2BM4.Converse.SegmentRows
import Z2BM4.Converse.FirstGap

/-! An edge one row above a finite diagram's rows suffices to label all its
columns. The length is an element of the model. Its entire increasing
sequence of labels is a single numerical word. -/
namespace Z2BM4.DiagramLabels
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT historyEntry)
open DiagramColumns (Num Real below belowAt member column pair zero succ)
open GraphRow (EntryValue Tuple TupleBelow)
open OrdinalChart (Code IsWellOrder)
universe u
variable {M : Structure.{0,0,0,u} sig}

abbrev Layers (H : Real M) (h x y : Num M) := ∀ k, below k h → historyEntry H k x y

def Clique (W : Code M) (H : Real M) (h a n f : Num M) : Prop :=
  Tuple n f ∧ (∀ i, below i n → ∀ x, EntryValue f i x → W.lt x a ∧ Layers H h x a) ∧
    ∀ i j, below i j → below j n → ∀ x y, EntryValue f i x → EntryValue f j y → W.lt x y ∧ Layers H h x y

private abbrev bv {B F : SortContext sig} {k} (v : Variable B k) : Term sig B F k := .bvar v
private abbrev fv {B F : SortContext sig} {k} (v : Variable F k) : Term sig B F k := .fvar v
private abbrev wk {B F : SortContext sig} {k} (t : Term sig B F k) := t.weakenBound N

/-- Append one numerical point, ignoring all unused addresses of the original word. -/
theorem appendPoint (hM : Theory.Models M Z2) (n f a : Num M) (tu : Tuple n f) :
    ∃ g, ∀ i x, EntryValue g i x ↔ (i = n ∧ x=a) ∨ (below i n ∧ EntryValue f i x) := by
  let φ : OpenFormula sig [N,N,N] := GraphRow.entry (fv (.there (.there .here))) (fv .here) (fv (.there .here))
  obtain ⟨G,g⟩ := FirstGap.graphOfFormula hM φ ((Env.empty (M := M)).pushFree (sort := N) f)
  have atG i x : column G i x ↔ EntryValue f i x := (g i x).trans (GraphRow.entry_read ..)
  obtain ⟨clean,word⟩ := FiniteDiagramCode.codeGraph hM G n (by
    intro i hi
    obtain ⟨x,fx,uniq⟩ := tu i hi
    exact ⟨x,(atG i x).mpr fx,fun y hy => uniq y ((atG i y).mp hy)⟩)
  refine ⟨FiniteDiagramCode.cons (pair n a) clean,fun i x => ?_⟩
  rw [GraphRow.EntryValue,FiniteDiagramCode.reads_cons hM,word,atG]
  apply or_congr _ Iff.rfl
  exact ⟨fun e => DiagramPairing.injective hM e.symm,fun ⟨e₁,e₂⟩ => e₁ ▸ e₂ ▸ rfl⟩

private theorem pair_eval (x y : NT B F) (η : Env M B F) :
    (DiagramColumns.pairAt x y).eval η = pair (x.eval η) (y.eval η) := rfl

private def layersAt (H : DiagramFormula.ST B F) (h x y : NT B F) : Formula sig B F :=
  .forallE N (.imp (belowAt (bv .here) (wk h)) (DiagramColumns.columnAt (wk H) (bv .here) (DiagramColumns.pairAt (wk x) (wk y))))

private theorem layers_read (H : DiagramFormula.ST B F) (h x y : NT B F) (η : Env M B F) :
    (layersAt H h x y).satisfies η ↔ Layers (H.eval η) (h.eval η) (x.eval η) (y.eval η) := by
  simp only [layersAt,Formula.satisfies,DiagramColumns.below_read,DiagramColumns.column_read,pair_eval,wk,Term.eval_weakenBound]
  rfl

private def stage : OpenFormula sig [N,N,N,S,S,S] :=
  let n := fv (.here : Variable [N,N,N,S,S,S] N)
  let h := fv (.there .here : Variable [N,N,N,S,S,S] N)
  let a := fv (.there (.there .here) : Variable [N,N,N,S,S,S] N)
  let H := fv (.there (.there (.there .here)) : Variable [N,N,N,S,S,S] S)
  let field := fv (.there (.there (.there (.there .here))) : Variable [N,N,N,S,S,S] S)
  let order := fv (.there (.there (.there (.there (.there .here)))) : Variable [N,N,N,S,S,S] S)
  .existsE N <| .conj (GraphRow.tupleAt n (bv .here)) <|
    .conj (.forallE N <| .imp (belowAt (bv .here) (wk n)) <| .forallE N <|
      .imp (GraphRow.entry (bv (.there (.there .here))) (bv (.there .here)) (bv .here))
      (.conj (OrdinalChart.ltAt (wk (wk field)) (wk (wk order)) (bv .here) (wk (wk a)))
        (layersAt (wk (wk H)) (wk (wk h)) (bv .here) (wk (wk a))))) <|
    .forallE N <| .forallE N <| .imp (belowAt (bv (.there .here)) (bv .here)) <|
    .imp (belowAt (bv .here) (wk (wk n))) <| .forallE N <| .forallE N <|
      let f := bv (.there (.there (.there (.there .here))))
      let i := bv (.there (.there (.there .here)))
      let j := bv (.there (.there .here))
      let x := bv (.there .here)
      let y := bv .here
      .imp (GraphRow.entry f i x) <| .imp (GraphRow.entry f j y) <|
        .conj (OrdinalChart.ltAt (wk (wk (wk (wk field)))) (wk (wk (wk (wk order)))) x y)
          (layersAt (wk (wk (wk (wk H)))) (wk (wk (wk (wk h)))) x y)

private def args (W : Code M) (H : Real M) (h a : Num M) :=
  (((((Env.empty (M := M)).pushFree (sort := S) W.order).pushFree (sort := S) W.field).pushFree
    (sort := S) H).pushFree (sort := N) a).pushFree (sort := N) h

private theorem stage_read (W : Code M) (H : Real M) (h a n : Num M) :
    stage.satisfies ((args W H h a).pushFree n) ↔ ∃ f, Clique W H h a n f := by
  simp only [stage,Formula.satisfies,DiagramColumns.below_read,GraphRow.entry_read,OrdinalChart.lt_read,
    GraphRow.tuple_read,layers_read,wk,Term.eval_weakenBound]
  rfl

/-- All forward edges at rows below h can be imposed simultaneously at any
internally finite width. One extra row at the seed pays for adjoining each
next point below a. -/
theorem labels (hM : Theory.Models M Z2) (W : Code M) (wo : IsWellOrder W) {H o : Real M} {h t a b : Num M}
    (order : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W t o H) (bf : member b W.field) (seed : historyEntry H h a b) (n : Num M) :
    ∃ f, Clique W H h a n f := by
  obtain ⟨ab,ht,reflect⟩ := (SegmentRows.reflection wo order rows bf).mp seed
  have la : Layers H h a b := fun l lh => SegmentRows.lower hM wo order rows bf seed lh
  apply DiagramColumns.inductionOnFormula hM stage (args W H h a) (fun k => ∃ f, Clique W H h a k f)
    (stage_read W H h a) _ _ n
  · exact ⟨zero M,fun i hi => (DiagramColumns.below_zero hM i hi).elim,
      fun i hi => (DiagramColumns.below_zero hM i hi).elim,fun _ j _ hj => (DiagramColumns.below_zero hM j hj).elim⟩
  · rintro k ⟨f,ft,ends,inside⟩
    obtain ⟨g,gread⟩ := appendPoint hM k f a ft
    have no (i : Num M) : ¬ below i i := by
      intro bad
      exact DiagramPairing.not_add_below hM i (zero M) (by
        have z : DiagramPairing.add i (zero M) = i := (show ∀ x : Num M, DiagramPairing.add x (zero M) = x from hM _ .addZero) i
        rw [z]; exact bad)
    have gs : TupleBelow W.lt (succ k) g b := by
      constructor
      · intro i hi
        rcases (DiagramColumns.below_succ hM i k).mp hi with ik | rfl
        · obtain ⟨x,fx,uniq⟩ := ft i ik
          refine ⟨x,(gread i x).mpr (.inr ⟨ik,fx⟩),fun y gy => ?_⟩
          rcases (gread i y).mp gy with ⟨rfl,_⟩ | ⟨_,fy⟩
          · exact (no i ik).elim
          · exact uniq y fy
        · refine ⟨a,(gread i a).mpr (.inl ⟨rfl,rfl⟩),fun y gy => ?_⟩
          rcases (gread i y).mp gy with last | ⟨ik,_⟩
          · exact last.2
          · exact (no i ik).elim
      · intro i _ x gx
        rcases (gread i x).mp gx with ⟨_,rfl⟩ | ⟨ik,fx⟩
        · exact ab
        · exact wo.trans (ends i ik x fx).1 ab
    obtain ⟨v,copy⟩ := reflect (succ k) g gs
    have hold {i x y} (ik : below i k) (fx : EntryValue f i x) (vy : EntryValue v i y) : y=x := by
      have hi := (DiagramColumns.below_succ hM i k).mpr (.inl ik)
      exact (copy.2 i hi x ((gread i x).mpr (.inr ⟨ik,fx⟩)) y vy).2.1 (ends i ik x fx).1
    refine ⟨v,copy.1,?_,?_⟩
    · intro i hi y vy
      rcases (DiagramColumns.below_succ hM i k).mp hi with ik | rfl
      · obtain ⟨x,fx,_⟩ := ft i ik
        exact (hold ik fx vy).symm ▸ ends i ik x fx
      · have c := copy.2 i hi a ((gread i a).mpr (.inl ⟨rfl,rfl⟩)) y vy
        exact ⟨c.1,fun l lh => c.2.2.1 l lh (la l lh)⟩
    · intro i j ij jn y z vy vz
      rcases (DiagramColumns.below_succ hM j k).mp jn with jk | rfl
      · have ik := DiagramPairing.below_trans hM ij jk
        obtain ⟨x,fx,_⟩ := ft i ik
        obtain ⟨u,fu,_⟩ := ft j jk
        exact (hold ik fx vy).symm ▸ (hold jk fu vz).symm ▸ inside i j ij jk x u fx fu
      · obtain ⟨x,fx,_⟩ := ft i ij
        have ins := (copy.2 i ((DiagramColumns.below_succ hM i j).mpr (.inl ij)) x
          ((gread i x).mpr (.inr ⟨ij,fx⟩)) y vy).2.2.2 j jn a ((gread j a).mpr (.inl ⟨rfl,rfl⟩)) z vz
        exact ⟨ins.1 (ends i ij x fx).1,fun l lh => ins.2 l (DiagramPairing.below_trans hM lh ht) ((ends i ij x fx).2 l lh)⟩

end Z2BM4.DiagramLabels
