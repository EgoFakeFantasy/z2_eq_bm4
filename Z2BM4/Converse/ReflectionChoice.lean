import Z2BM4.Converse.BlockIteration
import Z2BM4.Converse.LeastOutput

/-! A single numerical operation in a Henkin chart chooses an image word for
each legal finite reflection request. Repeated uses of one request see the
same labels. -/
namespace Z2BM4.ReflectionChoice
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT historyEntry)
open DiagramColumns (Num Real pair column member)
open OrdinalChart (Code IsWellOrder)
universe u
variable {M : Structure.{0,0,0,u} sig}

structure Request (M : Structure.{0,0,0,u} sig) where
  row : Num M
  lowerBound : Num M
  upperBound : Num M
  lowerWidth : Num M
  upperWidth : Num M
  lowerWord : Num M
  upperWord : Num M

def Request.key (r : Request M) :=
  pair r.row (pair r.lowerBound (pair r.upperBound (pair (pair r.lowerWidth r.lowerWord) (pair r.upperWidth r.upperWord))))

theorem Request.key_injective (hM : Theory.Models M Z2) : Function.Injective (Request.key (M := M)) := by
  rintro ⟨k,a,b,w,z,f,g⟩ ⟨l,c,d,u,v,p,q⟩ eq
  obtain ⟨rfl,eq⟩ := DiagramPairing.injective hM eq
  obtain ⟨rfl,eq⟩ := DiagramPairing.injective hM eq
  obtain ⟨rfl,eq⟩ := DiagramPairing.injective hM eq
  obtain ⟨lo,hi⟩ := DiagramPairing.injective hM eq
  obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM lo
  obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM hi
  rfl

abbrev Output (W : Code M) (E : Real M) (r : Request M) (v : Num M) :=
  ReflectionBlock.Witness W E r.row r.lowerBound r.upperBound r.lowerWidth r.upperWidth r.lowerWord r.upperWord v

private abbrev params := [N,N,S,S,S]
private abbrev fv {B : SortContext sig} {s} (v : Variable params s) : Term sig B params s := .fvar v
private abbrev bv {B : SortContext sig} (v : Variable B N) : NT B params := .bvar v
private def outputAt : OpenFormula sig params :=
  .existsE N <| .existsE N <| .existsE N <| .existsE N <| .existsE N <| .existsE N <| .existsE N <|
    let k := bv (.there (.there (.there (.there (.there (.there .here))))))
    let a := bv (.there (.there (.there (.there (.there .here)))))
    let b := bv (.there (.there (.there (.there .here))))
    let w := bv (.there (.there (.there .here)))
    let z := bv (.there (.there .here))
    let f := bv (.there .here)
    let g := bv .here
    let field := fv (.there (.there (.there .here)))
    let order := fv (.there (.there (.there (.there .here))))
    let E := fv (.there (.there .here))
    .conj (.equal (fv .here) (DiagramColumns.pairAt k (DiagramColumns.pairAt a (DiagramColumns.pairAt b
      (DiagramColumns.pairAt (DiagramColumns.pairAt w f) (DiagramColumns.pairAt z g))))))
      (BlockIteration.witnessAt field order E k a b w z f g (fv (.there .here)))

private theorem graph (hM : Theory.Models M Z2) (W : Code M) (E : Real M) :
    ∃ G : Real M, ∀ i y, column G i y ↔ ∃ r : Request M, i = r.key ∧ Output W E r y := by
  let η := (((Env.empty (M := M)).pushFree (sort := S) W.order).pushFree (sort := S) W.field).pushFree (sort := S) E
  obtain ⟨G,t⟩ := FirstGap.graphOfFormula hM outputAt η
  refine ⟨G,fun i y => (t i y).trans ?_⟩
  simp only [outputAt,Formula.satisfies,BlockIteration.witness_read]
  exact ⟨fun ⟨k,a,b,w,z,f,g,eq,v⟩ => ⟨⟨k,a,b,w,z,f,g⟩,eq,v⟩,
    fun ⟨⟨k,a,b,w,z,f,g⟩,eq,v⟩ => ⟨k,a,b,w,z,f,g,eq,v⟩⟩

/-- One graph is chosen before any requests. Its arguments, tuple widths, and
previous outputs used as inputs can all come from the model. -/
theorem choose (hM : Theory.Models M Z2) {W : Code M} (wo : IsWellOrder W)
    {o E : Real M} {h : Num M} (ord : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W h o E) :
    ∃ G : Real M, (∀ i : Num M, ∃! y, column G i y) ∧
      ∀ (r : Request M) y, column G r.key y → member r.upperBound W.field →
      historyEntry E r.row r.lowerBound r.upperBound →
      GraphRow.TupleBelow W.lt r.lowerWidth r.lowerWord r.lowerBound →
      GraphRow.TupleBelow W.lt r.upperWidth r.upperWord r.upperBound →
      (∀ j, DiagramColumns.below j r.upperWidth → ∀ u, GraphRow.EntryValue r.upperWord j u →
        W.lt r.lowerBound u ∨ r.lowerBound = u) → Output W E r y := by
  obtain ⟨T,t⟩ := graph hM W E
  obtain ⟨G,fn,hit⟩ := FirstGap.leastOutputs hM T
  refine ⟨G,fn,?_⟩
  intro r y gy uf edge lo hi cross
  obtain ⟨v,vw⟩ := ReflectionBlock.reflect hM wo ord rows uf edge lo hi cross
  obtain ⟨s,eq,wy⟩ := (t r.key y).mp (hit _ _ gy ⟨v,(t _ v).mpr ⟨r,rfl,vw⟩⟩)
  exact Request.key_injective hM eq ▸ wy

end Z2BM4.ReflectionChoice
