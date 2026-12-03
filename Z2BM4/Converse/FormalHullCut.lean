import Z2BM4.Converse.FormalCut
import Z2BM4.Converse.TupleOrder

/-! Apply parameter-preserving closure of the diagram hull to the scalar
case in which every named type is below the first omitted type. -/
namespace Z2BM4.FormalHullCut
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real member column below)
open OrdinalChart (Code IsWellOrder Below InitialIso)
open OrdinalTypes (OrdType typeOf)
open FormalEndpoint (Entry InChart)
open TupleOrder (value)
universe u
variable {M : Structure.{0,0,0,u} sig}

private abbrev bv {B F : SortContext sig} {s} (i : Variable B s) : Term sig B F s := .bvar i
private abbrev fv {B F : SortContext sig} {s} (i : Variable F s) : Term sig B F s := .fvar i

/-- Every selected source coordinate has a name. The output retains its
type at each selected coordinate and consists entirely of named types. -/
def NamedCopy (hM : Theory.Models M Z2) (Q : PositiveDiagram.Predicates H F) (η : Env M [] F)
    (named : OrdType hM → Prop) (δ : OrdType hM) : Prop :=
  ∀ (u : Real M) (w : Num M) (I : Real M), TupleDiagram.Complete u w →
    (∀ i, below i w → member i I → named (value hM δ u i)) →
      ∃ v, TupleDiagram.Complete v w ∧ TupleDiagram.Preserves Q η w u v ∧
        (∀ i, below i w → named (value hM δ v i)) ∧
        ∀ i, below i w → member i I → value hM δ v i = value hM δ u i

private def pinAt : OpenFormula sig [N,N,S,S,N,S,S] :=
  let i : NT [N] [N,N,S,S,N,S,S] := fv .here
  let f : NT [N] [N,N,S,S,N,S,S] := fv (.there .here)
  let wf : ST [N] [N,N,S,S,N,S,S] := fv (.there (.there .here))
  let wo : ST [N] [N,N,S,S,N,S,S] := fv (.there (.there (.there .here)))
  let a : NT [N] [N,N,S,S,N,S,S] := fv (.there (.there (.there (.there .here))))
  let af : ST [N] [N,N,S,S,N,S,S] := fv (.there (.there (.there (.there (.there .here)))))
  let ao : ST [N] [N,N,S,S,N,S,S] := fv (.there (.there (.there (.there (.there (.there .here))))))
  .existsE N (.conj (GraphRow.entry f i (bv .here)) (OrdinalChart.belowAt wf wo (bv .here) af ao a))

theorem pinSet (hM : Theory.Models M Z2) (W A : Code M) (a f : Num M) :
    ∃ I : Real M, ∀ i, member i I ↔ ∃ x, Entry f i x ∧ Below W x A a := by
  let η := ((((((Env.empty (M := M)).pushFree (sort := S) A.order).pushFree (sort := S) A.field).pushFree
    (sort := N) a).pushFree (sort := S) W.order).pushFree (sort := S) W.field).pushFree (sort := N) f
  obtain ⟨I,read⟩ := DiagramColumns.comprehension_read pinAt (hM _ (.comprehension _)) η
  refine ⟨I,fun i => (read i).trans ?_⟩
  simp only [pinAt,Formula.satisfies,GraphRow.entry_read,OrdinalChart.below_read]
  rfl

/-- A word-coded tuple in a chart has a real tuple code with exactly the
same coordinates. This uses the model's own comprehension, including
when the width is nonstandard. -/
theorem packWord (hM : Theory.Models M Z2) {W : Code M} (wo : IsWellOrder W) {w f : Num M}
    (src : InChart W w f) :
    ∃ u : Real M, ∀ i, below i w → ∀ x, Entry f i x → CodedLeastTuple.Label u i W x := by
  obtain ⟨T,t⟩ := FiniteDiagramCode.decodedReal hM f
  obtain ⟨u,pk⟩ := CommonChart.packTuple hM W T
  refine ⟨u,fun i iw x fx => pk.label wo ((t _).mpr fx) ?_ (src.2 i iw x fx)⟩
  obtain ⟨z,_,unique⟩ := src.1 i iw
  exact fun y sy => (unique y ((t _).mp sy)).trans (unique x fx).symm

private def targetAt : OpenFormula sig [N,N,S,S,S] :=
  CommonChart.targetAt (fv (.there (.there .here))) (fv (.there (.there (.there .here))))
    (fv (.there (.there (.there (.there .here))))) (fv .here) (fv (.there .here))

/-- A selected tuple of types below the gap can be read as one actual
word of addresses in its chart. -/
theorem wordBelow (hM : Theory.Models M Z2) {A : Code M} (wo : IsWellOrder A) {a : Num M}
    (af : member a A.field) (δ : OrdType hM) {v : Real M} {n : Num M} (vc : TupleDiagram.Complete v n)
    (inside : ∀ i, below i n → OrdinalTypes.lt hM (value hM δ v i) (typeOf hM ⟨A,wo,a,af⟩)) :
    ∃ g, FormalEndpoint.Tuple n g ∧ ∀ i, below i n → ∀ y, Entry g i y →
      ∃ ya : A.lt y a, value hM δ v i = typeOf hM ⟨A,wo,y,ya.1⟩ := by
  let η := (((Env.empty (M := M)).pushFree (sort := S) A.order).pushFree (sort := S) A.field).pushFree (sort := S) v
  obtain ⟨T,t⟩ := FirstGap.graphOfFormula hM targetAt η
  have targets i y : column T i y ↔ CommonChart.Target v A i y :=
    (t i y).trans (CommonChart.target_read ..)
  have available i (hi : below i n) : ∃ y, A.lt y a ∧ CommonChart.Target v A i y := by
    obtain ⟨B,b,l⟩ := vc i hi
    have vy := inside i hi
    rw [TupleOrder.value_label hM δ l] at vy
    obtain ⟨y,ya,byIso⟩ := (OrdinalTypes.type_lt hM (x := ⟨B,l.wellOrder,b,l.inField⟩) (y := ⟨A,wo,a,af⟩)).mp vy
    exact ⟨y,ya,ya.1,B,b,l,byIso⟩
  have fn : FiniteDiagramCode.Functional T n := by
    intro i hi
    obtain ⟨y,_,target⟩ := available i hi
    exact ⟨y,(targets i y).mpr target,fun z hz => ((targets i z).mp hz).unique hM wo target⟩
  obtain ⟨g,gread⟩ := GraphRow.code hM T n fn
  have decoded i (hi : below i n) y : Entry g i y ↔ CommonChart.Target v A i y :=
    (gread i hi y).trans (targets i y)
  refine ⟨g,?_,?_⟩
  · intro i hi
    obtain ⟨y,_,target⟩ := available i hi
    exact ⟨y,(decoded i hi y).mpr target,fun z ez => ((decoded i hi z).mp ez).unique hM wo target⟩
  · intro i hi y gy
    obtain ⟨z,za,target⟩ := available i hi
    obtain ⟨_,B,b,l,byIso⟩ := (decoded i hi y).mp gy
    obtain rfl := ((decoded i hi y).mp gy).unique hM wo target
    exact ⟨za,(TupleOrder.value_label hM δ l).trans ((OrdinalTypes.type_eq hM).mpr byIso)⟩

theorem closedCut (hM : Theory.Models M Z2) (H : Nat) {A : Code M} (wo : IsWellOrder A)
    {a : Num M} (af : member a A.field) (named : OrdType hM → Prop) (δ : OrdType hM)
    (gap : ∀ α, named α ↔ OrdinalTypes.lt hM α (typeOf hM ⟨A,wo,a,af⟩))
    (copy : NamedCopy hM (FormalEndpoint.vocabulary H) Env.empty named δ) :
    FormalEndpoint.ClosedCut H A a := by
  let P := FormalEndpoint.vocabulary H
  let η := Env.empty (M := M)
  intro W ww n f src
  obtain ⟨u,lab⟩ := packWord hM ww src
  have uc : TupleDiagram.Complete u n := fun i hi => by
    obtain ⟨x,fx,_⟩ := src.1 i hi
    exact ⟨W,x,lab i hi x fx⟩
  obtain ⟨I,pins⟩ := pinSet hM W A a f
  have namedPins i (hi : below i n) (pi : member i I) : named (value hM δ u i) := by
    obtain ⟨x,fx,xa⟩ := (pins i).mp pi
    rw [TupleOrder.value_label hM δ (lab i hi x fx)]
    exact (gap _).mpr xa
  obtain ⟨v,vc,keep,hull,fix⟩ := copy u n I uc namedPins
  obtain ⟨g,tg,positions⟩ := wordBelow hM wo af δ vc (fun i hi => (gap _).mp (hull i hi))
  have onA : InChart A n g := ⟨tg, fun i hi y gy => (positions i hi y gy).choose.1⟩
  obtain ⟨s,lab'⟩ := packWord hM wo onA
  have sc : TupleDiagram.Complete s n := fun i hi => by
    obtain ⟨y,gy,_⟩ := tg i hi
    exact ⟨A,y,lab' i hi y gy⟩
  have sync i (hi : below i n) : value hM δ v i = value hM δ s i := by
    obtain ⟨y,gy,_⟩ := tg i hi
    obtain ⟨_,same⟩ := positions i hi y gy
    exact same.trans (TupleOrder.value_label hM δ (lab' i hi y gy)).symm
  have transfer : TupleDiagram.Preserves P η n u s := fun sym i j hi hj old =>
    TupleOrder.transferFact hM δ P η (FormalEndpoint.invariant hM H)
      (vc i hi) (vc j hj) (sc i hi) (sc j hj) (sync i hi) (sync j hj) sym (keep sym i j hi hj old)
  refine ⟨g,tg,?_⟩
  intro i hi x fx y gy
  let L := lab i hi x fx
  let R := lab' i hi y gy
  obtain ⟨ya,same⟩ := positions i hi y gy
  have fact (sym : TupleDiagram.Symbol H) {j u' v'} (hj : below j n) (fu : Entry f j u') (gv : Entry g j v') :
      TupleDiagram.trueAt P η W x u' sym → TupleDiagram.trueAt P η A y v' sym :=
    fun bit => (TupleDiagram.fact_read hM P η R (lab' j hj v' gv) sym).mp
      (transfer sym i j hi hj ((TupleDiagram.fact_read hM P η L (lab j hj u' fu) sym).mpr bit))
  refine ⟨ya,?_,fun r => fact (.top r) hi fx gy,fun j hj u' fu v' gv =>
    ⟨fact .order hj fu gv,fun r => fact (.row r) hj fu gv⟩⟩
  intro xa
  apply (OrdinalTypes.type_eq hM (x := ⟨W,ww,x,L.inField⟩) (y := ⟨A,wo,y,ya.1⟩)).mp
  exact ((TupleOrder.value_label hM δ L).symm.trans
    (fix i hi ((pins i).mpr ⟨x,fx,xa⟩)).symm).trans same

end Z2BM4.FormalHullCut
